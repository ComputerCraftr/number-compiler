"""Optional bounded native arithmetic extensions."""

from concurrent.futures import ThreadPoolExecutor
from copy import copy
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory

from setuptools import Extension, setup
from setuptools.command.build_ext import build_ext

source = "src/number_compiler/kernels/native_reverse/"
shared_hash = "src/number_compiler/kernels/native_common/hash_mix.hpp"
shared_word = "src/number_compiler/kernels/native_common/bitplane_word.hpp"
shared_init = "src/number_compiler/kernels/native_common/module_init.h"
native_config = run_path("src/number_compiler/kernels/_native_build.py")
cxx_standard = native_config["CXX_STANDARD"]


class NativeBuildExt(build_ext):
    """Set C++ language flags on the C++ driver, leaving C sources in C mode."""

    # Provided by the distutils Command base at runtime.
    dry_run: bool

    def build_extensions(self) -> None:
        compiler = self.compiler
        if compiler.compiler_type == "msvc":
            # Keep CPython's shared CRT. MSVC requires different /std options
            # for the C module initializer and the C++ arithmetic kernel.
            if [ext.name for ext in self.extensions] != [
                "number_compiler.kernels._power_quotient_tile"
            ]:
                raise RuntimeError("unsupported MSVC extension selection")
            Path(self.build_temp).mkdir(parents=True, exist_ok=True)
            extension = copy(self.extensions[0])
            (initializer,) = (s for s in extension.sources if s.endswith(".c"))
            extension.sources = [s for s in extension.sources if s != initializer]
            extension.extra_objects = compiler.compile(
                [initializer],
                output_dir=self.build_temp,
                macros=extension.define_macros,
                include_dirs=extension.include_dirs,
                debug=self.debug,
                depends=extension.depends,
                extra_postargs=["/std:c17"],
            )
            extension.depends = [*extension.depends, initializer]
            extension.extra_compile_args = ["/std:c++20"]
            original = self.extensions
            try:
                self.extensions = [extension]
                super().build_extensions()
            finally:
                self.extensions = original
            return
        if compiler.compiler_type != "unix" or not hasattr(compiler, "compiler_so_cxx"):
            raise RuntimeError(
                "native extensions require a separate C++ compiler driver"
            )
        compiler.set_executable("compiler_so", [*compiler.compiler_so, "-std=c17"])
        compiler.set_executable(
            "compiler_so_cxx", [*compiler.compiler_so_cxx, cxx_standard]
        )
        original = self.extensions
        common = self._shared_reflected_multiply_candidates()
        if common is None:
            self._build_all(original)
            return
        Path(self.build_temp).mkdir(parents=True, exist_ok=True)
        # Unique per invocation: do not let concurrent builds or stale flag
        # changes mutate or reuse the object while workers are linking it.
        with TemporaryDirectory(
            prefix="reflected-multiply-shared-", dir=self.build_temp
        ) as folder:
            extensions = self._prepare_shared_reflected_multiply(
                original, common, folder
            )
            try:
                self.extensions = extensions
                self._build_all(extensions)
            finally:
                self.extensions = original

    def _shared_reflected_multiply_candidates(
        self,
    ) -> tuple[Extension, Extension] | None:
        source_path = source + "reflected_multiply_engine.cpp"
        candidates = tuple(ext for ext in self.extensions if source_path in ext.sources)
        if len(candidates) != 2:
            return None
        first, second = candidates
        if any(
            ext.language != "c++" or ext.sources.count(source_path) != 1
            for ext in candidates
        ):
            return None

        # A shared object is valid only for the exact same translation-unit
        # compilation contract. Linker-only flags remain extension-local.
        def signature(ext: Extension) -> tuple[object, ...]:
            return (
                tuple(ext.define_macros or ()),
                tuple(ext.undef_macros or ()),
                tuple(ext.include_dirs or ()),
                tuple(ext.extra_compile_args or ()),
            )

        return (first, second) if signature(first) == signature(second) else None

    def _prepare_shared_reflected_multiply(
        self,
        extensions: list[Extension],
        candidates: tuple[Extension, Extension],
        folder: str,
    ) -> list[Extension]:
        source_path = source + "reflected_multiply_engine.cpp"
        first, second = candidates
        macros = list(first.define_macros or ()) + [
            (name,) for name in (first.undef_macros or ())
        ]
        depends = list(dict.fromkeys([*(first.depends or ()), *(second.depends or ())]))
        objects = self.compiler.compile(
            [source_path],
            output_dir=folder,
            macros=macros,
            include_dirs=first.include_dirs,
            debug=self.debug,
            extra_postargs=[*(first.extra_compile_args or ()), "-fPIC"],
            depends=depends,
        )
        if len(objects) != 1:
            raise RuntimeError(
                "shared reflected multiply compiler did not return one object"
            )
        shared = Path(objects[0])
        if not shared.resolve().is_relative_to(Path(folder).resolve()):
            raise RuntimeError(
                "shared reflected multiply object escaped its build directory"
            )
        if not self.dry_run:
            if shared.is_symlink() or not shared.is_file():
                raise RuntimeError(
                    "shared reflected multiply object was not produced as a file"
                )
            shared.chmod(shared.stat().st_mode & ~0o222)
        result: list[Extension] = []
        for ext in extensions:
            if ext is not first and ext is not second:
                result.append(ext)
                continue
            clone = copy(ext)
            clone.sources = [item for item in ext.sources if item != source_path]
            # Keep the original source in link freshness checks after removing
            # it from per-worker compilation.
            clone.depends = list(dict.fromkeys([*depends, source_path]))
            clone.extra_objects = [str(shared), *(ext.extra_objects or ())]
            result.append(clone)
        return result

    def _build_all(self, extensions: list[Extension]) -> None:
        if self.parallel == 1 or len(extensions) < 2:
            super().build_extensions()
            return
        with ThreadPoolExecutor(max_workers=2) as pool:
            for _ in pool.map(self._build_isolated, extensions):
                pass

    def _build_isolated(self, ext: Extension) -> None:
        # Every other source has an isolated worker-owned object directory.
        worker = copy(self)
        worker.compiler = copy(self.compiler)
        worker.build_temp = str(Path(self.build_temp) / ext.name)
        worker.extensions = [ext]
        worker.parallel = None
        super(NativeBuildExt, worker).build_extensions()


extensions: list[Extension] = []
requested = native_config["requested_extensions"]()

if "_reflected_multiply" in requested:
    extensions.append(
        Extension(
            "number_compiler.kernels._reflected_multiply",
            sources=[
                source + "reflected_multiply_bindings.cpp",
                source + "reflected_multiply_init.c",
                source + "reflected_multiply_engine.cpp",
            ],
            depends=[
                shared_hash,
                shared_word,
                shared_init,
                "src/number_compiler/kernels/native_common/certified_affine_root.hpp",
                "src/number_compiler/kernels/native_common/certified_e.hpp",
                "src/number_compiler/kernels/native_common/certified_pi.hpp",
                "src/number_compiler/kernels/native_common/certified_root.hpp",
                "src/number_compiler/kernels/native_common/small_integer_root.hpp",
                "src/number_compiler/kernels/native_common/unsigned_limbs.hpp",
            ]
            + [
                source + name
                for name in (
                    "certified_real_window_binding.hpp",
                    "signed_affine_binary_binding.hpp",
                    "checked_radix_window_binding.hpp",
                    "pi_radix_window_binding.hpp",
                    "q19_birth64.hpp",
                    "periodic_edge_sweep.hpp",
                    "periodic_ring.hpp",
                    "c0_pointed_aperture.hpp",
                    "c0_diagonal_aperture.hpp",
                    "raw_radix_faces.hpp",
                    "c0_suffix_residual.hpp",
                    "clipped_reflected.hpp",
                    "decimal_edges.hpp",
                    "reflected_multiply_engine.hpp",
                    "packed_even_h.hpp",
                    "relative_return.hpp",
                    "dense_digitplanes.hpp",
                    "diagonal_actions.hpp",
                    "physical_wave.hpp",
                    "dense_macro_action.hpp",
                    "dense_macro_bank.hpp",
                    "rev10_periodic_memo.hpp",
                    "cartier_lie_ring.hpp",
                    "paired_boolean_action.hpp",
                    "spatial_boundary_action.hpp",
                    "flat_action_memo.hpp",
                )
            ],
            define_macros=[("PY_SSIZE_T_CLEAN", None)],
            language="c++",
        )
    )

if "_reverse_quotients" in requested:
    extensions.append(
        Extension(
            "number_compiler.kernels._reverse_quotients",
            sources=[
                source + name
                for name in (
                    "bindings.cpp",
                    "reverse_quotients_init.c",
                    "causal_add.cpp",
                    "q19_phase_guard.cpp",
                    "laurent_projection.cpp",
                    "reflected_multiply_engine.cpp",
                )
            ],
            depends=[
                shared_hash,
                shared_word,
                shared_init,
                "src/number_compiler/kernels/native_common/backward_radix.hpp",
                "src/number_compiler/kernels/native_common/certified_affine_root.hpp",
                "src/number_compiler/kernels/native_common/certified_e.hpp",
                "src/number_compiler/kernels/native_common/certified_root.hpp",
                "src/number_compiler/kernels/native_common/certified_pi.hpp",
                "src/number_compiler/kernels/native_common/small_integer_root.hpp",
                "src/number_compiler/kernels/native_common/unsigned_limbs.hpp",
            ]
            + [
                source + name
                for name in (
                    "backward_radix_binding.hpp",
                    "xor_affine_binding.hpp",
                    "xor_root_binding.hpp",
                    "xor_root_source.hpp",
                    "xor_rational_query.hpp",
                    "xor_transcendental_binding.hpp",
                    "causal_add.hpp",
                    "causal_add_core_internal.hpp",
                    "causal_add_folded_internal.hpp",
                    "small_radix.hpp",
                    "octal_word_action.hpp",
                    "pair_half_kick.hpp",
                    "phase_diagonal.hpp",
                    "reflected_multiply_engine.hpp",
                    "packed_even_h.hpp",
                    "dense_digitplanes.hpp",
                    "diagonal_actions.hpp",
                    "physical_wave.hpp",
                    "clipped_reflected.hpp",
                    "dense_macro_action.hpp",
                    "dense_macro_bank.hpp",
                    "rev10_periodic_memo.hpp",
                    "cartier_lie_ring.hpp",
                    "paired_boolean_action.hpp",
                    "spatial_boundary_action.hpp",
                    "flat_action_memo.hpp",
                    "relative_return.hpp",
                    "joint_slab.hpp",
                    "guarded_q19_clock.hpp",
                    "q19_four_tile.hpp",
                    "q19_deep_tile.hpp",
                    "q19_border_frontier.hpp",
                    "q19_border_leaves.hpp",
                    "q19_guard98.hpp",
                    "wide_laurent.hpp",
                    "wide_moore.hpp",
                )
            ],
            define_macros=[("PY_SSIZE_T_CLEAN", None)],
            language="c++",
        )
    )

if "_cf_continuant" in requested:
    extensions.append(
        Extension(
            "number_compiler.kernels._cf_continuant",
            sources=[
                "src/number_compiler/kernels/native_cf/" + name
                for name in (
                    "continuant.cpp",
                    "antihydra_leaf.cpp",
                    "cf_continuant_init.c",
                )
            ],
            depends=[
                "src/number_compiler/kernels/native_cf/antihydra_leaf.hpp",
                "src/number_compiler/kernels/native_cf/fractional_batch.hpp",
                "src/number_compiler/kernels/native_cf/fractional_section.hpp",
                "src/number_compiler/kernels/native_cf/lucas_carry.hpp",
                "src/number_compiler/kernels/native_cf/lucas_domain.hpp",
                "src/number_compiler/kernels/native_cf/lucas_separator.hpp",
                "src/number_compiler/kernels/native_cf/mahler_range.hpp",
                "src/number_compiler/kernels/native_cf/pow5_faces.hpp",
                shared_hash,
                "src/number_compiler/kernels/native_common/unsigned_limbs.hpp",
                "src/number_compiler/kernels/native_common/python_unsigned_limbs.hpp",
                shared_init,
            ],
            define_macros=[("PY_SSIZE_T_CLEAN", None)],
            language="c++",
        )
    )

if "_collatz_carry" in requested:
    extensions.append(
        Extension(
            "number_compiler.kernels._collatz_carry",
            sources=[
                "src/number_compiler/kernels/native_collatz/sparse_carry.cpp",
                "src/number_compiler/kernels/native_collatz/collatz_carry_init.c",
            ],
            depends=[shared_init],
            define_macros=[("PY_SSIZE_T_CLEAN", None)],
            language="c++",
        )
    )

if "_prime_count" in requested:
    extensions.append(
        Extension(
            "number_compiler.kernels._prime_count",
            sources=[
                "src/number_compiler/kernels/native_prime/balanced_count.cpp",
                "src/number_compiler/kernels/native_prime/prime_init.c",
            ],
            depends=[
                "src/number_compiler/kernels/native_prime/balanced_detail.hpp",
                "src/number_compiler/kernels/native_prime/wordram_band.hpp",
                shared_init,
                "src/number_compiler/kernels/native_prime/prime_context.hpp",
                "src/number_compiler/kernels/native_prime/hex_window.hpp",
                "src/number_compiler/kernels/native_prime/phase_lane.hpp",
                shared_hash,
            ],
            define_macros=[("PY_SSIZE_T_CLEAN", None)],
            language="c++",
        )
    )

if "_comma_decimal" in requested:
    extensions.append(
        Extension(
            "number_compiler.kernels._comma_decimal",
            sources=[
                "src/number_compiler/kernels/native_comma/decimal_tiles.cpp",
                "src/number_compiler/kernels/native_comma/comma_decimal_init.c",
            ],
            depends=[shared_init],
            define_macros=[("PY_SSIZE_T_CLEAN", None)],
            language="c++",
        )
    )

if "_power_quotient_tile" in requested:
    extensions.append(
        Extension(
            "number_compiler.kernels._power_quotient_tile",
            sources=[
                "src/number_compiler/kernels/native_power_quotient/periodic_tile.cpp",
                "src/number_compiler/kernels/native_power_quotient/power_quotient_tile_init.c",
            ],
            depends=[shared_word, shared_init],
            define_macros=[("PY_SSIZE_T_CLEAN", None)],
            language="c++",
        )
    )

setup(ext_modules=extensions, cmdclass={"build_ext": NativeBuildExt})
