"""Optional bounded native arithmetic extensions."""

from concurrent.futures import ThreadPoolExecutor
from copy import copy
from pathlib import Path
from runpy import run_path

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

    def build_extensions(self) -> None:
        compiler = self.compiler
        if compiler.compiler_type != "unix" or not hasattr(compiler, "compiler_so_cxx"):
            raise RuntimeError(
                "native extensions require a separate C++ compiler driver"
            )
        compiler.set_executable("compiler_so", [*compiler.compiler_so, "-std=c17"])
        compiler.set_executable(
            "compiler_so_cxx", [*compiler.compiler_so_cxx, cxx_standard]
        )
        if self.parallel == 1 or len(self.extensions) < 2:
            super().build_extensions()
            return
        with ThreadPoolExecutor(max_workers=2) as pool:
            for _ in pool.map(self._build_isolated, self.extensions):
                pass

    def _build_isolated(self, ext: Extension) -> None:
        # Both reversal extensions compile rev10.cpp. Isolate object files so
        # neither linker can read an unfinished object from the other build.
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
                source + "rev10.cpp",
            ],
            depends=[shared_hash, shared_word, shared_init]
            + [
                source + name
                for name in (
                    "q19_birth64.hpp",
                    "c0_pointed_aperture.hpp",
                    "c0_diagonal_aperture.hpp",
                    "raw_radix_faces.hpp",
                    "c0_suffix_residual.hpp",
                    "clipped_reflected.hpp",
                    "decimal_edges.hpp",
                    "rev10.hpp",
                    "relative_return.hpp",
                    "dense_digitplanes.hpp",
                    "diagonal_actions.hpp",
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
                    "rev10.cpp",
                )
            ],
            depends=[shared_hash, shared_word, shared_init]
            + [
                source + name
                for name in (
                    "causal_add.hpp",
                    "small_radix.hpp",
                    "octal_word_action.hpp",
                    "pair_half_kick.hpp",
                    "phase_diagonal.hpp",
                    "rev10.hpp",
                    "dense_digitplanes.hpp",
                    "diagonal_actions.hpp",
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
