# Guarded family actions and native quality

Period: 2026-12-06 through 2026-12-12 (Sunday–Saturday).

[Week index](README.md)

## Objective

December 6–7 work reused complete source actions before expanding tiles and
bounded the native storage and arithmetic used by those actions.

## Changes

- **2rev10 and 5rev10.** A complete 2rev10 source action can be reused under
  bounded ledgers after the owner and current limits are checked (`191441d8`).
  The 5rev10 source adapter admits its guarded four-tick point on the bounded
  route (`bf29abfc`). Exact fallback remains available for unsupported demands.
  The packed 5rev10 fallback reflects an odd final tick in numeric digit lanes
  and preserves the full width, including internal zero runs (`ff3ad338`).
  [Installed 2rev10 dispatch](../../../tests/validation/reversal/test_installed_double_root_dispatch.py) · [Installed 5rev10 point checks](../../../tests/validation/reversal/test_installed_five_point.py)
- **Octal XOR reversals.** A parent can compose two retained child actions
  after reserving capacity, without reopening their leaves. Literal narrow
  bands clip to the requested span before reading digits while preserving
  canonical width and zero padding. [Installed octal checks](../../../tests/validation/reversal/test_installed_xor_rev8.py)
- **Q19.** A complete frontier supplies a repeat demand before continuation
  setup, provided the stored receipt covers the requested carry window
  (`9fd51bca`). The paired source control still separates 13 and 40. Ordinary
  reverse/add gives 44 for both, while their ordered joint XOR outputs are
  31 and 84. [Installed frontier reuse](../../../tests/validation/reversal/test_installed_q19_complete_action.py)
  Uniform erosion advances the six-phase raw pair-sum cycle in both quiet
  and growing rows. Complementary source intervals retain a pair sum in
  `{10, 14, 16}` while both interiors survive. The checked palindrome
  preimage criteria exclude a hit in the next row (`3a8a4a6a`). An independent
  literal check fixes the physical endpoint beyond the absence window.
  [Physical no-hit proof](../../../proofs/isabelle/families/reverse_add/reverse_complementary_no_hit_physical/Reverse_Q19_Complementary_No_Hit_Physical.thy) · [Endpoint and absence checks](../../../tests/api/test_first_palindrome.py)
  The event query admits the exact integer with decimal runs
  `9^N 1^(2N) 7^N` through `⌊N/2⌋` under its existing horizon and workspace
  limits (`dd4e02d6`). On a 4,096-digit source, the installed ARM64 cold
  API went from 10.82 to 0.11 ms with no digit decode or leaf scan. The
  ordinary endpoint and mismatched-source queries retain exact evaluation.
  The opt-in joint receiver evaluates its first four-tick action directly
  from the folded source (`58d62b44`). An admitted four-tick request
  avoids packed conversion and tile expansion. A refused guard leaves the
  exact receiver available. The joint and ordinary tile routes now share
  one packed continuation loop (`f5bbd4cc`). Installed checks covered a
  tile refusal after completed joint and packed actions, with exact
  continuation from the retained field.
  [Installed joint receiver checks](../../../tests/validation/reversal/test_native_q19_joint4.py)
  [Integer source proof](../../../proofs/isabelle/families/reverse_add/reverse_q19_integer_source_binding/Reverse_Q19_Integer_Source_Binding.thy) · [Guard checks](../../../tests/api/test_q19_complementary_guard.py)
  A palindrome search can reuse an outer-18 inverse-birth source already
  issued by the same owner under the current ledger (`4f13611f`). An
  admitted reset gives different end digits at tick one and all nines at
  tick two, which certifies the first positive hit without opening event
  leaves. Other sources retain the exact event search.
  [Inverse-birth reset theorem](../../../proofs/isabelle/families/reverse_add/reverse_growth/Reverse_EQ_Clock_Transport.thy) · [Reuse and fallback checks](../../../tests/api/test_first_palindrome.py)
- **Power-of-five CF.** The ordered band path skips a redundant cache probe
  when a complete cold band or a retained wide successor already qualifies
  (`fd812ffd`). The existing owner, coefficient budget and ordered fold still
  govern the acquisition.
  The ordered-block API issues a weighted temporal prefix from a complete
  source row in the settled width-five band (`bcd83d0a`). An endpoint and
  clock identity after 150 wraps can still leave a nonzero cubic coefficient.
  The full weighted action closes after 750 wraps. The installed ARM64
  native and pure APIs matched literal coefficients and ran the measured
  near-cycle prefix in under a millisecond, including source acquisition.
  [Weighted prefix implementation](../../../src/number_compiler/sequences/antihydra/mahler_cf_temporal_weight.py)

## Established results

On macOS ARM64, a factor quotient request can now use its available native
periodic tile when a requested band crosses a source seam. The reader checks
the issued source and retains its band cache before and after the native call.
A pure wheel or an explicit runtime disable uses the existing Python tile path.
For 300 fresh-reader 64-bit seam requests, median source-and-reader-inclusive
time fell from 1.57 ms to 0.16 ms on an installed CPython 3.15 wheel. Fifteen
alternating fresh-process M223 CLI pairs gave 165.8 ms and 163.6 ms medians.
The packed bits agreed, and a repeat of the same band reused the cached value.
[Seam and fallback checks](../../../tests/sequences/power_numbers/test_predecessor_tiles.py)

The 2rev10 and 5rev10 native periodic memo uses bounded flat storage with
transactional insertion (`95b2faf3`). A refused insertion preserves existing
entries and the last complete padded band for exact continuation.
[Periodic memo](../../../src/number_compiler/kernels/native_reverse/rev10_periodic_memo.hpp)

Shared unsigned limb arithmetic gained an allocation-free portable product
with exact outgoing carry (`a210e48c`). Independent integer controls checked
the native and forced-portable variants.
[Limb and installed consumer checks](../../../tests/validation/antihydra/test_native_unsigned_limbs.py)

## December 6–7 native quality

The formatting gate uses the Git-discovered C++ inventory and rejects an
ignored tracked input (`8377f560`).
[Native quality commands](../../development.md) · [Native inventory coverage tests](../../../tests/repository/test_native_quality_inventory.py)

The integrated native gate (`3e7278ec`) checks Git-tracked C and C++ sources
and headers with their owning compile contexts. Both ARM64 macOS and Colima
passed formatting, clang-tidy, Include Cleaner and compilation. The installed
extensions retain their CPython initializer symbols through shared C17 entry
points and C++20 factories.

Native Rev10 traverses the completed numeric bank with explicit bounded
stacks (`84cd96d6`, `af370ced`). Fresh ARM64 native and pure wheels matched
short and Cartier results, including the packed continuation after a
refused extension. Matched latency stayed close to baseline.
[Completed bank traversal](../../../src/number_compiler/kernels/native_reverse/dense_macro_bank.hpp)

The optional Rev10 macro routes share one reflected source preparation if
Cartier declines before committing a band (`42fb070c`). The checked
continuation still takes over after a complete band. Installed native and
portable results matched the literal endpoints for both multipliers.
[Dispatch and continuation checks](../../../tests/validation/reversal/test_native_dense_reflected.py)

## Shared carry proof dependencies

The reflected-front readiness and physical continuation theories now have
their own required release session (`e939663d`). Q19 inherits the common
carry theories without loading the reflected-front proof. Isabelle rebuilt
both paths after the split and reused their checked heaps on the repeat run.
[Shared proof sessions](../../../proofs/isabelle/shared/ROOT)

The release runner gained a cache preflight that uses Isabelle's own freshness
check with the selected sessions, build options, and stable checkout
(`11df1a26`). Warm and empty-cache controls distinguished reusable heaps
from required builds without running a proof or issuing release evidence.
[Cache preflight command](../../development.md#reproducible-release-commands)

## Rejected approaches

Matched ARM64 native latency for the memo change was effectively flat. The
portable arithmetic preserves the bounded Antihydra leaf’s opt-in dispatch.

## Validation provenance

Focused installed ARM64 native and pure checks passed for the periodic memo
change. Scoped Q19 identifier and Include Cleaner checks passed on macOS,
with a Colima ARM64 GCC compile of the owning unit.

The standalone Python release lane now passes the same source-bound policy
receipt to its workers as the aggregate release (`db1cefc4`). Independent
policy tests still scan their inputs when no valid receipt is available.
[Policy receipt checks](../../../tests/repository/test_policy_report_handoff.py)

On December 8, the P5 release selector stopped scheduling duplicate
standalone proof roots already covered by the combined release session
(`e14682c5`). The checked dependency closure stayed the same, and the warm
Isabelle run reused its heaps and reproduced all packaged exports byte for
byte. [Proof root selection checks](../../../tests/repository/test_p5_release_root_dedup.py)

Hashlife read-only port validation now batches visit accounting while
preserving the count on refusal (`1c39db22`). The isolated native and pure
C0 installed checks can run on separate workers (`fb47a67b`).
Focused checks passed for the accounting, partitioning and source policy.
[Port validation checks](../../../tests/hashlife/tiles/test_tile_results.py) · [Worker partition checks](../../../tests/repository/test_parallel_release.py)

## Remaining work

General Q19 first-hit and successor transport and the general lifted CF
carry and sheet issuer remain open.

## December 10 quotient backport

A repeated digit region can sometimes reuse a checked response to its
incoming carries. This backport adds bounded ways to make that reuse and
keeps the original digit source available when the check refuses. A tile
can also be compared across two owners by its exact content. Each owner
still controls its own handles and responses.

| Route | Recovered from the reviewed artifacts |
| --- | --- |
| Rev10 | Fixed-pitch station admission from a repeated source grammar. Explicit sides 5–7 use direct scalar gates with no large lookup table. The existing checked Cartier receiver and committed-band handoff remain available. |
| Rev8 | Opt-in native responses for packed octal blocks of 8 to 20 columns, with the existing carry and exact fallback paths. |
| Q19 | Opt-in repeat-aware publication, native recursive border reuse and birth-marker span contraction. Existing width, center, carry order and rollback checks apply. |
| Mahler and CF | Bounded first and second refusals, projective context lifts, and opt-in half-sheet, rotor, and reversed single-row clip reuse. Finite safety classes remain observations of the source. |
| Spatial identity | An exact directed content key over retained ordered tiles, with versioned family and alphabet separation and local handle authority. |

The recovery patch applies to `08ecff46`. The earlier D4 and Q19
patches require intermediate patches unavailable in the local evidence.
Rev10 D4 still needs marked boundary and chart legality at child joins,
directed transport through the SIMD wavefront, and an alias reservation
theorem. The standalone Pow5 point-cylinder receiver still needs a
binding from its admitted spans to the live CF source, together with a
directed refinement and checked wider-ring fallback. These premises are
separate from arbitrary-depth future congruence, which remains open.
[CLI route flags](../../cli.md) · [Proofs and their scope](../../proofs.md)
