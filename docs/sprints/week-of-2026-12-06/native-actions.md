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
- **Power-of-five CF.** The ordered band path skips a redundant cache probe
  when a complete cold band or a retained wide successor already qualifies
  (`fd812ffd`). The existing owner, coefficient budget and ordered fold still
  govern the acquisition.

## Established results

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

## Rejected approaches

Matched ARM64 native latency for the memo change was effectively flat. The
portable arithmetic preserves the bounded Antihydra leaf’s opt-in dispatch.

## Validation provenance

Focused installed ARM64 native and pure checks passed for the periodic memo
change. Scoped Q19 identifier and Include Cleaner checks passed on macOS,
with a Colima ARM64 GCC compile of the owning unit.

## Remaining work

Q19 still needs a source-issued joint word with both aligned carries and
checked first-hit or complete-absence-plus-successor transport before a cold
event query can skip leaf expansion. The bounded action hits above leave
general spatial closure open across the families. Full clang-tidy, Include
Cleaner and format acceptance across macOS and Colima remains open.
