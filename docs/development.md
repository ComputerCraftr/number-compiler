# Development

Use this index to find the current commands and policies. Keep raw evidence in
local run storage and put reviewed dated outcomes in their
[Sunday-start sprint topics](index.md#sprint-history-and-provenance).

## Environment and native execution

Set up a locked environment, build native extensions, or select an optional
route in the [environment guide](development-environment.md).

### Native route examples

```bash
NUMBER_COMPILER_ENABLE_NATIVE_REVERSE=1 number-compiler 5rev10 --seed 73 --nth 1024
NUMBER_COMPILER_ENABLE_CF_RECIPROCAL=1 NUMBER_COMPILER_ENABLE_CF_CONTINUANT=1 number-compiler antihydra --nth 0 --no-value --info arithmetic.continued-fraction --safety-horizon 4096
```

```bash
NUMBER_COMPILER_ENABLE_NATIVE_REVERSE=1 NUMBER_COMPILER_ENABLE_REV10_DENSE=1 \
  number-compiler 5rev10 --seed 73 --nth 1024 --format json
```

### Optional 2rev10 reflected cut

See the [reflected cut](development-environment.md#optional-2rev10-reflected-cut).

### Optional 2rev10 return miter

See the [return miter](development-environment.md#optional-2rev10-return-miter).

### Guarded edge checkpoints

See [guarded edge checkpoints](development-environment.md#guarded-edge-checkpoints).

## Commit subjects

Use the [commit and hook policy](development-validation.md#commit-subjects).

## Executable source policy

Review [source and proof checks](development-validation.md#executable-source-policy).

## Unit and exhaustive validation suites

Choose the [guarded suite and its resource limits](development-validation.md#unit-and-exhaustive-validation-suites).

## Reproducible release commands

Use the [release commands and evidence rules](development-validation.md#reproducible-release-commands).

## Shared audit and arithmetic owners

See [shared owners](development-validation.md#shared-audit-and-arithmetic-owners).

## Execution and proof ownership

See [execution and proof ownership](development-validation.md#execution-and-proof-ownership).

## Resource-controlled diagnostics

Use the [diagnostic commands and profiling rules](development-validation.md#resource-controlled-diagnostics).

### Documentation placement

The catalog’s versioned `size_policy` sets soft line ceilings for each reference
role. Landing compares both Git trees and excludes verified generated CLI tables.
For growth above 10% or 100 lines, crossing a ceiling, or adding to an oversized
guide, set `DOCS_STRUCTURAL_REVIEW` to explain the before and after structure.
Changes to limits or to a role’s effective ceiling also require a
`docs(docs-refactor)` commit. Keep examples readable and split by reader task.

- **Release status:** one current disposition per gate, a short remaining
  requirement and a link to its evidence owner. Do not copy run counts, timing
  tables, receipt lists or previous dispositions into this page.
- **Weekly sprints:** the owning topic records changes and the evidence needed
  to assess them. Keep the source identity, durable outcome, measurement scope
  and concise open obligations. Summarize the reason for an unresolved gate or
  a useful rejected approach. Keep machine paths, commands, run diagnostics,
  fixture setup and detailed counters with local evidence or executable tests.
  Record meaningful before/after comparisons once. Completed dated records
  describe their original checkout.
- **Research papers:** definitions, propositions, assumptions, proof sketches,
  counterexamples and open mathematical constructions. Link to sprint evidence
  and release status. Do not duplicate test tallies, operational failure logs or
  patch-by-patch implementation histories. A theorem's hypothesis or a genuine
  counterexample remains relevant even after an implementation bug is fixed.
- **Architecture and API guides:** current responsibilities and user-visible
  behavior. The proof index owns formal statements, assumptions and build
  references. The CLI and development guides own supported commands and
  execution limits.

Weeks run Sunday–Saturday. File a topic once in its completion week and state
its actual date range; keep the weekly index short. Use Git for prior versions
and ignored run artifacts for detailed diagnostics. Removing a superseded
summary does not require creating another history page or deleting raw evidence.
Externally supplied archived documents retain their original text.

Register maintained pages in [docs/catalog.toml](catalog.toml). Check links and headings with
`devtools.checks.docs_index` through the guarded validation runner after edits.
The check reads every tracked Markdown file and requires local link targets
to exist in Git. It also checks Markdown heading fragments. External URLs
are outside this offline check.
A documentation change cannot close a failing execution or proof gate.

## Artifact retention policy

Review the [artifact retention and release operations guide](development-retention.md)
before retiring generated outputs. Preserve designated wheels, source inputs,
live leases and required evidence.
Check Git provenance, historical receipts and current consumers before disposal.
Do not rebuild or smoke-test disposable outputs to delete them.

### Operational checks for release tooling

Use the [CLI fault controls](development-retention.md#operational-checks-for-release-tooling).

### Rechecking a scoped native integration

See [scoped native integration checks](development-retention.md#rechecking-a-scoped-native-integration).
