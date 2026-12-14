# Contributing to Number Compiler

## Start locally

Create a virtual environment, install the editable package and development
tools with the [matching constraints](docs/development.md#environment-and-native-execution),
then run `number-compiler --list-families`. An editable install picks up
Python changes immediately. Rebuild affected native extensions before testing them.

## Choose the owner

Trace the request from the [public API](docs/cli.md) to the
[owner of the source and its actions](docs/architecture.md). Keep family
admission rules there. Share arithmetic only where the inputs, outputs and
guards agree. Add a focused regression with an independent expected result
and a case that must refuse or use the exact fallback.

## Verify the change

Use the [guarded runner](docs/development.md#unit-and-exhaustive-validation-suites)
for tests. For example, to check the documentation catalog and links, run

```sh
python -m devtools.checks.release --suite unit --select tests/repository/test_docs_index.py
```

Follow the [release gates](docs/release-status.md) for affected paths. Check
changed proofs in their registered Isabelle sessions and verify the proof
index. Test installed behavior from a fresh wheel. For performance changes,
compare the same requests with acquisition included and report cold and warm
costs separately. Keep validation limits intact and state any unverified cases.

## Commit the change

Use [Conventional Commits](docs/development.md#commit-subjects). Keep each
change with its tests and use the family or subsystem as the scope, as in
`fix(rev10): preserve the incoming carry on reflected hits`.
