# Artifact retention and release operations

## Artifact retention policy

Generated test logs, JUnit XML, JSON measurements, guard reports, profiles,
databases and other run payloads are ignored here. They belong in local run
directories or CI artifact storage. Keep them out of Git.

Reviewed Sunday-start `docs/sprints/week-of-YYYY-MM-DD/` indexes and topic files,
and cross-week retrospectives under `docs/sprints/history/`, are versioned.
All payloads beneath `results/` are local or CI artifacts. See the [sprint index](index.md#sprint-history-and-provenance).
Run-local Markdown reports and Python scripts are ignored
alongside JSON, logs and profiles; there are no extension-wide exceptions.
Already tracked artifacts must be explicitly untracked because `.gitignore`
does not remove them from Git's index. Reproduction tools live under `devtools`, and bounded independent test oracles under `tests/support`.
Historical summaries record what a particular run observed. Their raw artifact
paths describe local outputs and are not downloadable evidence in this checkout.
Historical fingerprints and reported passes do not certify a later source tree.

Set `evidence` to a private, writable directory outside the checkout. Use a
fresh directory for each review and keep its plans and receipts together.
Preserve the original run while reviewing it. Record conclusions, limitations
and source provenance in the reviewed summary.

### Bytecode and interrupted runs

To recover disk space from an inactive run, first save a bytecode inventory
outside that run. The tool selects Python bytecode only when the corresponding
source still exists and leaves run evidence and installed packages in place.

```sh
python -m devtools.checks.run_retention RUN_NAME > "${evidence:?set an external review directory}/bytecode.json"
python -m devtools.checks.run_retention RUN_NAME --apply "$evidence/bytecode.json"
```

Application requires an unchanged inventory and checks running manifests.
Both retention tools inspect the current user's arguments, working directories
and open files. They use `ps` and `lsof` with the Darwin process APIs on macOS,
or `ps` and procfs on Linux. If process evidence is unavailable, apply refuses
to remove files. Review the listed paths before applying either plan.

Local development runs bind their owner PID, process start token and run name
to a locked directory inode. Retention can classify an unfinished run as
interrupted after the owner exits and the lease is free. A reused PID stays
protected. For older local Mac runs without owner metadata, the run directory
and manifest must both predate the current boot, including their last writes.
The original receipt remains unchanged. The bytecode review records its hash
and the interruption reason. Neither classification supplies successful
acceptance or overrides the independent live-path check.

### Git-backed source copies

An inactive source-only copy under `results/` can be classified against a full
Git commit with `python -m devtools.maintenance.artifact_retention
--verify-source-copy results/PATH --source-commit FULL_COMMIT`. The check rejects
missing, modified, untracked and nonregular entries, referenced paths and active
processes. The enclosing completed run must carry matching clean before/after
Git provenance for that commit. For explicit compact retirement, pass `--compact-source-copy results/PATH
--source-commit FULL_COMMIT --manifest "$evidence/source-copy.json"`. The tool
pins the commit under `refs/retention/source/`, writes and verifies the external
manifest, and rechecks the exact tree, references and live processes before
removing the copy. Restore its content from the pinned commit with `git archive`;
the manifest records its paths and original metadata. Keep the manifest and Git
pin. Unique receipts or any other untracked contents prevent classification.
Preserve compact receipts for reproducible products. Keep explicitly designated
release artifacts, live publishing inputs and any unique sources without a
verified recovery path. A build product alone does not establish acceptance.

### Installed package copies

A separate compact operation can retire only a wheel-identical installed
`number_compiler` package tree from a finished, failed, nonreusable historical
run. It retains the wheel, interpreter, environment and original receipts; it
does not archive the disposable package copy. Every installed source must match
the retained wheel, and bytecode must be accepted by the existing run-retention
owner. Unknown files, unaccounted empty directories, links, current-source or
accepted runs, missing artifacts, active processes and references block the plan.

```sh
python -m devtools.maintenance.installed_payload_retirement \
  --plan "$PWD/results/runs/RUN/package-pure/checks/package_release/installed/environment/lib/python3.15/site-packages/number_compiler" \
  --receipt "$evidence/retirement-review.json"
# Review source, toolchain, environment, wheel, payload and dependency hashes.
python -m devtools.maintenance.installed_payload_retirement \
  --apply "$evidence/retirement-review.json" \
  --completion "$evidence/retirement-complete.json"
```

The read-only review binds the source commit and tree, lock blobs, command and
status, toolchain, installed interpreter, wheel, original receipt dependencies
and payload tree. Unrelated unavailable links are retained with exact link
text and lstat metadata; links overlapping the candidate are protected. Apply
holds the run lock, repeats process and reference checks,
pins the source commit and checks each file before unlinking. Both records are
historical only, not valid acceptance. External stores outside this repository
may have references the scan cannot discover and must be reconciled separately.
When the review lists unscanned external directories, apply requires
`--acknowledge-external-references` after each listed directory is reconciled;
the completion record captures that acknowledgement.
A later plan may target only the sibling `site-packages/pip` copy, after the
package retirement completed. Supply `--prior-review`, `--prior-completion`, and
`--prior-index` with their immutable external records. The plan binds those
records, the retained source pin, interpreter, original wheel and environment,
and checks pip against that interpreter's bundled ensurepip wheel and installed
RECORD. Unknown content blocks retirement. The pip distribution metadata,
launchers, configuration, interpreter, wheels and records remain in place;
this does not retire or reproduce the whole environment.

### Failed build environments and wheels

Completed failed, nonreusable package runs may separately retire their generated
installed environment, then the corresponding historical wheel. Each environment
review requires its completed package-copy review and completion; each wheel
review requires its completed environment review and completion. Start with the failed run’s generated environment.

```sh
python -m devtools.maintenance.installed_payload_retirement \
  --plan "$PWD/results/runs/RUN/package-native/checks/package_release/installed/environment" \
  --prior-review "$evidence/package-review.json" --prior-completion "$evidence/package-completion.json" \
  --receipt "$evidence/environment-review.json"
```

The environment classifier checks generated venv scripts, recorded package
files and source-backed bytecode, rejecting unknown originals and links. It
accepts a single-link Finder `.DS_Store` with the standard header and binds its
content in the compact payload hash. The review binds the pinned source, locks,
failed-run and package receipts, total files and bytes, registered worktree
identity, and candidate-scoped live and reference checks. No downloaded
package is rebuilt or smoke-tested. Apply uses the existing `--apply` and
`--completion` interface; external directories require explicit reconciliation
before acknowledgement. The review and completion are not current acceptance.

### Existing functional recovery records

This compatibility procedure applies to existing recovery evidence only.
Do not produce a new rebuild or smoke test for disposal. If a completed
package retirement and prior offline reconstruction already exist, the
following command binds them to the historical recipe.

```sh
python -m devtools.maintenance.installed_payload_retirement \
  --plan "$PWD/results/runs/RUN/package-pure/checks/package_release/number_compiler-0.60.0-py3-none-any.whl" \
  --recovery "$evidence/rebuild.json" --rebuilt "$evidence/rebuilt-py3-none-any.whl" \
  --prior-review "$evidence/installed-review.json" --prior-completion "$evidence/installed-completion.json" \
  --receipt "$evidence/wheel-review.json"
```

The recovery report must include `dependency_artifacts`, a mapping from each
reported `name-version` to its retained absolute wheel path, and `smoke_stdout`,
the retained absolute path of the smoke command's JSON output. The review checks
the actual dependency wheel hashes and metadata against the pinned source and
historical tool versions, and checks the smoke output against its recorded hash
and result. It independently validates each wheel's exhaustive RECORD and compares every
archive member's name, length, content hash, file type and executable bits. It
also binds the rebuild, reported recipe, original receipt, source pin and
current references. Apply uses the same `--apply` and `--completion`
interface and repeats those checks. Functional member equality is distinct from
byte-identical wheel recovery; neither the historical receipt nor this review
establishes current acceptance. For a completed failed historical pure-wheel replay, a subsequent
review can retire the generated rebuild after the original wheel retirement is
complete. Pass the rebuilt wheel as `--plan`, the containing archive root as
`--recovery`, and the completed wheel review and completion as `--prior-review`
and `--prior-completion`. The review scans the archive without following links,
rejects candidate aliases and references to the wheel, rechecks live process
use, the source pin, current recipe inputs, smoke, and the member digest. Apply
repeats those checks. Reconcile every listed unrelated unavailable or external
link and digest-only reference before passing `--acknowledge-external-references`;
that acknowledgement never overrides a candidate reference. The scan reads
the entire archive; inaccessible entries block retirement.
Keep the new replay review and completion outside the scanned archive. The
review streams actionable link and digest references to a sibling immutable
`.inventory.jsonl` file and binds its hash; inspect and retain that file.
Retain the original review, its completion, the replay report, smoke and the
compact replay review and completion. Verify the compact evidence later with
`--verify-replay REVIEW --completion COMPLETION`; this does not need either
wheel and never establishes current acceptance. Future reuse requires a fresh
rebuild and validation; the original wheel bytes are not reconstructed.
### Compacting existing replay records

After a completed replay retirement, `--verify-replay REPLAY-REVIEW
--completion REPLAY-COMPLETION --receipt COMPACT-INDEX` checks the complete
history and streamed inventory and writes a compact immutable index. Verify the
compact index with `--verify-replay COMPACT-INDEX --completion
REPLAY-COMPLETION`; it never grants current acceptance. The index retains the
original review and inventory hashes, relation counts, source/lock identities,
member digest and required smoke and completion bindings.

A separate `--plan BULKY-RECORD --recovery ARCHIVE --prior-review
COMPACT-INDEX --receipt PREDETERMINED-REVIEW` may review either the original
functional review or the streamed inventory. The index specifies each exact
review and completion destination. The candidate-scoped scan checks aliases,
references and live processes, streams unresolved references for reconciliation,
and refuses direct consumers. Apply uses the existing `--apply` interface and
requires acknowledgement for unresolved external references. Each removal
requires its own completed record; a missing bulky record without that record
invalidates compact verification. Retain the compact index, both replay
completion records, recovery report, smoke, and any compact-retirement reviews
and completions. No wheel or source receipt becomes a live acceptance.

A missing, empty or unreadable completion record means the operation did not
finish. Retain the review and investigate the remaining originals. A future
acceptance requires the current installation and wheel. Rebuild from the
pinned source and repeat validation if the original product is unavailable.

### Preserving unique historical inputs

For unique historical material, the optional archive workflow inventories
ignored `results/` without deleting anything. Save its plan and archive outside
the checkout. Run it separately from validation and release commands.

```sh
python -m devtools.maintenance.artifact_retention --plan "$evidence/retention-plan.json"
# Review every unit's keep reasons, file hashes and byte counts in the plan.
python -m devtools.maintenance.artifact_retention --apply "$evidence/retention-plan.json" --archive "$evidence/retired-results.tar.gz"
```

The archive excludes current, release, Isabelle, export and certificate roots.
It leaves wheel and distribution roots and units containing wheels, environment
markers, bytecode or recognized build markers in place for separate review.
The keep rules protect those units against removal by an archive plan. They also preserve references in tracked source or documentation,
current-source runs, runs with active or unreadable manifests, and paths used
by live local processes. They keep the latest attempted and successful receipt
for each evidence filename and proof or release command class, including each
Comma release stage. Older copies remain recoverable in the archive. A saved
plan cannot override these rules.

Application rejects tracked payloads and symlinked output roots, rechecks
the entire inventory, and verifies
every archived payload, link and permission before retirement. It checks the
inventory and activity again after archiving. Changed content, new activity or
unavailable process inspection stops removal. An interruption during removal can
leave partial retirement. The complete verified archive and plan remain the
recovery source. Keep both, including the archive checksum, until the retired
evidence is no longer needed. Inspect archive members before restoring selected
files into an empty staging directory. Compare their SHA-256 hashes with the plan
before copying them back, and preserve any newer outputs.

This retention policy does not change release gates. Full release evidence must
still be generated and checked against the current source, using the existing
process guard and test-run evidence checks. A summary alone cannot satisfy those
checks. See [development guidance](development.md).

Fixtures and required kernel assets belong beside their source owners outside
this output directory. JSON and XML are not globally ignored: legitimate inputs
remain reviewable.

### Operational checks for release tooling

Changes to the runner, Linux launcher or evidence cleanup require a fault
test through the actual CLI in disposable scratch. Use a clean independent
Git repository pinned to the candidate. Commit a broken proof declaration
there and verify that the proof index rejects it before typing, native
checks, wheels or Isabelle start. Repeat with an expired child deadline.
Record elapsed time, cleanup confirmation and the absence of leftover
checkouts. A missing retirement confirmation must quarantine the lease.

For the Linux smoke use `python -m devtools.checks.release linux-smoke --help`.

A successful Linux smoke records its original guard, guest retirement and
artifact identity in the private receipt store. To recheck that evidence,
add `--verify-reuse RUN --native-wheel NATIVE --pure-wheel PURE` to the same
smoke command. Supply the original absolute run directory and the candidate
Linux wheel files. This mode prints the original commit and input digest and
does not launch a guest or issue a new release seal. It requires a clean,
matching tree or an eligible documentation change, matching tools, environment, image, daemon, lease,
wheelhouse and both installed wheel digests. Older runs without an origin
and any mismatches fail closed. Run the normal smoke for changed inputs.

For an edit confined to existing archive Markdown, the development guide,
the documentation catalog or index, or edits and additions to dated sprint
Markdown, use `--suite join --acceptance --document-only` with the original
`--python-receipt`, `--proof-receipt`, landing `--isabelle-cache` and
`--isabelle` executable. The original lanes must cover the same revision,
with no inherited test groups. This checks the current documentation,
repository policy and proof cache, then revalidates the original artifacts,
toolchain and wheel exports. A stale session or changed input requires fresh
acceptance. Verify the Linux smoke separately before landing.

Test a failing guest and verify container retirement before reuse. Record
the file count and bytes of promoted evidence, reject extra clones, virtual
environments and caches, then verify relocation with the originals absent.
The compact archive accepts at most 16,384 distinct objects, 256 MiB per
object and 2 GiB total before compression. Verify a real successful join
against the same clean revision before landing.

### Rechecking a scoped native integration

Use `devtools.checks.native_integration_receipt` under the command guard with
`--base` and `--commit` set to full Git IDs, `--receipt` pointing to the
review index one directory below its evidence root, and `--digest` from the
independent review record. The reviewer must first check the actual changed
paths, compiler transcript, scoped typing, policy, unit and native quality
results and both installed wheel roles. Keep that SHA-256 separately from the
evidence being checked. A digest supplied by the evidence itself cannot
authenticate a review.

This command replays the reviewed evidence inventory against Git and its
pinned artifact bytes. Its scope is limited to the shared reversal build,
local C++ kernel and associated controls. It neither approves new test
semantics nor issues release certification. Substantive Isabelle changes
still require their own affected-session checks.
