# Documentation migration and provenance

This is the old-path map for superseded authored prose. The
[research syntheses](index.md#research-syntheses) preserve the mathematical
assumptions and claim boundaries; weekly records preserve implementation
status. The per-report source identities and historical release disposition
are in [repository hygiene evidence](sprints/history/hygiene-disposition-2026-09-20.md).

Externally supplied decimal pair research remains verbatim at
[`DECIMAL_PAIR_QUOTIENT_RESEARCH.md`](archive/reverse-add/DECIMAL_PAIR_QUOTIENT_RESEARCH.md)
with SHA-256
`023599ebc89d1f17601bb84f4fda49c2daaff3308a39e3a7179630cd41683cbe`.

## September 27 Sunday-start sprint correction

Sprint folders use their Sunday start date and cover Sunday–Saturday.
The former W39 records are categorized under the September 20 and September 27 weeks.
September 20 records formerly filed in W38 belong to the September 20 week.
The September 26–27 comma rank record is retained once in its completion week,
with the original two-day scope explicit.

The older September 7–13 and September 14–20 aggregate syntheses cannot be
reliably split into daily events. They remain cross-week retrospectives under
`docs/sprints/history/`; Sunday-start weekly indexes link to them without claiming
new dates. The retrospective summaries retain the source identities and
dated outcomes of the original records.

## September 22 research/sprint separation

Thirty-four implementation and evidence records were moved out of the shared,
Collatz, Antihydra/Mahler and reverse/add papers. Their mathematical definitions,
assumptions, scoped counterexamples and current obligations remain in those
papers, with links to the dated records. No external archive was edited.

| Original material | Preserved destination | Scope |
| --- | --- | --- |
| September 20 reverse/add carry recovery, spatial grammar, slab comparison and cutover measurements | [September 20 evidence](sprints/week-of-2026-09-20/README.md#additional-dated-evidence) | Missing-evidence qualifications and source fingerprints retained |
| September 20 Mahler proof builds, fractional census, reachable grammar and event pruning | [September 20 evidence](sprints/week-of-2026-09-20/README.md#additional-dated-evidence) | Finite validation remains separate from source-global claims |
| September 21–22 shared audits and family integrations | [September 20–26 topic records](sprints/week-of-2026-09-20/README.md#provenance-and-reading-guide) | Original implementation snapshots and their later supersession remain explicit |
| Collatz source-macro and cycle measurements | [September 21–22 evidence](sprints/week-of-2026-09-20/README.md#additional-dated-evidence) | Construction boundaries and cold/warm qualifications retained |

The [placement guide](development.md#documentation-placement) governs evidence summaries.

## Checkpoint evidence capsules

The archive was not an external-source collection.  Most entries were authored
research or implementation checkpoints.  Ten redundant repository-status
reports were removed after the following evidence was retained.  `Document
SHA-256` fingerprints the exact removed Markdown.  “Not recorded” means that
the checkpoint did not contain that evidence; it must not be inferred from a
later run.

| Removed checkpoint | Document SHA-256 | Source and recorded outcome | Command / limits | Review scope | Preserved destination |
| --- | --- | --- | --- | --- | --- |
| CLEANUP RESULTS report | `45ea0bf75a9148d331ae587ad733ef333312910ade63577fc282a1a9114b7d81` | No source fingerprint or independent result; five-line pointer to the canonical cleanup report | Not recorded | Not recorded | [shared synthesis](research/shared.md) and retained [canonical cleanup report](archive/repository-and-algebra/CANONICAL_CLEANUP_RESULTS.md) |
| COMPILER DEBT RESULTS report | `6f6811c6f8fe86f99649f58b0562b54802e1433ad14bb2d51f079fd05e6e1c1d` | No source fingerprint; inventory of consolidation and dead-code changes | Not recorded | Self-report only | [shared synthesis](research/shared.md) |
| EARLY CANONICAL RELEASE RESULTS report | `a8793133bb27b2c134eb6ec61ee4c83f75de8741d9ac988ff2eb0b25e09c7cf2` | No source fingerprint; early canonical-runtime measurements, superseded by later bounded metrics | Commands were named in prose; no durable resource guard | Self-report only | retained [canonical cleanup report](archive/repository-and-algebra/CANONICAL_CLEANUP_RESULTS.md) and [HashLife metrics integrity report](archive/hashlife/HASHLIFE_METRICS_INTEGRITY_RESULTS.md) |
| EARLY CANONICAL RESULTS report | `78cdbc3e016d74e8c09e7dd1ea9b51c4dbb35ce4287c212fc6951d1f6eab0fc3` | No source fingerprint; earlier canonicalization measurements | No durable command/guard record | Self-report only | retained [canonical cleanup report](archive/repository-and-algebra/CANONICAL_CLEANUP_RESULTS.md) |
| ITERATIVE REPOSITORY CLEANUP RESULTS report | `4022ea69e5fc29219d23aa07e4fbfcf3cd11499b275bb77b2cf6754e4b6393c0` | No source fingerprint; records recursion removal and policy coverage, with no complete gate outcome | Named policy test only; no resource guard | Self-report only | [development](development.md) and [shared synthesis](research/shared.md) |
| RELEASE RESULTS report | `cb482cb8b6f085fbed965f5f115779f20a53911eb153289966508c9285edcca2` | Source `994fa53f9182`: 4,348 passed, 10 unchanged absorption failures, 380.09 s; Ruff, strict mypy, and structural checks reported passing | Exact invocations and resource limits not recorded | Self-report; no independent reviewer identified | this table and retained raw historical evidence where present |
| REPO LAYOUT report | `f1884b21c4f39c1b5452418a861fd0790f90f7467e5a706afaeb934b2e8ae632` | No source fingerprint or validation outcome; obsolete ownership map | Not applicable | Not recorded | [architecture](architecture.md) |
| STATUS report | `9d77f422399ca408012991870e5deef578e0ccf1e2487638d079b420af71d1b3` | No source fingerprint; reported 2,862/2,862 tests at an unidentified old checkout | Exact invocation and limits not recorded | Self-report only | this table; superseded by [release status](release-status.md) |
| TECH DEBT CLEANUP RESULTS report | `3a14d4339f902712b7ea81217c2da208f4012285ea132658a7e99a02ba1d352b` | No source fingerprint; implementation cleanup inventory, no complete gate outcome | Not recorded | Self-report only | [development](development.md) and [shared synthesis](research/shared.md) |
| TEST RESULTS report | `4d3076fa812f747bb19a91da97ad99ba321237dc61bca304e68b9388a602130d` | Source `994fa53f9182`: 4,348 passed / 10 failed in 380.09 s. Source `64244f87626f`: 4,324 passed / 10 failed in 386.08 s. An earlier unidentified tree reported 1,901 passed in 519.85 s. | Serial, unfiltered suite was stated for `64244f87626f`; exact command, memory limit, and tool versions not recorded | No independent reviewer identified; targeted checks were author-run | this table and retained topic reports |

The report map records where historical summaries moved. Use the tracked
sprint and research links for evidence available in a checkout. Names in the historical report map identify migrated documents. Raw evidence, where retained,
remains with its source revision in local or CI storage.

## Superseded authored reports

| Former report | Weekly record | Maintained research |
| --- | --- | --- |
| adversarial release audit 2026 09 13 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| antihydra production and proof 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [antihydra-mahler](research/antihydra-mahler.md) |
| associated action integration 2026 09 14 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| candidate shadow recovery audit 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [fermat-mersenne](research/fermat-mersenne.md) |
| carry harmonic port actions report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| cli clock cylinder cleanup report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| cli performance release audit 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| clock coordinate growth audit report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| clock quotient growth audit report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| collatz free consumer growth report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [collatz](research/collatz.md) |
| collatz harmonic port actions report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [collatz](research/collatz.md) |
| collatz support integration audit 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [collatz](research/collatz.md) |
| constructor quotient proof audit report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| continuation growth audit report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| cylinder cli adversarial audit 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| cylinder cli release fixes 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| cylinder collapse audit report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| cylinder helix rays report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| cylinder p0 release gates 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| cylinder skew observers report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| digit cli cutover priority 2026 09 14 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| endpoint seam powering audit report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| future consumer cleanup report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| geometry derived carry report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| growth coboundary directional quotients report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| mirror pair residue quotient report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| mod9 skew state removal report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| performance agent closure 2026 09 13 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| physical bound clock refinement 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| port valued mealy actions report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| prime clock owner audit 2026 09 13 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [primes-goldbach](research/primes-goldbach.md) |
| prime source rank release 2026 09 13 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [primes-goldbach](research/primes-goldbach.md) |
| production p0 followup report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| production p0 integration report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| production shadow jet release blocker 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [fermat-mersenne](research/fermat-mersenne.md) |
| publisher antihydra p0 followup 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [antihydra-mahler](research/antihydra-mahler.md) |
| GEOMETRY FIRST ETALE TILE APPLICABILITY report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [fermat-mersenne](research/fermat-mersenne.md) |
| etale isabelle proof report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [fermat-mersenne](research/fermat-mersenne.md) |
| five bit folded square report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [fermat-mersenne](research/fermat-mersenne.md) |
| multiplication consumer congruence report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| primary carry jet restoration report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| radix64 mirror refinement report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| square consumer congruence report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [fermat-mersenne](research/fermat-mersenne.md) |
| square forcing lifetime report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [fermat-mersenne](research/fermat-mersenne.md) |
| decimal pair algebra report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| reverse add source publisher audit 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| reverse forcing alphabet transducer report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| reverse radial hypergeometric elimination report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| shadow cylinder proof contract 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [fermat-mersenne](research/fermat-mersenne.md) |
| shared action adversarial audit 2026 09 14 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| shared action cleanup 2026 09 14 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| skew cylinder return owner 2026 09 19 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| skew scheduler unification 2026 09 13 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| source chart selector fusion 2026 09 19 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| support owner repair 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| temporal clock jump proofs report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| behavior reuse 5a9490c69f221f08 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| behavior reuse 9d08662e4491d83c report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| causal reuse 7c150a182c8ff17e report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| 196 bilateral cascade 2026 09 19 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 bilateral residual 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 carry length 2026 09 19 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 centered events 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 centered jump proof 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 centered residual 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 cli admission 2026 09 19 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 cocycle owner cleanup 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 composed ports 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 cylinder arrow 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 cylinder carry admission 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| grammar audit report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 cylinder range 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 forcing slp 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| independent audit report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 four step regions 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 growth consumer research 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 growth pullback 2026 09 19 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 hypergeometric crt 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 interface normalization 2026 09 19 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 lacunary production 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| audit report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 live forcing 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 mealy construction attempt 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 no growth cylinder 2026 09 19 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 nth20 diagnosis 2026 09 19 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 parameter region 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 pumped grammar 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| adversarial review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 radial clock cleanup 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 radial sections 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 source coboundary 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 source ray correction 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 source scheduler cutover 2026 09 19 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 symbolic local channels 2026 09 20 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| 196 temporal transform 2026 09 19 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| active behavior release blockers 2026 09 09 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| adversarial quotient audit 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| adversarial quotient fixes 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| adversarial release 2026 09 13 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| antihydra integration 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [antihydra-mahler](research/antihydra-mahler.md) |
| associated action integration 2026 09 14 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| admission selection followup report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| audit expansion final report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| audit expansion followup report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| construction followup report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| cli output path audit report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| cold path audit report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| fixed width growth audit report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| reverse temporal constructor audit report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| followup before combined diagnostic fix report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| extractor construction audit report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| followup before signature diagnostic fix report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| followup report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| extractor construction audit report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| occurrence prefix followup report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| 196 validation audit report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| prefix admission followup report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| earlier causal review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| earlier prefix fragment review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| prime proof scope report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [primes-goldbach](research/primes-goldbach.md) |
| prime initialization followup report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [primes-goldbach](research/primes-goldbach.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [primes-goldbach](research/primes-goldbach.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [primes-goldbach](research/primes-goldbach.md) |
| scheduler demand followup report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| construction frontier report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| independent review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| bounded interface 2026 09 08 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| canonical reuse 2026 09 09 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| carry domain cleanup 2026 09 09 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| carry domain reuse 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| carry harmonic ports 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| cli clock deck 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| cli performance 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| clock coordinate growth 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| clock quotient growth 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| collatz directional views 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [collatz](research/collatz.md) |
| collatz harmonic ports 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [collatz](research/collatz.md) |
| collatz hensel cylinders 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [collatz](research/collatz.md) |
| collatz hensel validation 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [collatz](research/collatz.md) |
| collatz output budget 2026 09 19 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [collatz](research/collatz.md) |
| independent signoff report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [collatz](research/collatz.md) |
| remaining family construction audit report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [collatz](research/collatz.md) |
| collatz output quotient 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [collatz](research/collatz.md) |
| continuation growth 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| collatz README report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [collatz](research/collatz.md) |
| coordinate morphisms 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| cylinder p0 release 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| cylinder ray restoration 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| cylinder skew observers 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| disconnected quotient audit 2026 09 09 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| endpoint seam powering 2026 09 11 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| family first cli 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| future consumer cleanup 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| geometry derived carry 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| growth coboundary directional 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| memory incident 2026 09 08 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| mirror pair quotient 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| morphism connection 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| no classical production 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| performance agent closure 2026 09 13 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| port valued mealy 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| prime source rank 2026 09 13 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [primes-goldbach](research/primes-goldbach.md) |
| prime wheel owner 2026 09 13 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [primes-goldbach](research/primes-goldbach.md) |
| production p0 2026 09 11 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| publisher antihydra p0 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [antihydra-mahler](research/antihydra-mahler.md) |
| python quality cleanup 2026 09 14 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| quotient integration 2026 09 09 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| quotient reuse 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| reverse consumer schema audit 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| reverse contextual residuals 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| reverse executor cutover 2026 09 14 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| reverse factored carrier 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| reverse isabelle 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| reverse quotients 2026 09 08 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| reverse run controls 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| reverse threshold cocycle 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| reverse threshold geometry 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [reverse-add](research/reverse-add.md) |
| shadow recovery audit 2026 09 12 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [fermat-mersenne](research/fermat-mersenne.md) |
| shared action adversarial audit 2026 09 14 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| shared action cleanup 2026 09 14 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| skew cylinder return owner 2026 09 19 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| skew scheduler unification 2026 09 13 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| independent review report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| skew state removal 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| source chart selector fusion 2026 09 19 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| 196 temporal constructor frontier report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [reverse-add](research/reverse-add.md) |
| source image construction 2026 09 19 report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| independent arithmetic review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| independent cross family review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| performance frontier review report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| proof scope report | [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md) | [shared](research/shared.md) |
| temporal clock proofs 2026 09 10 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| unit suite cleanup 2026 09 09 report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |
| PROFILE report | [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md) | [shared](research/shared.md) |

## Evidence rule

A durable checkpoint records the source identity, scoped result, relevant
theorem assumptions and oracle status, and any supersession. Keep required
artifact identities and release provenance. Exact invocations, tool versions
and run diagnostics belong in the guarded evidence manifest. An earlier pass
applies to its recorded source.

Weekly topics follow the Sunday-start calendar in the
[documentation guide](development.md#documentation-placement).
