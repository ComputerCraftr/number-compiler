# Documentation

## Find your task

- **Run a query:** [CLI families and capabilities](cli.md#find-a-family-or-capability),
  [typed Python queries](cli.md#typed-python-queries), and [metrics](metrics.md).
- **Understand a family:** start with its [research synthesis](#research-syntheses).
- **Trace an implementation:** [architecture](architecture.md) and
  [proof-to-production boundaries](proved-to-production.md).
- **Change or validate the project:** [development tasks](development.md),
  [formal proofs](proofs.md), and [current release gates](release-status.md).
- **Review dated outcomes:** the [Sunday-start sprint history](#sprint-history-and-provenance).

## Current findings

- Antihydra updates a running balance as its tape changes. Start with the
  conditional result on when the balance must go negative and what remains
  open for the blank-start machine.
  [Antihydra and Mahler](research/antihydra-mahler.md#a-conditional-result-for-z-safe-orbits)
- The checked Comma source cycle establishes the unique infinite stream from
  20. `comma` reads its terms, and `comma-branches` reads the 314-fork
  period of safe choices. [Comma terms and forks](research/comma.md)
- `2rev10` writes the decimal digits backwards and doubles the result.
  For seed 1, the checked readout can find up to 18 low binary digits
  after entry without writing out the whole number. Reverse/add and
  `5rev10` have their own checked readouts.
  [Reverse/add](research/reverse-add.md) · [Decimal reversal products](research/rev10.md)

## Usage

- [CLI reference](cli.md) and [reversal commands](cli-reversal.md)
- [Powers of five and continued fractions](cli-continued-fractions.md)
- [Antihydra](cli-antihydra.md), [Collatz](cli-collatz.md) and [Comma](cli-comma.md)
- [Metrics reference](metrics.md)
- [Production reporting inventory](reporting-inventory.md)

## Architecture

- [From proof to production](proved-to-production.md)
- [Package ownership and execution](architecture.md)
- [HashLife optimization and construction boundaries](hashlife-optimization.md)

## Research syntheses

Start with a family's reading guide for an example, the current result and
its scope, and a route to the mathematics. [Documentation placement](development.md#documentation-placement)

- [Antihydra arithmetic, literal machine, and Mahler action](research/antihydra-mahler.md)
- [Decimal comma cylinders and A367620 prefix certificates](research/comma.md)
- [Reflected decimal multiplication for 2rev10 and 5rev10](research/rev10.md)
- [Octal XOR reversal and indexed digit bands](research/xor-rev8.md)
- [Reverse/add source-bound temporal construction](research/reverse-add.md)
- [Collatz physical time, events, and Hensel cylinders](research/collatz.md)
- [Prime ranks, wheel actions, and Goldbach obligations](research/primes-goldbach.md)
- [Fermat and Mersenne square actions and terminal certificates](research/fermat-mersenne.md)
- [Shared actions, cylinders, and resource ownership](research/shared.md)

## Proofs and development

- [Formal proof index, assumptions and build commands](proofs.md)
- [Balanced dyadic constructor: production refinement map](proofs/balanced-dyadic-refinement.md)
- [Development task index](development.md)
- [Environment and native execution](development-environment.md)
- [Validation, release commands and limits](development-validation.md)
- [Artifact retention and release operations](development-retention.md)

## Current status

- [Release gate table](release-status.md)

## Sprint history and provenance

Weeks run **Sunday–Saturday**, named by their Sunday start date. Each weekly
index links to categorized implementation and validation records.

- [December 27–January 2](sprints/week-of-2026-12-27/README.md)
- [December 20–26](sprints/week-of-2026-12-20/README.md)
- [December 13–19](sprints/week-of-2026-12-13/README.md)
- [December 6–12](sprints/week-of-2026-12-06/README.md)
- [November 29–December 5](sprints/week-of-2026-11-29/README.md)
- [November 15–21](sprints/week-of-2026-11-15/README.md)
- [November 8–14](sprints/week-of-2026-11-08/README.md)
- [November 1–7](sprints/week-of-2026-11-01/README.md)
- [October 25–31](sprints/week-of-2026-10-25/README.md)
- [October 18–24](sprints/week-of-2026-10-18/README.md)
- [October 11–17](sprints/week-of-2026-10-11/README.md)
- [October 4–10](sprints/week-of-2026-10-04/README.md)
- [September 27–October 3](sprints/week-of-2026-09-27/README.md)
- [September 20–26](sprints/week-of-2026-09-20/README.md)
- [September 13–19](sprints/week-of-2026-09-13/README.md)
- [September 6–12](sprints/week-of-2026-09-06/README.md)

Earlier aggregate summaries cross Sunday boundaries; they retain their original
coverage as retrospectives, not weekly records:

- [September 7–13 retrospective](sprints/history/2026-09-07--2026-09-13/README.md)
- [September 14–20 retrospective](sprints/history/2026-09-14--2026-09-20/README.md)
- [Historical repository hygiene and validation disposition](sprints/history/hygiene-disposition-2026-09-20.md)
- [Historical API and CLI migrations](sprints/history/api-cli-migrations.md)
- [Historical research and preserved external reports](history.md)
- [Document migration and provenance](provenance.md)

The [history index](history.md) includes curated superseded approaches and
externally supplied reports. The [document catalog](catalog.toml) records each
maintained page's role.
