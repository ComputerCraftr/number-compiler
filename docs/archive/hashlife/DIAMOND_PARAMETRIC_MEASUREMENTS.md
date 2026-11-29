# Frozen direct parametric diamond measurements

The v1 candidate **does not pass the requested performance release gate**. Reverse/add fails to complete every temporal cold-point case at N=16..256 within the fixed limits. Collatz completes the N=16 cold point, but its subsequent width query times out; higher powers time out or exceed the cache budget. Passing audits of the retained objects after these attempts does not establish completed N=256 point or width acceptance.

The frozen source fingerprint was
`c068ef4dc00c29d91b73f0c208c501b821eaf580534b462eb3ec18d943fccd73`. The
analysis separated work, retained-resource units, role inventory and workspace
peaks. Failed observations remained unavailable rather
than being treated as completed samples.

## Execution and measurement method

The frozen candidate compared original-source and width queries with separate
construction, retained-resource and workspace accounting. An independent
scalar oracle checked completed outputs. Missing samples remained unavailable,
not zero-work observations.

## Temporal cold-point results

Reverse/add cold points did not complete within the recorded limits. Collatz
completed its smallest cold point but its following width query did not. Higher
powers timed out or exceeded the cache budget.

## Warm replay is measured separately from retained growth

Warm replay, retained state and execution work were measured separately.
Representation audits of the retained objects could not turn an unfinished
query into a completed result.

## Completed Collatz spatial series and source-construction cost

The fixed-step Collatz width series supported a limited spatial observation.
Source construction was charged separately. It did not establish temporal
scaling for larger powers or reverse/add.

## Retention, workspace, and materialization

Ownership checks distinguished source geometry, canonical functions and
spatial bindings. Logical slots, nodes and separate workspace peaks were not
summed into a byte-accurate memory claim.

## Reproduction and historical scope

The frozen runs used different routes and instrumentation from earlier
canonical lookup and fixed-source studies. Their results are not interchangeable.
Bimachine composition closure and measured resource acceptance are separate
claims. The available closure argument did not discharge the failed execution
and resource gates in this checkpoint.
