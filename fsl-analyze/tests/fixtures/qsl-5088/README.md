# QSL-5088 external model rows

These PRISM models are the independent field inputs for ADR-028 §16a. They
hold the transition probabilities, scheduler/workload, horizon and outcome
fixed across the external solver runs.

| Model | Claim | Exact result | Source contract |
| --- | --- | ---: | --- |
| `deliver.prism` | minimum reachability | `24/25` | ADR-028 §15.4 `Deliver`, `under every scheduler` |
| `deliver.prism` | maximum reachability | `99/100` | ADR-028 §15.4 `Deliver`, `under every scheduler` |
| `deliver-even.prism` | reachability | `391/400` | ADR-028 §15.4 `DeliverEven` workload |
| `nofault-1000.prism` | fixed-workload probability of always healthy through 1,000 ticks | `(9,999,999/10,000,000)^1000` | ADR-024 §7.1 `NoFault` |
| `large-sparse.prism` | always healthy through step 10,000 | `1` | QSL-5088 sparse control, deterministic healthy chain |

The Deliver rows terminate after two sends. Both tools' exact engines reject
bounded-until queries, so the equivalent eventual reachability property is
used after the model's two-step terminal boundary. The implementation row
still uses the FSpec bounded event; the state graph and admitted claim are
otherwise identical.

NoFault's external DTMC matches the fixed `Even` workload: each healthy tick
has survival probability `9,999,999/10,000,000`, and the fault state is
absorbing. This avoids comparing FSL's fixed workload with external scheduler
extrema. Rewards are absent from this probability-only objective.

The external runs use PRISM 4.12 with `-exact` (configured epsilon `1e-6`)
and Storm 2.0.0 with `--exact rationals --precision 1e-6 --tolerance 1e-9`.
These tool versions and configured tolerance values are part of the comparison
record. Storm prints an exact rational for NoFault-1000 and decimal forms for
the small results; the small decimals equal the listed rationals.

| Row | PRISM 4.12 build/check | Storm 2.0.0 build/check | FSL exact result |
| --- | ---: | ---: | --- |
| Deliver (min/max) | exact engine, result `24/25` / `99/100` | exact rationals, same | `24/25`, `99/100` |
| DeliverEven | exact engine, result `391/400` | exact rationals, same | `391/400` |
| NoFault-1000 | DTMC, 2,001 states / 3,001 transitions; construction 0.125 s / check 38.086 s | DTMC, same states/transitions; construction 0.029 s / check 0.101 s | `(9,999,999/10,000,000)^1000` |
| LargeSparse | build 0.186 s / check 0.140 s | build 0.034 s / check 0.008 s | `1` |

FSL's DeliverEven row settled both ordinary and observed runs to `proved`. The
observed phase times were product construction 8.963 ms, repeated sparse matrix
work 0.015 ms, rational solve 0.147 ms, evidence 23.771 ms and independent
checking 56.240 ms. The FSL NoFault profile uses the fixed Attempts domain and
an `always[0,n]` horizon, so n grows the temporal product rather than the
probability distribution. It is an observed-only exact ladder, run explicitly
in the Cargo test/debug profile, outside the default integration path:

| n | End to end | Product construction | Sparse matrix | Rational solve | Evidence | Independent checking |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | 0.514 s | 44.3 ms | 0.770 ms | 0.379 ms | 106.6 ms | 238.3 ms |
| 100 | 2.954 s | 257.7 ms | 75.5 ms | 1.71 ms | 509.0 ms | 1.975 s |
| 300 | 15.151 s | 783.4 ms | 1.569 s | 9.94 ms | 2.399 s | 10.120 s |
| 1,000 | 183.124 s | 4.031 s | 60.804 s | 68.0 ms | 16.753 s | 100.686 s |

Independent checking is the largest measured phase at n=1,000, followed by
sparse weighted sums. The measured NoFault-1000 run is below ten minutes, but
remains much slower than the external Storm result; these debug-profile timings
do not establish the release-profile comparison target. The large-sparse claim
is stated as a supported threshold query, probability at least `9/10` for the
bounded always-healthy event. Its deterministic chain has 10,001 states and
transitions and exact result 1. The earlier unsupported qualitative-threshold
attempts are not used as evidence.

FSL's observed large-sparse control settled at 1 in 488.377 s end to end in the
test/debug profile. Observed phases were product construction 24.055 s, sparse
weighted sums 42.964 ms, rational solve 112.354 s, evidence 71.907 s and
independent checking 276.711 s. This row ran to completion and is retained as a
real comparison; it is not a censored result. The profile test is opt-in
because the full case takes several minutes in the test/debug profile.
