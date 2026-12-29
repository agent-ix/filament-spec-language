# QSL-5088 external model rows

These PRISM models are the independent field inputs for ADR-028 §16a. They
hold the transition probabilities, scheduler/workload, horizon and outcome
fixed across the external solver runs.

| Model | Claim | Exact result | Source contract |
| --- | --- | ---: | --- |
| `deliver.prism` | minimum reachability | `24/25` | ADR-028 §15.4 `Deliver`, `under every scheduler` |
| `deliver.prism` | maximum reachability | `99/100` | ADR-028 §15.4 `Deliver`, `under every scheduler` |
| `deliver-even.prism` | reachability | `391/400` | ADR-028 §15.4 `DeliverEven` workload |
| `nofault-1000.prism` | probability of always healthy through 1,000 ticks | `(9,999,999/10,000,000)^1000` | ADR-024 §7.1 `NoFault` |
| `large-sparse.prism` | always healthy through step 10,000 | `1` | QSL-5088 sparse control, deterministic healthy chain |

The Deliver rows terminate after two sends. Both tools' exact engines reject
bounded-until queries, so the equivalent eventual reachability property is
used after the model's two-step terminal boundary. The implementation row
still uses the FSpec bounded event; the state graph and admitted claim are
otherwise identical.

The external runs use PRISM 4.12 with `-exact` (configured epsilon `1e-6`)
and Storm 2.0.0 with `--exact rationals --precision 1e-6 --tolerance 1e-9`.
These tool versions and configured tolerance values are part of the comparison
record. Storm prints an exact rational for NoFault-1000 and decimal forms for
the small results; the small decimals equal the listed rationals.

| Row | PRISM 4.12 build/check | Storm 2.0.0 build/check | Exact result agreement |
| --- | ---: | ---: | --- |
| Deliver (min/max) | exact engine, result `24/25` / `99/100` | exact rationals, same | `24/25`, `99/100` |
| DeliverEven | exact engine, result `391/400` | exact rationals, same | `391/400` |
| NoFault-1000 | model check 33.091 s | 0.086 s | `(9,999,999/10,000,000)^1000` |
| LargeSparse | build 0.186 s / check 0.140 s | build 0.034 s / check 0.008 s | `1` |

FSL's DeliverEven row settled both ordinary and observed runs to `proved`. The
observed phase times were product construction 8.963 ms, repeated sparse matrix
work 0.015 ms, rational solve 0.147 ms, evidence 23.771 ms and independent
checking 56.240 ms. The FSL NoFault profile uses the fixed Attempts domain and
an `always[0,n]` horizon, so n grows the temporal product rather than the
probability distribution. It is an observed-only exact ladder, run in the
Cargo test/debug profile:

| n | End to end | Product construction | Sparse matrix | Rational solve | Evidence | Independent checking |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | 0.358 s | 28.5 ms | 0.197 ms | 0.276 ms | 56.5 ms | 162.0 ms |
| 100 | 2.780 s | 223.8 ms | 36.5 ms | 1.68 ms | 518.2 ms | 1.883 s |
| 300 | 11.240 s | 774.9 ms | 747.8 ms | 6.85 ms | 1.707 s | 7.826 s |
| 1,000 | 123.761 s | 2.940 s | 27.102 s | 43.3 ms | 12.074 s | 81.085 s |

Independent checking is the largest measured phase at n=1,000. The measured
NoFault-1000 run is below ten minutes, but remains much slower than the external
Storm result; these debug-profile timings do not establish the release-profile
comparison target. The large-sparse claim is stated as a supported threshold
query, probability at least `9/10` for the bounded always-healthy event. Its
deterministic chain has 10,001 states and transitions and exact result 1. The
earlier unsupported qualitative-threshold attempts are not used as evidence.

FSL's observed large-sparse control settled at 1. Its debug-profile test took
891.130 s end to end; observed phases were product construction 22.823 s,
sparse weighted sums 19.384 ms, rational solve 110.023 s, evidence 71.856 s
and independent checking 287.685 s. This row ran to completion and is retained
as a real comparison; it is not a censored result. The FSL test includes both
the ordinary and observed request, so the phase numbers describe the observed
request while end-to-end includes both.
