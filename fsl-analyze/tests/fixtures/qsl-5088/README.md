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

### Field measurements on terra, 2026-12-29

Each tool ran once per model in a separate process, sequentially. Run
`prism MODEL.prism MODEL.props -exact -epsilon 1e-6` with PRISM 4.12 and
`storm --prism MODEL.prism --prop MODEL.props --exact rationals --precision 1e-6 --tolerance 1e-9`
with Storm 2.0.0. For Storm on Deliver, substitute
`--prop 'Pmin=? [ F "delivered" ]; Pmax=? [ F "delivered" ]'` because its
parser requires a separator between the two properties. Both tools add
self-loops to deadlocks. No row was censored.

All clocks are in seconds. Build and check are the tools' reported times,
with separate checks for Deliver minimum and maximum. Wall is the entire
process timed by `/usr/bin/time -f '%e'`, including startup and printing.
Storm reported 0.000 s at millisecond resolution for the small checks.

| Row | States / transitions | PRISM build / check | PRISM wall | Storm build / check | Storm wall |
| --- | ---: | ---: | ---: | ---: | ---: |
| Deliver (min/max) | 5 / 11 | 0.084 / 0.036 + 0.016 | 1.28 | 0.020 / 0.000 + 0.000 | 0.05 |
| DeliverEven | 5 / 7 | 0.033 / 0.012 | 0.90 | 0.024 / 0.000 | 0.04 |
| NoFault-1000 | 2,001 / 3,001 | 0.143 / 43.383 | 44.66 | 0.026 / 0.083 | 0.14 |
| LargeSparse | 10,001 / 10,001 | 0.289 / 0.111 | 1.58 | 0.032 / 0.009 | 0.06 |

Both tools gave exact results of `24/25` and `99/100` for Deliver, `391/400`
for DeliverEven and `1` for LargeSparse. The full NoFault-1000 fractions
matched byte for byte. The SHA-256 of each decimal numerator, slash,
decimal denominator and trailing newline was
`31a9e865412b516829c67b697b87e9cec85c47cc56d9f01f0b68e747c4bd7781`.
Storm's NoFault-1000 construction and checking took 0.109 s combined,
giving a 0.327 s comparison point at 3× through answer.

### Release measurement boundary

The linked clock starts before request intake. It stops after the public
`NativeResult::write_to` has written and flushed the canonical result to a
local file. File creation, serialization and publication are included.
Readback, independent decimal powers and reporting follow that clock.
Serialization runs from encoder entry to the first destination write and
is part of writer time. Each item has its own construction-through-answer
clock, so Deliver's second answer excludes the first item's evidence.

For the required NoFault ladder at horizons 10, 100, 300 and 1000, record
construction P, sparse work plus rational solve C, evidence production E,
independent checking V and measured intake, preparation, settlement and
publication F. Report any unattributed wall separately. The 1000-step
engineering limits in milliseconds are P ≤ 25, C ≤ 5, E ≤ 10, V ≤ 35,
F ≤ 25 and complete accepted wall ≤ 100. These limits require a certified
exact result, successful independent replay, adjacent bound parity and
zero ordered fallback. An unsupported result has no performance credit.

Deliver's scheduler extrema and DeliverEven's fixed workload remain
explicit-product controls. The stationary calculation only covers a
closed two-action survival process. It provides no evidence about MDP
end components, improper schedulers, mixed-sign reward divergence or
undefined expectations. Those cases retain the ordinary proof rules.

### Historical FSL debug timings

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
