# Benchmarking

This guide defines how to run benchmarks and compare a candidate with current
main. Decisions use only measurements collected live for the current A/B run;
no stored measurements or past results are comparison inputs.

## Running the benchmarks

| Axis | Command | Bench file | Input generator |
| --- | --- | --- | --- |
| Parser: nesting depth and volume | `make bench-parser` | `benches/parser.rs` | `src/parse.rs` |
| Checker: call chain and independent functions | `make bench-checker` | `benches/checker.rs` | `src/check.rs` |
| CST identity hashing against source bytes | `make bench-cst` | `benches/cst.rs` | `src/parse.rs` |
| Model layer on an N-type `DomainPackage` built through FR-154 intake | `make bench-model` | `benches/model.rs` | `src/model.rs` |
| Evaluator cost per call frame | `make bench-evaluator` | `benches/evaluator.rs` | `src/check.rs` |
| Evaluator kernels against plain Rust | `make bench-evaluator_kernel` | `benches/evaluator_kernel.rs` | `src/kernel.rs` |
| Evaluator kernels against the JIT | `make bench-evaluator_jit` | `benches/evaluator_jit.rs` | `src/kernel.rs`, `fsl-jit` |
| Checker: Text-reachable recursive cluster | `make bench-text_cluster` | `benches/text_cluster.rs` | `src/text_cluster.rs` |
| Model check: `mc/state_graph` (plain and symmetric), `mc/safety` (invariant and deadlock), `mc/liveness`, `mc/frame_candidates`, `mc/observation` | `make bench-mc` | `benches/mc.rs` | `src/mc.rs`, `src/world.rs` |
| Direct assignments: `mc/frame_candidates/assignments` (swap and step, solved and enumerated) | `make bench-frame_candidates` | `benches/frame_candidates.rs` | `src/mc/frame_candidates.rs` |
| Protocol reach `reach/workers` at 1, 2, 4 and all workers | `make bench-reach` | `benches/reach.rs` | `src/mc.rs`, `src/world.rs` |
| Canonical state-key encoding `key/encode` | `make bench-key` | `benches/key.rs` | `src/mc.rs`, `src/world.rs` |
| EN-4 Okamoto sampling `en4/sample` at 1, 2, 4 and all available workers | `make bench-en4` | `benches/en4.rs` | `src/mc.rs`, `src/world.rs` |
| Package emit/read and end-to-end replay request | `make bench-package` | `benches/package.rs` | `src/package.rs`, `src/world.rs` |
| Counts, refusal boundaries, one-shot large inputs and peak RSS | `make bench-probe` | `src/bin/fsl-bench-probe.rs` | all of the above |

`make bench` runs all Criterion suites. Each target runs
`cargo bench --locked -p fsl-bench --bench <axis>`, and criterion options go
through `BENCH_ARGS`. Run benches with `-p fsl-bench`, never `--workspace`;
other crates' dev-dependencies can enable `filament-exact/test-support` and make
the meter log every charge.

The EN-4 harness applies Criterion's filter before building the model or
running its sample-count preflight. A filtered cell such as
`make bench-en4 BENCH_ARGS='en4/sample/400/1'` builds only epsilon 400 and runs
only the one-worker cell; it does not preflight or build epsilon 120 or 48.

The assignment suite measures one expansion of a prepared Cell with two
fields over `Int[0, r]`, at ranges 3, 10 and 30. `swap` assigns both fields;
`step` assigns `a` and leaves `b` open. The solved clauses and their equivalent
`(post) = true` reference clauses run through the same current engine.
Parsing, model admission and initial-state preparation happen before timing.
Times are per expansion; throughput is expansions per second.

The generator test observes exact candidate charges through adjacent
`max_candidates` budgets. Each expansion charges one argument vector, then
one unit per generated candidate. At range 99, `swap` charges 2 solved and
10,001 enumerated; `step` charges 101 solved and 10,001 enumerated. Both
forms return equal ordered successors and findings. These are engine budget
observations, separate from the generator fingerprints described below.

For a live comparison of the two algorithms already present in the engine,
alternate the `assignments/.*/enumerated` and `assignments/.*/solved` filters
for five rounds. Record each round and host load, then use the median and
session-noise calculation below. This compares equivalent clause forms on
current code; it does not reconstruct a historical implementation.

The evaluator-kernel target also runs its Rust report tool before and after
Criterion so it can identify and summarize only estimates from that invocation.

### Widening redefinitions in model assembly

`make bench-model BENCH_ARGS='model/widening_redefinitions'` runs two rows at
1,000, 4,000 and 16,000 object types. Each generated package has one field per
type; the root field refers to the deepest package type and every direct
specialization widens that field to a reference to the root. `normalize/N`
times FR-150 normalization of that package. `assemble/N` times
`PackageDeclarations::assemble_units` with the parsed unit and selected model
prepared outside the timed region. The smallest-shape test and each benchmark
setup assert that every package type and field assembles and that widening
fields settle to the root field's package type.

### Evaluator kernels

`make bench-evaluator_kernel` runs the `evaluator/kernel` group. It measures
`sum(n) = if n > 0 then n + sum(n - 1) else 0`, a three-comparison recursive
kernel, and a sequence fold, each at sizes 5 and 10. The generator is
`fsl_bench::kernel::KernelCase`; each interpreter call is paired with its
plain-Rust reference. After Criterion completes, the target prints the live
estimates in ns per frame and ns per logical operation, plus the
interpreter-to-Rust ns-per-operation ratio. Recursive kernels use `size + 1`
frames and `size` logical operations; the fold uses one frame and one logical
operation per sequence element. The report reads only estimates written by
that invocation, so a filtered run does not reuse an earlier estimate. The
checked package and arguments are exposed by `KernelCase` for reuse by another
evaluator backend.

Each input is built through the layers' public API. A change behind that API
needs no benchmark change; an API change requires updating its generator. Each
generator has a smallest-size test so invalid inputs fail in `make ci` before
benchmark time.

The JIT suite uses the same `KernelCase` packages and sizes as
`evaluator/kernel`. It verifies interpreter and supported JIT results against
the plain-Rust reference before measuring. Preparation, interpreter calls and
supported JIT calls are separate Criterion rows. The report includes the
prepared code-byte counter and computes the call count where preparation cost
is recovered from the per-call saving over the interpreter. A kernel that the
current JIT reports unsupported is recorded as unsupported and has no JIT
timing or break-even value. This suite measures those kernel shapes only; it
does not stand in for the 10,000-unit FR-295 parity population or the CG-2
cross-target measurements.

`make bench-jit-parity` runs the default-seed FR-295 10,000-unit parity
population against the interpreter and JIT. It prints summed preparation
wall time, run time per compared call, generated code bytes, compile work
units, parity totals, the break-even call count and the current host target.
Break-even compares the added JIT preparation time with the per-call saving
over the interpreter. The profile excludes repeated calls that the parity
runner performs only to check determinism. It records wall time around backend
preparation and function calls; it does not split a call into generated-code,
shim, metering and entry components.

#### QSL-1943 / ADR-035 CG-2 measurements

Measurements below are from Titan, x86_64 Linux. The parity runner used seed
`5860111297542706225` and completed 10,000 units with 1,263 discarded,
194,420 compared calls, no findings and no unsupported entries.

| Workload | JIT preparation | Interpreter preparation | JIT run | Interpreter run | Rust reference | JIT code bytes | Compile work units | Break-even calls |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| FR-295, 10,000 units | 6,526.604 ms | 2.053 ms | 199.756 ms | 365.255 ms | — | 10,730,750 | 363,790 | 7,664,719 |
| `sum`, size 5 | 325.452 µs | — | 5.366 µs/call | 7.455 µs/call | 1.23 ns/call | 1,233 | 24 | 156 |
| `sum`, size 10 | 333.536 µs | — | 10.144 µs/call | 13.797 µs/call | 1.25 ns/call | 1,233 | 24 | 92 |

The parity result puts CG-3 condition 3 in the reopened state: summed JIT
preparation and run time is 6,726.360 ms, versus 365.255 ms for interpreter
calls. Break-even is a workload estimate, not a claim that this 10,000-unit
run recovered its preparation cost.

| Target | Clean `fsl-jit` build | Cargo.lock packages added vs `origin/main` | Executable-memory unsafe sites | Result |
| --- | ---: | ---: | ---: | --- |
| x86_64 Linux | 1,104.24 s | 0 | 4 | Measured on Titan with an empty target directory; lockfile changes add dependency edges only |
| aarch64 Linux | — | — | — | No aarch64 Linux host is configured |
| aarch64 macOS | — | — | — | No Apple Silicon macOS host is configured |

The current PR adds zero package records to `Cargo.lock` relative to
`origin/main`. For historical context, the baseline JIT installation change
from `312f22d3c5f5cffbd49f39e5ec1f1523323d3562^` to
`312f22d3c5f5cffbd49f39e5ec1f1523323d3562` added 39 net package records: 41
new package identities and two old identities replaced.

The current call API reports total call time and has no component timing hooks.
Meter is the concrete `filament-exact::Meter`, charged from JIT entry code,
kernel shims and evaluator helpers; separating it requires an opt-in meter hook
in that dependency plus timers at the native-entry and shim boundaries. A
process performance-counter profile cannot attribute these costs by source
component, and per-charge clocks may materially perturb the short calls. The
four-way component profile is therefore not measured; the proposed hook and
its proof plan are under design review. Those target builds and component
measurements remain outstanding; the x86_64 results alone do not close CG-2.

The JIT dependency is optional in `fsl-bench`. The `jit` feature enables the
kernel JIT benchmark and report binary; `jit-parity` additionally enables
qualification and the parity runner. The corresponding Make targets set these
features. The separate `command-bench` feature enables command-backed probes
and end-to-end cases, whose command crate also supplies the JIT backend. The
default library and parser/property-generator paths do not compile Cranelift.

### Package emit and read (NFR-141)

`make bench-package` runs the separately selectable `package/emit`,
`package/read` and `replay/request` groups at 1, 10 and 100 timed models.
`package/emit` also runs at 250, 500 and 1,000 timed models for the QSL-1929
scaling measurement. The fixture's source-token and source-node ceilings scale
with M so the 1,000-model input remains a checked workload. Each model has one object
type with one clock and one integer value, one operation, one pre/post timed
transition and one temporal claim. `src/package.rs` prepares the models and
checked package before timing; the emit row calls the package emitter and the
read row admits the already emitted bytes through the evaluation-package
reader. The replay row executes one end-to-end function replay request over
the same source package. The invocation-local reporter prints Criterion's
live estimates as milliseconds per package for emit/read and milliseconds per
request for replay; emit/read also print the 1→10→100 scaling exponent.
`BENCH_ARGS='package/emit'`, `package/read` or `replay/request` selects one
axis. Parse-call counts are collected separately with the `counters` feature
at the replay spine's parser boundary using a caller-owned counter, so timed
Criterion replay does not include counter overhead.

### End-to-end performance cases

`make bench-performance_cases` runs named FSL commands from an explicitly
provided, separately checked-out `filament-examples` tree. Pass the checkout as
a Make argument; `cargo bench` builds the FSL libraries in release mode for
each revision. This campaign excludes the JIT, per the QSL-4864 scope:

```sh
make bench-performance_cases \
  BENCH_EXAMPLES_ROOT=/path/to/filament-examples
```

The Criterion groups are `zone`, `exact_probability`, `analyze`, `prove`,
`counterexample_replay`, and `examples`. The example-backed rows resolve
commands and expected exit codes from `examples/<system>/example.toml` at
runtime and call FSL's public `run` and `analyze` APIs.
`lock/analyze-served-weak-each` is explicitly documented as an analyze request
that replays its counterexample before reporting; its timing covers the whole
analyze request, including exploration and replay. The
`examples/rover/safe-stop-in-time` row measures the rover tutorial request from
request intake through the complete command result. The `prove/source/certified`
row uses the public `fsl-command::prove` API and requires certification; it
prepares its request and dependency documents before Criterion timing.

For one-case wall time and peak RSS, use a fresh probe process per case:

```sh
cargo run --release --locked -j 4 -p fsl-bench --features command-bench --bin fsl-bench-probe -- \
  peak-rss rover timed-zone-deadline-holds \
  /path/to/filament-examples
cargo run --release --locked -j 4 -p fsl-bench --features command-bench --bin fsl-bench-probe -- \
  peak-rss prove
```

The probe reports the manifest case's expected outcome, elapsed milliseconds,
and the probe process's peak RSS in KiB, including request setup. A case a
revision cannot run returns an error; the A/B record must mark that revision
unsupported.

For a capped, one-input time and peak-RSS measurement, run the probe separately
for each emission scale. Fixture setup is excluded from `wall_ms`; `peak_rss_kib`
is the emitter worker process's lifetime peak and therefore includes fixture
preparation. The package emit probe accepts any positive model count, and each
process measures one scale so the process-wide RSS values do not accumulate across rows.
Use `timeout 15m` around each invocation and retain its output, including a
timeout as an incomplete scale rather than rerunning it under a different name.
For the four QSL-1929 points, use counts 100, 250, 500 and 1,000. The Criterion
axis provides the sampled emission time; use the probe for one-shot elapsed time
and peak RSS. Compute and report the log-log exponent from the same four points.

To capture the fixture's exact package bytes without timing a second emission,
set `FSL_BENCH_CAPTURE_PACKAGE` to a new output path on a `package emit` probe
invocation. The probe creates the file exclusively and refuses to overwrite an
existing capture.

The isolated replay RSS probe starts a fixture-preparation child and then a
fresh replay child. Preparation compiles the checked fixture and writes a
benchmark-local request artifact. The replay child reconstructs the prepared
request from that artifact before starting its wall-time timer; it does not
build the checked package or emission. Its peak RSS is process-wide and
includes artifact decoding and request reconstruction, but excludes the
fixture-preparation process. The report requires numeric positive RSS in KiB.

For the five-round A/B protocol, build both variants in this ticket's single
worktree. A's Criterion binary is current `origin/main` production code plus
this PR's benchmark-only FSL patch. Its A-only feature patch temporarily changes
the bench crate's `counters` feature to an empty feature so Cargo can resolve the
real-main `fsl-replay` without the candidate-only seam. The Criterion build does
not enable `counters`; the replay seam is absent from A's production sources.
Reverse the A-only patch before applying the replay counter-seam patch and
building A's separate probe with `counters` enabled. B's Criterion binary is the
candidate; B's separate probe binary includes the same counter harness and
replay seam. The report JSON
intentionally records side labels and measurements only; it does not infer a
binary's source from the checkout that happens to run the report.

```sh
git fetch origin main
git status --short
mkdir -p target/package-recorder target/package-a-bench target/package-a-probe target/package-b-bench target/package-b-probe
git diff --binary origin/main...HEAD -- Cargo.toml Cargo.lock fsl-bench > target/package-bench-harness.patch
git diff --binary origin/main...HEAD -- fsl-replay > target/package-replay-counter.patch
git switch --detach origin/main
git apply target/package-bench-harness.patch
git apply fsl-bench/qsl-1919-a-disable-replay-counter-feature.patch
CARGO_TARGET_DIR=target/package-recorder cargo run --locked -j 4 -p fsl-bench --features command-bench --bin fsl-bench-package-report -- build-bench target/package-a-bench
git apply --reverse fsl-bench/qsl-1919-a-disable-replay-counter-feature.patch
git apply target/package-replay-counter.patch
CARGO_TARGET_DIR=target/package-recorder cargo run --locked -j 4 -p fsl-bench --features command-bench --bin fsl-bench-package-report -- build-probe target/package-a-probe
git reset --hard origin/main
git switch <candidate-branch>
CARGO_TARGET_DIR=target/package-recorder cargo run --locked -j 4 -p fsl-bench --features command-bench --bin fsl-bench-package-report -- build-bench target/package-b-bench
CARGO_TARGET_DIR=target/package-recorder cargo run --locked -j 4 -p fsl-bench --features command-bench --bin fsl-bench-package-report -- build-probe target/package-b-probe
CARGO_TARGET_DIR=target/package-recorder make bench-package-ab BENCH_PACKAGE_A_BENCH_TARGET=target/package-a-bench BENCH_PACKAGE_B_BENCH_TARGET=target/package-b-bench BENCH_PACKAGE_A_PROBE_TARGET=target/package-a-probe BENCH_PACKAGE_B_PROBE_TARGET=target/package-b-probe BENCH_PACKAGE_A_RESULTS=target/package-a-results.json BENCH_PACKAGE_B_RESULTS=target/package-b-results.json
```

Proceed only when `git status --short` is empty. If the PR branch needs to be
rebased onto the fetched main, do that on the same branch before building; if
the harness patch does not apply cleanly to current main, stop and reconcile
the branch before collecting any measurements.

The A/B Criterion runs do not compile counters; their only difference is
candidate production code, with the identical FSL benchmark harness. The A/B
probe runs compile the identical counter seam and harness on both sides. The
reporter alternates A then B for five rounds and uses 10 Criterion samples per
estimate. `run-ab` collects the complete matrix in one invocation. When the
host's measurement limit requires one measurement per command, use the
filter-scoped form below. Each `run-ab-cell` command measures exactly one axis
at one M, or one replay RSS size, while retaining five alternating A/B rounds.
Run `start` once after builds, with the same `CARGO_TARGET_DIR` as every cell
command. Use one results directory per side; each command creates one unique
cell file and refuses to replace an existing file.

```sh
export CARGO_TARGET_DIR=target/package-recorder
locked-build run \
  --class point --owner peter@titan:QSL:codex-lead-1 --ticket QSL-1919 -- \
  timeout 15m env CARGO_TARGET_DIR=target/package-recorder \
  cargo run --locked -j 4 -p fsl-bench --features command-bench --bin fsl-bench-package-report -- start
mkdir -p target/package-a-results target/package-b-results
# Repeat once for each of the nine axis/M pairs and three RSS sizes.
locked-build run \
  --class block --owner peter@titan:QSL:codex-lead-1 --ticket QSL-1919 -- \
  timeout 15m env CARGO_TARGET_DIR=target/package-recorder \
  cargo run --locked -j 4 -p fsl-bench --features command-bench --bin fsl-bench-package-report -- \
  run-ab-cell package/emit 1 target/package-a-bench target/package-b-bench \
  target/package-a-probe target/package-b-probe \
  target/package-a-results target/package-b-results
# Each cell is a separate locked-build request. Select axis package/emit,
# package/read or replay/request and M 1, 10 or 100. Use this separate form
# for each RSS size:
locked-build run \
  --class block --owner peter@titan:QSL:codex-lead-1 --ticket QSL-1919 -- \
  timeout 15m env CARGO_TARGET_DIR=target/package-recorder \
  cargo run --locked -j 4 -p fsl-bench --features command-bench --bin fsl-bench-package-report -- \
  run-ab-cell rss 1 target/package-a-bench target/package-b-bench \
  target/package-a-probe target/package-b-probe \
  target/package-a-results target/package-b-results
locked-build run \
  --class point --owner peter@titan:QSL:codex-lead-1 --ticket QSL-1919 -- \
  timeout 15m env CARGO_TARGET_DIR=target/package-recorder \
  cargo run --locked -j 4 -p fsl-bench --features command-bench --bin fsl-bench-package-report -- \
  report-ab-aggregate target/package-a-results target/package-b-results
```

The aggregate requires the exact twelve expected files on both sides, each
containing one exact cell and five complete rounds. It rejects missing/failed
rows, duplicate or extra JSON files, missing load records, and files whose
session ids differ from one another or from the active marker. It prints each
cell's load records, per-round measurements,
medians, session noise, parse-call checks, and emit/read scaling exponents.
Keep every raw per-cell file and diagnostic. Do not rerun a failed cell under
new output names or combine files from separate `start` sessions. A cell file
is reserved before its first round and checkpointed after each completed
round. If a measurement fails or the 15-minute timeout interrupts it, that
file remains with an error or fewer than five rounds; the aggregator rejects
it. The same cell command refuses to overwrite the file. Preserve the partial
file and its diagnostic, and do not rerun the cell with another filename as a
substitute. For the unfiltered path, `report-ab <A-results.json> <B-results.json>`
prints the same full-matrix summaries and checks.

Do not rerun a failed or invalid full session under new result filenames.
Preserve the original raw result files and diagnostics. A retest requires
explicit authorization for a whole new session; record the prior result paths
and the retest authorization with the new evidence. Never replace a failed
round with a loaded rerun or select a subset of rounds.

## Comparing a candidate with current main

For package axes, the commands above are the source/build procedure. The
general steps below define the five-round comparison and threshold only.

1. Use the ticket's single worktree. Build A's Criterion binary from
   `origin/main` plus the FSL harness patch, then build A's probe separately
   after applying the replay counter seam. Build B's Criterion and probe from
   the candidate using separate target directories. Retain the exact build
   commands with the evidence; the report does not claim source identity from
   the reporter checkout.
2. In one session, alternate A and B for five rounds each on the same machine;
   record load average before and after every round. For Criterion axes, each
   round runs the named axis at every required size. For isolated probes, each
   round starts a fresh process at every required size.
3. For each benchmark, calculate each side's median of its five point estimates.
4. Calculate the session noise from those ten live observations: the largest
   of A's and B's MAD/median and, for criterion runs, the widest 95%
   confidence-interval half-width divided by its estimate. Probe runs use the
   two sides' MAD/median because they do not report criterion intervals.
5. B is faster only if its median is below A's median by more than that session
   noise. A smaller difference is no change.
6. Record every round for both sides. Do not select favorable rounds or reuse
   measurements from an earlier session as a threshold.

The A/B runs are the comparison. No fixed table variance or earlier
measurement collection supplies a decision threshold.

## Model-check, reach, key and sampling axes

Each axis has an input generator in `src/mc.rs`, a size knob, a
smallest-size test that fails in `make ci` when the generator stops
producing a valid input, a measurement plan (`spec/assurance/MP-007` to
`MP-011`) and a name under `make bench` (a criterion group, selectable with
`BENCH_ARGS='<axis>'`, for example `make bench-mc BENCH_ARGS='mc/state_graph'`)
and under `make bench-probe` (`fsl-bench-probe mc <axis> <sizes>`).

| Axis (criterion group; probe axis) | Input generator and size knob | Unit |
| --- | --- | --- |
| `mc/state_graph` (`state_graph`, `state_graph_symmetric`) | `ring_state_graph(n, k, symmetric)`: `n` objects each cycling `k` values, `k^n` states; symmetric declares one class of all `n` keys | seconds per call; states and edges per second |
| `mc/safety` (`safety`, `deadlock`) | `ring_safety(n, k)`: the same ring with the invariant `always holds(c.v <= k-1)`; `deadlock` checks deadlock freedom | seconds per call; states and edges per second |
| `mc/liveness` (`liveness`) | `ring_liveness(n, k)`: `always eventually holds(c.v = 0)` under `fair weak each step`, over the product with the property automaton | seconds per call; states and edges per second |
| `mc/frame_candidates` (`frame_candidates`) | `wide(m, r)`: one object, one contract-free operation writing `m` fields of `Int[0, r]`, `(r+1)^m` candidates per expansion | seconds per call; edges per second |
| `mc/observation` (`observation`) | `observation(R)`: a two-state model beside `R` unrelated object types and populations in the same domain package | seconds per call |

The `mc/observation` Criterion case constructs one `ModelSystem` and its
initial state before timing, then warms the system's first observation so the
population catalog is admitted once. Each timed call observes that state on
the same system. This isolates repeated observation work from model-system
construction while keeping state completeness and extents in each observation.
| `reach/workers` (`reach_1`, `reach_2`, `reach_4`, `reach_all`) | `protocol(b)`: `b` parallel attempts of one operation, reached under `Sc` with 1, 2, 4 and all available workers | seconds per call; states and edges per second |
| `key/encode` (`encode`) | `keys(n, f)`: a state of `n` objects of `f` integer fields | seconds per call; key bytes |
| `en4/sample` (`sample`) | `service(eps)`: the `Service` model, `P95` by Okamoto, indifference `eps` in ten-thousandths; each 400, 120 and 48 case runs with 1, 2, 4 and all available workers, drawing about 10^3, 10^4 and 10^5 samples | seconds per call; samples per second |

The probe reports, per run, states, edges and samples with their rates over
the timed run (building the input is excluded) and peak RSS. `fsl-bench-probe
mc-marginal <axis> <small sizes> -- <large sizes>` runs the small input and
then the large one in one process and prints the peak RSS the large run added
per state it added; peak RSS is monotone, so the pair must ascend.

The QSL-1911 engine probe is a separate, untimed diagnostic. Run
`cargo run --locked -j 4 -p fsl-bench --features engine-probe --bin
fsl-bench-probe -- mc-engine-probe <safety|liveness> <objects> <values>` to
report engine-observed atom evaluations per admitted product state and raw
liveness expansions per distinct model key. It uses two atoms and reports the
raw counts and denominators alongside those ratios; `n/a` means the
denominator was zero.

Peak RSS prints a number on Linux (`VmHWM`) and macOS (`getrusage(RUSAGE_SELF)`
through nix's safe API). Darwin reports `ru_maxrss` in bytes; the probe converts
it to KiB. Compare runs on the same OS, and treat macOS measurements made with
the earlier `vmmap` reader as a separate series.

### Workload counters

`cargo test -p fsl-bench --features counters` enables the `counters` feature
(off by default). It adds `fsl_bench::counters`, which counts states, edges,
generated candidates, canonical encodes, atom evaluations and expansions of
each axis's smallest input, and a test asserts those totals so that a
generator change cannot silently change the workload. The qualified core
forbids a mutable global (FR-284), so the counts are taken at public seams: a
breadth-first search through `TransitionSystem` for expansions, edges,
candidates, encodes and states, and the bench's own `ModelLetters` for atom
evaluations. A candidate an expansion generates and a contract rejects is not
visible at that seam, so generated candidates equal edges. The `reach/workers`
and `en4/sample` axes report the engine's own states, edges and samples
instead.

These counters fingerprint the generator, not the engine run being timed:
expansions, edges, generated candidates, canonical encodes and states come
from the bench's own search over the plain model, so they do not move when an
engine change makes the engine expand, encode or generate less, and they
cannot show that improvement. For `mc/liveness` at 2x2 the search counts 4
states and 8 edges while `check_model` explores 12 product states and 28
edges. The engine-reported states and edges (`Work`) are what the probe
rates and the criterion throughput use.

### Symmetry on `mc/state_graph`

A state-graph claim is decided per key of the population. With a symmetry
class over all keys, the run keeps one orbit representative as the claim's
instance and quotients by the subgroup that fixes it. For `n` interchangeable
rings of `k` values that is `k * C(k + n - 2, n - 1)` states (18 at 3x3), not
the 10 orbits of the full group, and two objects reduce nothing. A
`symmetric` size therefore measures this reduced graph.

### Canonical identity diagnostics

With the default-off `engine-probe` feature, `fsl-bench-probe
mc-identity-probe <state_graph|state_graph_symmetric|liveness|encode> <n> <k>`
runs the existing axis once with the caller-owned `ModelCheckProbe`.
For `encode`, `k` is the field count and the probe reads the same initial
identity twice. Ordinary Criterion builds omit the feature and the model
input contains no observer field.

The snapshot separates whole raw-state writes by the unmetered provider,
caller-budgeted provider and tree-based `ModelKey` encoder. These count writer
attempts, including refusals, rather than individual JSON events or identity
leaf-cache writes. Transition counts are transition-order memo misses;
symmetry counts are object sort-key writes, not whole-state identities.
The raw counters include renamed states produced by nontrivial symmetry.
Object sort-key counts are reported separately. Product framing counts are writes in liveness's `encoded_key` method on
product-key cache misses; they are not raw-state writes. Completed raw model
expansions and their emitted successor counts include revisits before
explorer deduplication. The returned `Work` reports the engine's stored graph
or product states and edges separately. Existing generator fingerprints are
not engine encode counts.

### QSL-1838/1839 fingerprint and spill evidence

These one-shot measurements use the same `ring_safety` model, 4 objects × 8
values (4,096 product states and 16,384 edges), in four separate fresh
processes per probe family. Fingerprint mode uses the fixed `0x11` × 32-byte
seed from `run_engine_probe`; spill mode uses a 1,024-byte resident
frontier/seen-set ceiling. Each command was admitted with
`ix-build run --class block --ticket QSL-1839`.

The engine probe reports bytes charged by EN-1, not process RSS. The identity
column counts retained canonical keys in exact mode and fixed-width identity
buffers in fingerprint mode, including the SeenSet identity (which spill may
write to disk). The other 320 bytes per state are the fixed state and monitor
charge; fingerprinting does not reduce that amount.

| Mode | Product states | Total charged | Identity charged | Other charged | States/s | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Exact, memory | 4,096 | 18,833,408 B (4,598 B/state) | 17,522,688 B (4,278 B/state) | 1,310,720 B (320 B/state) | 896.3 | 195,168 KiB |
| Fingerprint64, memory | 4,096 | 1,712,128 B (418 B/state) | 401,408 B (98 B/state) | 1,310,720 B (320 B/state) | 876.8 | 53,664 KiB |
| Exact, spill | 4,096 | 18,833,408 B (4,598 B/state) | 17,522,688 B (4,278 B/state) | 1,310,720 B (320 B/state) | 730.7 | 183,856 KiB |
| Fingerprint64, spill | 4,096 | 1,712,128 B (418 B/state) | 401,408 B (98 B/state) | 1,310,720 B (320 B/state) | 720.2 | 52,720 KiB |

The fingerprint memory run used 16,385 key inputs. Compared with exact memory,
fingerprint memory charged about 90.9% fewer bytes and used about 72.5% less
peak RSS; this single run was about 2.2% slower. With spill enabled, the
single-run throughput was about 22.7% slower in exact mode and 21.7% slower in
fingerprint mode than the corresponding memory run. Peak RSS was 5.8% lower
for exact spill and 1.8% lower for fingerprint spill. These are individual
samples, not multi-round estimates.

Exact command axes were `mc-engine-probe safety 4 8` and `mc safety 4 8`;
fingerprint axes were `safety_fingerprint64`; the spill axes append `_spill`.
The exact/fingerprint timing commands were respectively:

```sh
cargo run --locked -j 4 -p fsl-bench --features command-bench --bin fsl-bench-probe -- mc safety 4 8
cargo run --locked -j 4 -p fsl-bench --features command-bench --bin fsl-bench-probe -- mc safety_fingerprint64 4 8
cargo run --locked -j 4 -p fsl-bench --features command-bench --bin fsl-bench-probe -- mc safety_spill 4 8
cargo run --locked -j 4 -p fsl-bench --features command-bench --bin fsl-bench-probe -- mc safety_fingerprint64_spill 4 8
```

The matching storage commands were:

```sh
cargo run --locked -j 4 -p fsl-bench --features engine-probe,command-bench --bin fsl-bench-probe -- mc-engine-probe safety 4 8
cargo run --locked -j 4 -p fsl-bench --features engine-probe,command-bench --bin fsl-bench-probe -- mc-engine-probe safety_fingerprint64 4 8
cargo run --locked -j 4 -p fsl-bench --features engine-probe,command-bench --bin fsl-bench-probe -- mc-engine-probe safety_spill 4 8
cargo run --locked -j 4 -p fsl-bench --features engine-probe,command-bench --bin fsl-bench-probe -- mc-engine-probe safety_fingerprint64_spill 4 8
```

The final timing and storage requests were r2300, r2304–r2310.

For a larger bounded comparison, the same 8-object × 4-value model has 65,536
states and 524,288 edges. Under the same explicit 256 MiB ix-build lease, exact
mode stopped at 270,368,768 bytes with `IB_RSS_CAP` against the 268,435,456-byte
cap (r2311). Fingerprint64 completed in 167.191575 s at 392.0 states/s and
242,432 KiB peak RSS (r2312). The lease cap is the process bound for this
experiment; it is separate from the 1,024-byte spill threshold above.
