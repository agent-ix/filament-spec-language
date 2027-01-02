# Benchmarking

This guide defines how to run benchmarks and compare a candidate with current
main. Decisions use only measurements collected live for the current A/B run;
no stored measurements or past results are comparison inputs.

## Running the benchmarks

Use Cargo's `benchmark` profile for measurement builds. It inherits the
previous optimization settings without overrides. FSL uses opt-level 3,
16 codegen units and Cargo's default local LTO. Driver and Integration
keep thin LTO and one codegen unit. Benchmark artifacts are in
`target/benchmark` with Cargo's default target directory.

| Axis | Command | Bench file | Input generator |
| --- | --- | --- | --- |
| Parser: nesting depth and volume | `make bench-parser` | `benches/parser.rs` | `src/parse.rs` |
| Checker: call chain and independent functions | `make bench-checker` | `benches/checker.rs` | `src/check.rs` |
| CST identity hashing against source bytes | `make bench-cst` | `benches/cst.rs` | `src/parse.rs` |
| Model layer on an N-type `DomainPackage` built through FR-154 intake | `make bench-model` | `benches/model.rs` | `src/model.rs` |
| Evaluator cost per call frame | `make bench-evaluator` | `benches/evaluator.rs` | `src/check.rs` |
| Evaluator kernels against plain Rust | `make bench-evaluator_kernel` | `benches/evaluator_kernel.rs` | `src/kernel.rs` |
| Checker: Text-reachable recursive cluster | `make bench-text_cluster` | `benches/text_cluster.rs` | `src/text_cluster.rs` |
| Model check: `mc/state_graph` (plain and symmetric), `mc/safety` (invariant and deadlock), `mc/liveness`, `mc/frame_candidates`, `mc/observation` | `make bench-mc` | `benches/mc.rs` | `src/mc.rs`, `src/world.rs` |
| Direct assignments: `mc/frame_candidates/assignments` (swap and step, solved and enumerated) | `make bench-frame_candidates` | `benches/frame_candidates.rs` | `src/mc/frame_candidates.rs` |
| Protocol reach `reach/workers` at 1, 2, 4 and all workers | `make bench-reach` | `benches/reach.rs` | `src/mc.rs`, `src/world.rs` |
| Canonical state-key encoding `key/encode` | `make bench-key` | `benches/key.rs` | `src/mc.rs`, `src/world.rs` |
| EN-4 Okamoto sampling `en4/sample` at 1, 2, 4 and all available workers | `make bench-en4` | `benches/en4.rs` | `src/mc.rs`, `src/world.rs` |
| Package emit/read and end-to-end replay request | `make bench-package` | `benches/package.rs` | `src/package.rs`, `src/world.rs` |
| Counts, refusal boundaries, one-shot large inputs and peak RSS | `make bench-probe` | `src/bin/fsl-bench-probe.rs` | all of the above |

`make bench` runs all Criterion suites. Each target runs
`cargo bench --locked --profile benchmark -j 4 -p fsl-bench --bench <axis>`, and criterion options go
through `BENCH_ARGS`. Select `-p fsl-bench` to keep the feature set stable.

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

### Package emit and read (NFR-141)

`make bench-package` runs the separately selectable `package/emit`,
`package/read` and `replay/request` groups at 1, 10, 100, 250, 500 and 1,000 timed models.
The reporter retains the three original comparison points and includes the
separate TC-3321 overlap matrix described below. The fixture’s source-token and source-node ceilings scale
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

The timed replay selects its own pre-snapshot and carries both linked documents
through the isolated worker. The missing-observation request remains a refusal
control. Read and replay allow 128 MiB of package input, 1 GiB of strict read
storage, 2^30 native join units, 2^20 nodes and 2^22 edges and
occurrences. Replay allows 2^20 source nodes and tokens and 128 MiB emission.
These are fixture limits. Record refusals under product defaults separately.

### Artifact-owner overlap (TC-3321)

`make bench-package` also exposes `package/overlap/emit`,
`package/overlap/read` and `package/overlap/replay`. Their matched
timed-package inputs use the TC-3321 endpoints: 10 models with 2,500 deep-sum
additions and 2,500 nested-let bindings, and 500 models with 10,000 additions
and 5,000 bindings. The sum and let chains are part of each selected source
unit. The observed replay control reconstructs that source and evaluates its
selected temporal clause. The checked-source token and node allowances are
each `max(default, source bytes + 1)`. Fixture-local source-use work and
storage are each
`max(default, models × 100,000 + source bytes + models + 256 + 1)`.
The 100,000 per-model work ceiling is the already qualified 50M fixture-local
cap at the 500-model endpoint; checked-source bytes, one byte per model and
256 bytes of owner bookkeeping are the fixture-local margin.
Each selected row builds and validates the same input before its timed samples.
The filter labels are `package/overlap/<phase>/<models>-sum<additions>-let<bindings>`,
where phase is `emit`, `read` or `replay`, for example:

```sh
make bench-package BENCH_ARGS='package/overlap/read/500-sum10000-let5000'
make bench-package BENCH_ARGS='package/overlap/replay/500-sum10000-let5000'
make bench-package BENCH_ARGS='package/overlap/emit/500-sum10000-let5000'
```

Run the candidate revision three times at each endpoint. Record host load and
wall time each round. Record live-owner bytes, peak bytes and process RSS once
per phase and endpoint. Preserve
the owner-lifetime, refusal and replay-parity controls at both endpoints.

Build the candidate bench and owner probe, start one result session, then run
the complete endpoint matrix:

```sh
ix-build run --ticket QSL-5081 --class block -- \
  cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-package-report -- \
  build-bench target/package-candidate-bench
ix-build run --ticket QSL-5081 --class block -- \
  cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-package-report -- \
  build-owner-probe target/package-candidate-probe
ix-build run --ticket QSL-5081 --class block -- \
  cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-package-report -- start
ix-build run --ticket QSL-5081 --class block -- \
  cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-package-report -- \
  run-candidate target/package-candidate-bench target/package-candidate-probe \
  target/package-candidate-results.json
```

The candidate runner uses Criterion quick mode for each independent timing
round. A long cell may execute only once within a round. Use the median across
rounds for the wall-time observation.
The candidate owner probe reports total live tracked bytes and the live bytes
at the co-resident peak in allocation-owner order. Process RSS also includes
untracked memory. Separate stage samples report evaluation-view construction,
request decoding, replay execution and worker envelope construction and
reconstruction. The worker envelope uses the timed function fixture, while
the observed-temporal request supplies the replay stages.

The candidate report requires three wall-time observations and one memory
observation for each of the six cells in one live session. It prints each Criterion estimate,
median and owner probe output, including positional observed-replay metrics
and the timestamped ClauseRun phase separately. Keep the raw result file and
record the exact candidate revision used to build both executables.

For a fresh-process read wall/RSS and allocator profile on a matched package,
enable `heap-probe` and pass the count plus its sum and let controls:

```sh
ix-build run --ticket QSL-5082 --class block -- \
  cargo run --profile benchmark --locked -j 4 -p fsl-bench --features heap-probe \
  --bin fsl-bench-probe -- package overlap read 500 10000 5000
```

This probe prepares the same checked fixture before timing the read operation.
It reports process peak RSS, elapsed wall time, and allocator live and peak
bytes for that operation. The production `CallerKey` vector profile separately
reports reserved bytes for each live projection vector, storage-owner live
bytes, process allocation live/peak, and end-to-end `with_rows` wall time.

### CallerKey room-growth comparison (QSL-5082)

The test-only profile compares the former geometric reserve candidate with the
parent per-entry policy for each of the four projection vectors and through
`with_rows`. The production implementation remains the parent policy because
the candidate's peak was higher at every size and its 500-row wall time was
slower. Request 14372 recorded these same-host `with_rows` results:

| Rows | Parent wall (μs) | Parent peak bytes | Geometric wall (μs) | Geometric peak bytes |
| ---: | ---: | ---: | ---: | ---: |
| 500 | 4,142 | 297,458 | 4,253 | 298,942 |
| 1,000 | 12,151 | 594,898 | 7,116 | 597,866 |
| 4,000 | 49,366 | 2,382,538 | 19,740 | 2,394,410 |
| 12,500 | 327,711 | 7,142,054 | 55,486 | 7,411,550 |
| 25,000 | 1,469,959 | 14,295,226 | 181,162 | 14,834,194 |

The geometric candidate saved 5,035, 29,626, 272,225 and 1,288,797 μs at
1,000 through 25,000 rows, but increased peak bytes by 2,968, 11,872, 269,496
and 538,968 respectively. At 500 it was 111 μs slower with 1,484 extra peak
bytes. Because the gate requires no peak increase, the measured speed gain
does not qualify the policy for production.

One admitted 89-node timed package was measured through the real
`WireGraph::try_with_operand_rows` path: 5,307 allocations, 1,891 peak live
allocations, 1,152,285 allocated bytes, 146,872 peak bytes and 5,267 μs wall
time. This is one real-package observation; the larger size sweep above is a
controlled vector profile rather than a real-package family.

### End-to-end performance cases

`make bench-performance_cases` runs named FSL commands from an explicitly
provided, separately checked-out `filament-examples` tree. Pass the checkout as
a Make argument; `cargo bench` builds the FSL libraries with the benchmark profile for
each revision. This campaign excludes the JIT, per the QSL-4864 scope:

```sh
make bench-performance_cases \
  BENCH_EXAMPLES_ROOT=/path/to/filament-examples
```

For a small fresh-process campaign, use a clean, pinned `filament-examples`
checkout available on the build host, and set `EXAMPLES_REVISION` to its full
commit SHA. The JSON report records `metadata.executable_profile` as `benchmark`.

```sh
ix-build run --require-central -- cargo run --locked --profile benchmark -j 4 \
  -p fsl-bench --bin fsl-bench-probe -- example-campaign /path/to/filament-examples \
  --expected-examples-revision "$EXAMPLES_REVISION" --case lock/analyze-served-weak-each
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
cargo run --profile benchmark --locked -j 4 -p fsl-bench --bin fsl-bench-probe -- \
  peak-rss rover timed-zone-deadline-holds \
  /path/to/filament-examples
cargo run --profile benchmark --locked -j 4 -p fsl-bench --bin fsl-bench-probe -- \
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

For v0.4.0 and later, both revisions already expose the replay counter feature.
Apply the same benchmark changes to both snapshots, including the lockfile.
Build each Criterion binary without counters and each separate counting probe
with `--features counters`. Keep four separate output directories. Record the
revision behind each side before using the reporter.

The A/B Criterion runs do not compile counters; their only difference is
candidate production code, with the identical FSL benchmark harness. The A/B
probe runs compile the identical counter seam and harness on both sides. The
reporter alternates A then B for three rounds and uses 10 Criterion samples per
estimate. `run-ab` collects the endpoint matrix in one invocation. When the
host's measurement limit requires one measurement per command, use the
filter-scoped form below. Each `run-ab-cell` command measures one overlap phase
at M=10 or M=500, or one replay RSS endpoint, with three alternating A/B rounds.
Run `start` once after builds, with the same `CARGO_TARGET_DIR` as every cell
command. Use one results directory per side; each command creates one unique
cell file and refuses to replace an existing file.

```sh
export CARGO_TARGET_DIR=target/package-recorder
locked-build run \
  --class point --owner peter@titan:QSL:codex-lead-1 --ticket QSL-1919 -- \
  timeout 15m env CARGO_TARGET_DIR=target/package-recorder \
  cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-package-report -- start
mkdir -p target/package-a-results target/package-b-results
# Repeat once for each of the six timing axis/M pairs and two RSS endpoints.
locked-build run \
  --class block --owner peter@titan:QSL:codex-lead-1 --ticket QSL-1919 -- \
  timeout 15m env CARGO_TARGET_DIR=target/package-recorder \
  cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-package-report -- \
  run-ab-cell package/emit 1 target/package-a-bench target/package-b-bench \
  target/package-a-probe target/package-b-probe \
  target/package-a-results target/package-b-results
# Each cell is a separate ix-build request. Select an overlap axis at M 10 or
# 500. Use this separate form for each replay RSS endpoint:
locked-build run \
  --class block --owner peter@titan:QSL:codex-lead-1 --ticket QSL-1919 -- \
  timeout 15m env CARGO_TARGET_DIR=target/package-recorder \
  cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-package-report -- \
  run-ab-cell rss 10 target/package-a-bench target/package-b-bench \
  target/package-a-probe target/package-b-probe \
  target/package-a-results target/package-b-results
locked-build run \
  --class point --owner peter@titan:QSL:codex-lead-1 --ticket QSL-1919 -- \
  timeout 15m env CARGO_TARGET_DIR=target/package-recorder \
  cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-package-report -- \
  report-ab-aggregate target/package-a-results target/package-b-results
```

The aggregate requires the exact eight expected files on both sides, each
containing one exact cell and three complete rounds. It rejects missing/failed
rows, duplicate or extra JSON files, missing load records, and files whose
session ids differ from one another or from the active marker. It prints each
cell's load records, per-round measurements,
medians, session noise, parse-call checks, and emit/read scaling exponents.
Keep every raw per-cell file and diagnostic. Do not rerun a failed cell under
new output names or combine files from separate `start` sessions. A cell file
is reserved before its first round and checkpointed after each completed
round. If a measurement fails or the 15-minute timeout interrupts it, that
file remains with an error or fewer than three rounds; the aggregator rejects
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

For overlap package axes, the commands above are the source/build procedure.
The general steps below define the three-round comparison and threshold only.

1. Use the ticket's single worktree. Build A's Criterion binary from
   `origin/main` plus the FSL harness patch, then build A's probe separately
   after applying the replay counter seam. Build B's Criterion and probe from
   the candidate using separate target directories. Retain the exact build
   commands with the evidence; the report does not claim source identity from
   the reporter checkout.
2. In one session, alternate A and B for three rounds each on the same machine;
   record load average before and after every round. For Criterion axes, each
   round runs the named axis at every required size. For isolated probes, each
   round starts a fresh process at every required size.
3. For each benchmark, calculate each side's median of its three point estimates.
4. Calculate the session noise from those six live observations: the largest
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
cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-probe -- mc safety 4 8
cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-probe -- mc safety_fingerprint64 4 8
cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-probe -- mc safety_spill 4 8
cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-probe -- mc safety_fingerprint64_spill 4 8
```

The matching storage commands were:

```sh
cargo run --locked -j 4 -p fsl-bench --features engine-probe --bin fsl-bench-probe -- mc-engine-probe safety 4 8
cargo run --locked -j 4 -p fsl-bench --features engine-probe --bin fsl-bench-probe -- mc-engine-probe safety_fingerprint64 4 8
cargo run --locked -j 4 -p fsl-bench --features engine-probe --bin fsl-bench-probe -- mc-engine-probe safety_spill 4 8
cargo run --locked -j 4 -p fsl-bench --features engine-probe --bin fsl-bench-probe -- mc-engine-probe safety_fingerprint64_spill 4 8
```

The final timing and storage requests were r2300, r2304–r2310.

For a larger bounded comparison, the same 8-object × 4-value model has 65,536
states and 524,288 edges. Under the same explicit 256 MiB ix-build lease, exact
mode stopped at 270,368,768 bytes with `IB_RSS_CAP` against the 268,435,456-byte
cap (r2311). Fingerprint64 completed in 167.191575 s at 392.0 states/s and
242,432 KiB peak RSS (r2312). The lease cap is the process bound for this
experiment; it is separate from the 1,024-byte spill threshold above.

### Prepared execution

Build the benchmark binary `fsl-bench-jit` from this package. Run it with
`chain 100`, `bounded 10`, `mutual 10`, `sum 10`, `compare 10` or `fold 10`. Each invocation prepares
the same selection per backend, times first calls separately, then alternates
51 calls each and reports medians in nanoseconds. Fresh context and supplied
run construction are outside each call. Every answer must agree with the
fixture reference. An unsupported entry or wrong result fails the process.
For a measured positive warm saving S, break-even starts at one call plus
the ceiling of the positive excess JIT preparation and first-call time
divided by S. Report no sustained advantage for a nonpositive S.

Append `limits` to run separate admission probes. Each binary search varies
one preparation ceiling and leaves the other at its default. Report the
minimum passing limit only for supported entries.

The lock case `analyze-served-weak-each` runs under current analyze defaults.
Its exact historical manifest includes `--limit i2.work_units=50000000`, a
removed command counter (see fsl-command/src/command/limits.rs). The harness
recognizes only that fixture and still checks its expected exit code. Other
unsupported options fail resolution.
The sampling probe accepts `mc sample <epsilon> [workers]` with one worker by
default. Each worker count uses the same seed.

### QSL-5084 bounded Possible and proof rechecks

The field comparison has three benchmark arms. Record each arm's original
outcome, evidence scope, proof strength, and any stop with its category,
setting, and observed amount.

* **Explicit Possible.** Use the split-action two-phase commit model with
  3, 5, and 7 participants. Reachability starts with the coordinator and all
  participants in their initial phases. The target is a committed coordinator.
  Hold the authored transition relation and initial population constant between
  QSL and Apalache. Run each size at horizons `n+1` and `n+2`, counting
  transitions from depth zero. QSL must preserve each initial state's evidence.
  At `n+1` expect completed `NoDecision` with an open horizon, paired with
  Apalache's completed check of `NoCommit` up to that horizon. At `n+2` expect
  the first hit and a finite path for each initial state. Replay the selected
  QSL witnesses and the Apalache counterexample against the initial state,
  legal transitions, and the first target position. Permit distinct valid
  orderings of independent participant-ready transitions. An open-bound
  witness retains its unchecked result and provides no closure or unbounded
  safety evidence.
  The `matrix` command grants first-hit and timing credit at `n+2` only when
  all five pairs at the same size matched at `n+1` in that run. Use
  `case 3 5` as a replay-only control. Successful replay of both longer paths
  leaves `first_hit_depth`, the ratio, and the performance disposition empty
  because the standalone case has no shorter measurement.
* **Linked SMT.** Submit the same bounded Possible requests to the existing
  application-linked SMT provider through its registered interface. Preserve the
  typed unsupported result for direct Possible. Submit the bounded temporal
  dual of `NoCommit` through the actual SMT route as a separately identified
  request on the same transition system, initial state, and horizons. Preserve
  actual backend identity, stops, proof strength, and evidence. Credit the dual
  only when its returned evidence supports and replays its result. Disable
  fallback. Publish the rows before drawing any solver conclusion. Keep solver
  and explicit-search clocks separate.
* **Finite mutex rechecks.** Check the finite ownership certificate through
  the existing proof interface at 3, 5, and 7 participants. Require agreement
  on every checked finite ownership instance and reject each invalid control.
  Compare with the corresponding ownership theorem checked by clean TLAPS
  runs. Record incomplete checks or refusals and the control they affected.
  The finite QSL certificate covers the admitted size and its represented state
  domain. The TLAPS theorem covers generic finite populations with no bound on
  population size or execution length. State both scopes when comparing costs.

Build benchmark binaries separately before measurement. Prepare each specimen and
configuration before starting its parent process clock. For each
explicit–Apalache or finite–TLAPS row, measure five fresh-process pairs,
alternating tool order between pairs on the same host with one visible worker.
Record one fresh linked SMT observation per size, horizon, and query
(direct Possible or the temporal dual), with its own process and solver clocks.
Linked observations carry no paired speed claim. Begin the process clock
immediately before launch and end it after process exit and receipt of raw
output. Record available phase clocks and conduct independent replay after the
process interval. Publish raw ordered observations and medians for paired
rows, with source and artifact revisions, actual tool/runtime versions and
options, worker count, peak RSS where available, and caps. Keep artifact
receipt and phase boundaries visible. Bound each comparison process to 600 s
with a five-second kill grace. Report capped arms without inferring an outcome.

Pin [Apalache 0.63.0][qsl5084-apalache] using its versioned Linux-compatible
distribution archive and the [incremental checker options][qsl5084-checker].
The archive SHA-256 is
`a756e96af249bf33cd7629667a49472cb26ac8227c48583da139b414834d59df`.
Run the bundled JVM application and Z3 with incremental checking, the
`NoCommit` invariant, and an explicit transition horizon. Use the pinned
Java runtime documented for QSL-1907. Each process uses the fresh run
directory as both its environment home and JVM `user.home`, so application
configuration discovery cannot read the host's home configuration. Validate
the machine-readable counterexample before crediting a reachability result.

Pin [cvc5 1.4.2][qsl5084-cvc5] for the linked arm using the official
`cvc5-Linux-x86_64-static.zip` archive, SHA-256
`7eb18f8c814c36a46c5a7d003983e9cfbc4b0a9828d6dd596239291bd4cc61d8`.
The linked runner checks the extracted executable's digest before admission.

Pin [TLAPS 1.5.0][qsl5084-tlaps] with the official x86-64 Linux installer
`tlaps-1.5.0-x86_64-linux-gnu-inst.bin`, SHA-256
`ebb7a3f271bdb564f74cb0a2767ef7b9ff7045621a9be7c50d363a03c2e6f08a`.
Install to a writable user directory with `-d`. Run
`fsl-bench-mutex-recheck <installation>/bin/tlapm` on the same host as the
bounded comparisons. The runner checks the installed proof manager, TLAPS
module, Z3, and temporal backend binaries against the pinned distribution.
It runs `tlapm --threads 1 --nofp --cleanfp MutexOwnership.tla` from a fresh
directory per repetition. Acceptance requires the receipt for all 25
obligations in `MutexOwnership`, together with process success. The reference
negative leaves the Enter action's owner at zero while assigning the critical
phase, and must fail the corresponding inductive preservation obligation.
Finite invalid controls remove a carried closure state and remove the entire
closure. Reuse the existing ring-state, zone-bound, and probability-target
certificate mutations as separate controls.

The historical explicit target is median QSL process wall at most 1.5 times
median Apalache process wall for each completed matched row. The new ordinary
Possible route has a separate target of median Driver process wall at most
median Apalache process wall (ratio `<= 1.0`) for each of its six matched
rows. Its QSL process is the linked `fsl analyze` command reading an ordinary
`native-analyze/1` request and writing the production result document. It uses
the same `CommitPossible` fixture and existing EN-1 selection; the request
sets `temporal.max_depth` and `witness_samples: 0`, and omits a named backend.
The process interval includes Driver startup, request intake, route selection,
search, required product replay, and the production result writer. It has a
600-second wall limit, five-second kill grace, and an enforced address-space
limit. The comparator applies the supplied address-space cap to both the
linked Driver and Apalache JVM processes. The primary cvc5 process also has
the product's 512 MiB address-space cap and ten-second deadline. Apalache
retains its 4 GiB JVM heap cap. Independent checking and evidence export remain unselected. The
benchmark accepts only the completed bounded-open result at `n+1` and the
replayed per-initial witness with a bounded `well-definedness-unchecked`
verdict at first-hit depth `n+2`.
It records the route method so the 7-participant rows show `symbolic-possible`
in `accounting.tool.options.method` and the smaller rows show `exploration`
in `accounting.method`. The paired matrix is exactly
`(3,4)`, `(3,5)`, `(5,6)`, `(5,7)`, `(7,8)`, `(7,9)`; do not rerun inherited
QSL-5084 baselines by themselves.

Build benchmark binaries before timing. Supply the linked Driver executable,
the absolute pinned cvc5 executable, and an address-space cap in bytes to the
comparator. It verifies and records the cvc5 1.4.2 binary digest and version
and passes the verified path through `FSL_CVC5`.

```text
fsl-bench-possible-compare matrix <Driver-fsl> <cvc5> <address-space-bytes>
```

Use `case <size> <horizon>` with the same three trailing arguments for a
single diagnostic row. A standalone longer row validates the first-hit
receipt but has no timing disposition without its shorter matched row. The
automatic matrix omits both `options.method` and `backend`. Run the
required-route positive control separately:

```text
fsl-bench-possible-compare required-symbolic-control <Driver-fsl> <cvc5> <address-space-bytes>
```

That control uses the same 7-participant, depth-9 first-hit input with
`options.method: symbolic-possible` and `backend: en-1`. It has no timing
credit. The longer automatic rows retain an inconclusive
`well-definedness-unchecked` bounded verdict and the per-initial concrete
witness paths after product replay; a `proved` result is not required. The
largest finite mutex target remains median checker-only time at most median
clean TLAPS process wall; label those intervals and publish finite recheck
process wall separately.
Publish the target disposition separately from correctness. A refusal,
timeout, fallback, replay failure, or weaker answer cannot earn a speed win.

Run the additional bounded Possible counterparts through the same pinned
tools and paired process limits:

```text
fsl-bench-possible-compare counterparts <Driver-fsl> <cvc5> <address-space-bytes>
```

| Model | Initial state | Goal | Pre-hit and first-hit horizons |
| --- | --- | --- | --- |
| Die Hard | Both 3- and 5-unit jugs empty | 4 units in the larger jug | 5, 6 |
| Die Hard with larger jugs | Both 7- and 11-unit jugs empty | 6 units in the larger jug | 11, 12 |
| Dining Philosophers | Nine thinking philosophers, all forks free | All nine holding their left forks in circular wait | 8, 9 |

Jug operations fill, empty, or transfer until the source empties or the
destination fills. A dining step takes the left fork, takes the right fork
while holding the left, or releases both after eating. Each updates all
affected fields atomically. The models contain only these actions. An
independent finite Rust relation computes each first-hit bound, confirms a
live frontier at both horizons, and checks the Apalache trace edge by edge.
The Driver result must report the completed bound or retain the shortest
production-replayed witness in canonical operation order, as appropriate.

The JSON lines retain the inputs, tool identity, raw process outputs, actual
Driver route, and per-process wall time and peak RSS in KiB. The model and
snapshot texts use the relative file names from the retained native request.
Automatic exploration below the depth-8 symbolic cutoff is expected. An
exploration result at depth 8 or above records `symbolic_fallback: true`,
keeps its correctness and resource observations, and receives neither
symbolic qualification nor timing credit. Oracle and receipt checks run
outside the process intervals.

[qsl5084-apalache]: https://github.com/apalache-mc/apalache/releases/tag/v0.63.0
[qsl5084-checker]: https://apalache-mc.org/docs/apalache/running.html
[qsl5084-cvc5]: https://github.com/cvc5/cvc5/releases/tag/cvc5-1.4.2
[qsl5084-tlaps]: https://github.com/tlaplus/tlapm/releases/tag/202210041448

## Complete product request rows

### Early public requests

Run `fsl-bench-product-runner early <request-manifest.json>` with benchmark
Driver builds. An early manifest names `row_id`, `command`,
`dependencies`, `expected_exit`, `verdicts`, `completed_work`,
`first_witness`, `method`, `storage`, `candidate`, `baseline` and
`timeout_ms`. The command has `operation` (`analyze`, `run` or
`monitor`) and a frozen `request`. Monitor also has a frozen stream
`input`. Run accepts a guided model-test result or a completed batch
Monitor result. Every frozen file specifies `path` and `sha256`.
Each build specifies its frozen
`executable` and `lockfile` and its full `driver_revision`.

Use JSON Pointer and an expected JSON value for each entry in
`verdicts` and `completed_work` and for `first_witness`, `method`
and `storage`. Verdicts cover every terminal item or clause. Work and first
witness refer to the terminal result for Run and Monitor. The exact Analyze
product reports its state and transition counts in the diagnostic receipt at
`/work/states` and `/work/transitions`. The runner requires that this invocation
reproduce the plain output byte for byte and return the same exit status.
The route receipt also supplies `/method` and `/storage`. Driver reports
the guided suite and the ordinary Monitor session when their result producers
confirm execution. Analyze reports the exact probability product when its
construction was observed for the sole completed native item. A
`violation` row requires `first_witness`. A `success` row can set it
to null. A null baseline measures one candidate process. A baseline
runs three counterbalanced pairs. Missing route evidence or incomplete
plain output leaves the row unqualified and keeps the process evidence.

`fsl-bench-product-runner early-fixtures <new-directory>` writes the
sparse-chain Analyze, full guided mutex Run and cold-chain Monitor
controls at two sizes, with a planted fault at each size. The Monitor
variants include a separate stride-128 progress control. Include the files
referenced by the request in `dependencies`, with the separately listed
Monitor stream counted only once.

### Product scorecard

Use `fsl-bench-product-runner` for a cold request through two public Driver
executables. Build each Driver revision from its own workspace with
`cargo build --locked --profile benchmark -j 4 -p fsl-cli --bin fsl` and
pass its `target/benchmark/fsl` executable to the runner. Each arm starts a
new process, invokes `analyze <request>
--format json --observe-routes`, captures the complete process output and exit, and samples the
product process RSS while it runs. It reports the sampled maximum `VmRSS` as a
lower bound and Linux's OS-reported child `VmHWM` separately. The request is copied beside its source and
hashed once so every arm consumes the same bytes while retaining relative
input references. The runner records product-reported versions, executable
paths, executable SHA-256, host OS/CPU and load before and after every observation.
For each item it binds the actual class from the terminal
`fsl-analyze-route-observation/1` record on stderr to the request index and
backend in the FR-621 result on stdout. It also retains any exploration method,
discovered state and transition counts, and typed route decline that the
product publishes. A missing executed class is recorded as `route_not_exposed`.

Run at least five counterbalanced pairs for one declared scorecard row:

```sh
cargo run --locked --profile benchmark -j 4 -p fsl-bench --bin fsl-bench-product-runner -- \
  commit-12-safety /path/to/baseline/fsl en-1 \
  /path/to/candidate/fsl packed-native \
  /path/to/commit-12.native-analyze.json 5 900000 0 \
  > target/commit-12-safety-scorecard.json
```

For early route discovery, take one fresh observation without comparing two
arms:

```sh
fsl-bench-product-runner observe Hanoi-3 /path/to/fsl en-1 \
  fsl-bench/models/qsl-5114/requests/hanoi/analyze.json 900000 0 \
  > target/hanoi-3-observation.json
```

This writes the same per-process route and count evidence as a campaign row
but makes no A/B speed claim.

Declare the expected process exit code and both arms' executed backend names
in the frozen scorecard definition. Paired requests must name their items
explicitly so qualification can check every requested result position.
The JSON report retains every raw stdout/stderr pair, outcome, route, exit,
wall and sampled RSS lower bound. A malformed or missing result, aggregate
incomplete result, unsupported item, missing backend receipt, unexpected route, refusal, timeout, unavailable RSS or product
version, semantic difference, fewer than five pairs, or candidate median
above baseline makes the command exit nonzero. Keep failed reports as
qualification evidence; do not retry them under a new row identity.

The TLC reference mode uses the same runner binary, runs one declared TLC
command, and parses generated/distinct counts from its raw output:

```sh
fsl-bench-product-runner tlc <row-id> <executable> <arguments.json> \
  <timeout-ms> <expected-exit-code> > target/<row-id>-tlc.json
```

The arguments file is a JSON array of argument strings. A container wrapper may
append `container_memory_peak_bytes=<n>` to stdout after TLC exits so the report
can retain the container cgroup peak. TLC and product rows remain separate
observations; a TLC violation is an expected counterexample when its expected
exit code is declared.

Supply the complete analyze request and its referenced inputs from the
fixture for each row. Keep the matching TLC module and configuration with
the reference command for that row.

For the shared ordinary safety cutover, generate the split Commit 12 and
14 and mutex 7 requests with `fsl-bench-product-runner safety-fixtures
<new-directory>`. Each case supplies the linked public Analyze request,
the original TLC module and its matching configuration, and
`expected.json` with independent graph counts. Mutex selects
`MutualExclusion` in both products. Each FSL request keeps the labeled
no-op, while TLC counts generated states from its initial state and
actual `Next` actions.

Collect three fresh interleaved Driver/TLC pairs per case on one host with
one worker. Use the public `observe` route receipt and run ordinary TLC
with `-workers 1` and the generated configuration. Retain the executable
and request identities, JVM and TLC versions, each wall and peak memory
sample, the exact result and counts, and the executed Driver route.
Compare medians only after all observations complete. Apply the absolute
Commit wall and memory ceilings in `expected.json` alongside the live TLC
comparison.

The semantic comparison preserves result values, errors, verdicts, findings
and ordered items while ignoring route labels and diagnostic-only accounting.
It does not compare another route's charges, dispatch count, poll position or
stop position. A row may be called faster only when the median improvement is
greater than the larger relative MAD measured on the two sides in that same
session. This tool measures fresh-process cold requests; preparation-separated
warm measurements are labeled independently and cannot replace complete
product rows.

### Release scorecard gate

Run fresh complete-request campaigns on the matched benchmark host when the
product, dependencies, compiler or configuration changes, and in scheduled
matched-host sessions. Save each campaign's JSON report even when that command
exits unsuccessfully. Evaluate the full required row list in one command:

```sh
fsl-bench-product-runner gate release-scorecard.json > release-decision.json
```

The release declaration has format `product-release-scorecard/1` and a nonempty
`rows` array. Each row declares:

| Field | Meaning |
| --- | --- |
| `row_id` | Unique row ID expected in the captured campaign |
| `campaign` | JSON report path relative to the declaration |
| `request` | Frozen request path relative to the declaration |
| `request_sha256` | Digest of the frozen public request |
| `baseline`, `candidate` | Each arm declares `executable_sha256`, `backend` and `execution_class` (`general`, `compiled` or `mixed`) |
| `expected_exit_code` | Required exit code for every product process |
| `minimum_pairs` | Number of matched pairs the row needs, at least five |
| `maximum_noise_ppm` | Ceiling for the larger of the two relative median absolute deviations. Set it before the campaign using paired unchanged controls |
| `maximum_candidate_to_baseline_ppm` | Optional hard ratio limit. For example, `1000000` requires a candidate median no greater than the baseline median |

The gate verifies the frozen request's digest and requires both arms to return
every explicitly requested item. It checks the captured stderr receipt against
the corresponding stdout result and recalculates the timing summary from the
retained observations. A regression greater than both 5% and measured session noise
fails qualification. A declared ratio limit applies even if the comparison
falls within the noise, and excessive noise fails the row.

Exit `0` means every required row passed, `1` means one or more required rows
failed, and `2` means the declaration or report output could not be processed.
Save the gate decision alongside the declaration, requests and referenced
inputs, and raw campaign reports in the run's immutable artifact store. The
decision records the SHA-256 digests of the declaration and each report it
read, including failed rows.

### Field workload inputs

Build `fsl-bench-field-inputs` from this revision and give it a new directory.
It writes the public request packages under that directory, with relative
paths to the authored source and generated documents. These are deterministic
synthetic workloads with the same inputs on every host.

| Row | Public invocation | Expected ordinary result |
| --- | --- | --- |
| Warehouse catalog | `fsl run <dir>/warehouse-catalog/run.json --format json` | The rule holds for `bin-00-000`. Admission validates 4,048 storage bins in 32 uneven aisles, two references per bin, and one dispatch desk. The rule follows the adjacent and backup links. |
| Dispatch frontier | `fsl analyze <dir>/dispatch-frontier/analyze.json --format json` | `RetryOwnsBay` is proved by complete exploration of 433 states and 864 transitions. One parent reserves any of 384 bays. Only four bays can reschedule, each to 12 distinct retry tiers. |
| Cold-chain log | `fsl run <dir>/cold-chain/monitor.json --format json` | Check all 2,016 five-minute readings, report four missing-valuation gaps and first reject `KeepsCool` at position 1,548. `SensorRange` is indeterminate. Exit 10 reports the expected violation. |

The catalog snapshot is 1,456,711 bytes. Its SHA-256 is
`d16e575a749988de55625e40f4f9fceb0c3cf712cb8448299e12ee3569aab71e`.
The byte ceiling is 2 MiB per
observation document. The fixture uses the ordinary object and value bounds.
`warehouse-catalog/analyze.json` also supplies a full-catalog exploration
probe. Report its disposition separately from the snapshot admission row.

The monitor log uses tenths of a degree Celsius and marks valuations missing
at positions 383, 384, 981 and 1,620. A 20-minute temperature excursion starts
at position 1,548. The log terminates after a closed watermark at 604,500,000
ms. Run and Monitor output keep these results separate from Analyze route
receipts. For an Analyze scorecard row, retain the executed route sidecar
when the Driver provides it.
