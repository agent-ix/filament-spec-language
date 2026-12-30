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
The reporter retains its three original comparison points. The fixture’s source-token and source-node ceilings scale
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
cargo run --release --locked -j 4 -p fsl-bench --bin fsl-bench-probe -- \
  peak-rss rover timed-zone-deadline-holds \
  /path/to/filament-examples
cargo run --release --locked -j 4 -p fsl-bench --bin fsl-bench-probe -- \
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
  cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-package-report -- start
mkdir -p target/package-a-results target/package-b-results
# Repeat once for each of the nine axis/M pairs and three RSS sizes.
locked-build run \
  --class block --owner peter@titan:QSL:codex-lead-1 --ticket QSL-1919 -- \
  timeout 15m env CARGO_TARGET_DIR=target/package-recorder \
  cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-package-report -- \
  run-ab-cell package/emit 1 target/package-a-bench target/package-b-bench \
  target/package-a-probe target/package-b-probe \
  target/package-a-results target/package-b-results
# Each cell is a separate locked-build request. Select axis package/emit,
# package/read or replay/request and M 1, 10 or 100. Use this separate form
# for each RSS size:
locked-build run \
  --class block --owner peter@titan:QSL:codex-lead-1 --ticket QSL-1919 -- \
  timeout 15m env CARGO_TARGET_DIR=target/package-recorder \
  cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-package-report -- \
  run-ab-cell rss 1 target/package-a-bench target/package-b-bench \
  target/package-a-probe target/package-b-probe \
  target/package-a-results target/package-b-results
locked-build run \
  --class point --owner peter@titan:QSL:codex-lead-1 --ticket QSL-1919 -- \
  timeout 15m env CARGO_TARGET_DIR=target/package-recorder \
  cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-package-report -- \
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

### QSL-1907: two-phase commit and mutex comparison

`fsl-bench-tlc-compare matrix` runs the two-phase commit, mutex, Hanoi and
mod-four ring fixtures at `n = 3, 5, 7`. The Rust harness checks the QSL
graph, byte-vector breadth-first oracle, Stateright and the equivalent TLA+
model with ordinary and C1 TLC. Each tool uses one worker. QSL, the byte
oracle and Stateright run in separate child processes to isolate peak RSS.
The CSV records distinct states, labeled edge counts, wall times, rates,
RSS in KiB, worker count, tool versions, options and parity. The byte oracle
and QSL also compare breadth-first levels and projected labeled edge
multiplicities. QSL reports explicit no-op edges separately. TLC's generated
count includes the initial state, which the harness subtracts for successor
counts.

For an owner-capacity sample, build this binary with the `capacity-measure`
feature and run `safety-qsl`. Its JSON includes `frontier_capacity_bytes` and
`seen_set_capacity_bytes`, the actual backing capacities of the Frontier and
SeenSet Vec owners at the end of the check, alongside process peak RSS. These
These are independent measurements taken at different points. The capacity
figures do not partition peak RSS.

Build the release binary in a separate admitted job before running any case.
The matrix records parent-wall columns for QSL, the byte-vector oracle,
Stateright, ordinary TLC and C1 TLC. The large graph output also reports
parent wall for each engine. These measurements use the same Rust monotonic
clock from before each arm's child or input preparation through receipt of
its parsed result. Shared jar acquisition and JVM validation happen before
timing. The QSL child wall includes fixture generation, world setup and
checking. GNU `time` reports the TLC Java process wall, including JVM startup
and TLC model loading. Compare the parent-wall measurements only after
semantic parity, and keep the narrower child rates labelled with their own
boundaries.

The models use these reachable-state counts as a cross-check: two-phase commit
has `1 + 2 * 2^n + 3^n` states; the mutex model has `2^n + n * 2^(n-1)` states.
For two-phase commit, the coordinator advances from init to prepare, then either
commits after all participants are ready or aborts; each participant then
finishes the decision. The mutex model has idle, waiting and critical sections,
with one shared owner. The TLA+ model inputs and the safety invariants TLC is
configured to check are in `models/qsl-1907/`.

TLC runs as a local user-space Java process. For the pinned Linux x86-64
setup, extract the [Temurin 21.0.9+10 HotSpot JRE archive][qsl1907-jre] in a
user-owned tools directory after verifying SHA256
`aeab55d064a1a27a3744b0880b9b414077b4ed2b1790817eea3df60aec946431`.
Set `QSL_TLC_JAVA` to its `bin/java`. The harness reports the Java runtime
version during shared tool setup before timing either engine. The version
probe has a 10-second deadline and a two-second kill grace. Without that
variable the harness uses the Java on `PATH`.

Set `QSL_TLC_JAR` to the official [TLA+ Tools v1.8.0 jar][qsl1907-tlc] for
offline runs. Without that variable, the harness downloads the same jar
with curl into a temporary directory. Both paths verify SHA256
`660e7b331afbf57249801377f8352d12d953c838bf94e1dedd6b4c42bc6766c8`.

GNU `time` at `/usr/bin/time` measures TLC's elapsed time and peak RSS.
GNU `timeout` at `/usr/bin/timeout` caps each TLC process at 600 seconds
with a five-second kill grace. Each case runs in a fresh temporary working
directory with a 4 GiB maximum Java heap, one visible processor, and one TLC
worker. Both tiers pin fingerprint index zero and disable TLC deadlock
checking because terminal states are expected. C1 adds
`-XX:TieredStopAtLevel=1`. The runtime removes ambient Java option variables
and records the options used. Graph runs use `INIT Init` and `NEXT Next`.
Safety runs supply their own invariants.

Use `case <family> <3|5|7> [split|full-frame|no-op]` to inspect a single
graph or action shape, `large-commit <11|13>` for the bounded large graph,
and `safety-controls` for the small invariant and counterexample controls.
`safety-qsl two-phase-commit <12|14>` and
`tlc-safety two-phase-commit <12|14>` isolate the two large safety phases.
The QSL safety invocation applies a 600-second evaluator deadline and a
605-second process fallback with a five-second kill grace. Let the evaluator
report its typed stop before the process fallback can intervene. Record each
termination independently and exclude unfinished runs from matched rates.

For the named invariant comparison, use `safety-qsl two-phase-commit 3`
or `safety-qsl mutex 3` as a small control. Both families also accept 5 and 7.
Use the same release executable for each arm. The default arm supplies the
linked native compiler. Set `QSL_SAFETY_ROUTE=reference` for the interpreter
control. A completed native run requires successful preparation and measured
work from the selected provider. The compiler is prepared within the request.
`check_excluding_prepare_s` subtracts the measured compiler preparation time
from that same run. Compare `parent_arm_wall_s` for the full invocation through
receipt of the child output, including startup, intake and preparation.

For packed invariant comparisons, build the release binary with
`--features heap-probe` and set `QSL_SAFETY_REQUIRE_PACKED=1`. Run
`safety-controls` before the paired `safety two-phase-commit 12` and
`safety two-phase-commit 14` cases. The gate rejects a generic expansion,
any transition serialization after preparation and any successor unpack
on a completed graph. It checks attempted operations against the prepared
actions times expanded parents, membership probes against all edges plus
the single initial row, and invariant evaluations against distinct states.
The preparation counts include fixed action labels and a worst-case state
identity check. A violation can decode its selected witness. The heap
counter covers the calling thread during `check_model`, including preparation
and result construction. Use process peak RSS for the whole child.

Use `QSL_SAFETY_ENCODING=full-frame` on a baseline item to measure the
single disjunctive operation separately from the default split actions.
Keep their label multiplicities separate. `QSL_SAFETY_WORKERS` varies the
requested native worker count for parity. The current native FIFO expands
one parent at a time. The paired timing control uses one worker.

Set `QSL_SAFETY_CHECK_CLOSURE=1` to include the independent closure checker.
Compare `through_evidence_s` and `through_evidence_peak_rss_kib` on that arm.
By default the harness skips independent checking and evidence writing.
Candidate counts describe physical work on the selected route.
The producer's `wall_s` and `peak_rss_kib` always end before independent
checking or counterexample replay. Keep the same 600-second deadline.

[qsl1907-jre]: https://github.com/adoptium/temurin21-binaries/releases/download/jdk-21.0.9%2B10/OpenJDK21U-jre_x64_linux_hotspot_21.0.9_10.tar.gz
[qsl1907-tlc]: https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar

The TLA+ files are the requested model inputs. All harness and measurement
logic remains Rust. The field-kit paired CSVs are unavailable in this
repository and in the QSL-1907 ticket artifacts. The current observations
come from fresh live runs. CSV reproduction remains unavailable. Use the
stored state-count formulas only for consistency checks.

The historical Docker-based paired matrix was measured on titan at branch
head `4c2d470b91` on 2026-12-28. Every tool used one worker. TLC reported `TLC2 Version
2026.12.27.014309 (rev: 52a6ba2)` in every row. QSL's action-edge count removes
one explicit no-op self-edge per reachable state. TLC's successor count is its
generated-state count minus the initial state; its stuttering closure is not
enumerated as edges. The action-edge counts match, including multiplicity, for
these fixtures.

| Model | n | QSL states | QSL action edges | QSL no-op edges | QSL wall s | QSL states/s | QSL peak RSS KiB | TLC states | TLC successors | TLC wall s | TLC states/s | TLC peak RSS KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Two-phase commit | 3 | 44 | 88 | 44 | 0.077 | 569.546 | 34,436 | 44 | 88 | 0.460 | 95.652 | 171,172 |
| Two-phase commit | 5 | 308 | 1,004 | 308 | 0.882 | 349.176 | 36,452 | 308 | 1,004 | 0.290 | 1,062.069 | 180,764 |
| Two-phase commit | 7 | 2,444 | 11,232 | 2,444 | 11.157 | 219.062 | 45,308 | 2,444 | 11,232 | 0.380 | 6,431.579 | 204,988 |
| Mutex | 3 | 20 | 48 | 20 | 0.054 | 370.632 | 34,204 | 20 | 48 | 0.310 | 64.516 | 173,048 |
| Mutex | 5 | 112 | 400 | 112 | 0.623 | 179.876 | 35,168 | 112 | 400 | 0.300 | 373.333 | 174,744 |
| Mutex | 7 | 576 | 2,688 | 576 | 6.247 | 92.198 | 37,948 | 576 | 2,688 | 0.300 | 1,920.000 | 178,872 |
| Hanoi | 3 | 27 | 78 | 27 | 0.060 | 450.230 | 36,108 | 27 | 78 | 0.270 | 100.000 | 176,008 |
| Hanoi | 5 | 243 | 726 | 243 | 0.887 | 273.994 | 39,584 | 243 | 726 | 0.320 | 759.375 | 175,552 |
| Hanoi | 7 | 2,187 | 6,558 | 2,187 | 14.076 | 155.373 | 50,324 | 2,187 | 6,558 | 0.480 | 4,556.250 | 203,716 |
| Mod-four ring | 3 | 64 | 192 | 64 | 0.097 | 658.436 | 33,756 | 64 | 192 | 0.300 | 213.333 | 166,744 |
| Mod-four ring | 5 | 1,024 | 5,120 | 1,024 | 2.798 | 366.026 | 38,660 | 1,024 | 5,120 | 0.310 | 3,303.226 | 173,616 |
| Mod-four ring | 7 | 16,384 | 114,688 | 16,384 | 84.720 | 193.391 | 92,872 | 16,384 | 114,688 | 0.570 | 28,743.860 | 215,072 |

The full-frame and no-op controls use the same one-worker setup. On TPC n=3,
full-frame produced 44 states, 88 action edges and 44 no-op edges in 1.121 s
(39.257 states/s, 34,740 KiB); split mode produced the same graph in 0.077 s
in the matrix above. Full-frame n=5 produced 308 states, 1,004 action edges
and 308 no-op edges in 211.070 s (1.459 states/s, 33,252 KiB). The no-op-only
n=3 control produced one state, zero action edges and one no-op edge in 0.064 s
(15.519 states/s, 28,380 KiB). Full-frame n=7 was not run.

The TPC safety route uses `check_model` with a checked invariant and disables
witness samples. The initial n=12 paired attempt reached the 600 s command cap
before emitting a QSL or TLC result row, without identifying which phase
consumed the cap; that first attempt did not include n=14. Later isolated QSL
safety runs at n=12 and n=14 each reached the 600 s cap, while independent
TLC-only runs completed at both sizes. Those large rows are not matched
comparisons; their measurements are recorded on QSL-1907.

The historical graph rows do not cover planted-false safety controls. The
user-space harness records those controls separately, and its graph rows do
not claim fingerprint-based equivalence.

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

Build the release binary `fsl-bench-jit` from this package. Run it with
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

Build release binaries separately before measurement. Prepare each specimen and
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

Build release binaries before timing. Supply the linked Driver executable,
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

[qsl5084-apalache]: https://github.com/apalache-mc/apalache/releases/tag/v0.63.0
[qsl5084-checker]: https://apalache-mc.org/docs/apalache/running.html
[qsl5084-cvc5]: https://github.com/cvc5/cvc5/releases/tag/cvc5-1.4.2
[qsl5084-tlaps]: https://github.com/tlaplus/tlapm/releases/tag/202210041448

## Complete product request rows

Use `fsl-bench-product-runner` for a cold request through two public Driver
executables. Each arm starts a new process, invokes `analyze <request>
--format json`, captures the complete process output and exit, and samples the
product process high-water RSS. The request is copied beside its source and
hashed once so every arm consumes the same bytes while retaining relative
input references. The runner records product-reported versions, executable
paths, executable SHA-256, host OS/CPU and load before and after every observation.

Run at least five counterbalanced pairs for one declared scorecard row:

```sh
cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-product-runner -- \
  commit-12-safety /path/to/baseline/fsl en-1 \
  /path/to/candidate/fsl packed-native \
  /path/to/commit-12.native-analyze.json 5 900000 0 \
  > target/commit-12-safety-scorecard.json
```

The final argument is the expected process exit code. The row's request and
expected executed backend names must come from its frozen scorecard definition.
The JSON report retains every raw stdout/stderr pair, outcome, route, exit,
wall and RSS observation. A malformed or missing result, missing backend
receipt, unexpected route, refusal, timeout, unavailable RSS or product
version, semantic difference, fewer than five pairs, or candidate median
above baseline makes the command exit nonzero. Keep failed reports as
qualification evidence; do not retry them under a new row identity.

The semantic comparison preserves result values, errors, verdicts, findings
and ordered items while ignoring route labels and diagnostic-only accounting.
It does not compare another route's charges, dispatch count, poll position or
stop position. A row may be called faster only when the median improvement is
greater than the larger relative MAD measured on the two sides in that same
session. This tool measures fresh-process cold requests; preparation-separated
warm measurements are labeled independently and cannot replace complete
product rows.
