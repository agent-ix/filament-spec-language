---
id: MP-013
title: Record exact paired workload and route measurements
type: MeasurementPlan
status: active
owner: peter
metric: fsl.bench.run_record
definition_version: fsl.bench.run_record-v3
stage: baseline
ground_truth_kind: mechanical
objective:
  direction: lower
subject_identity:
  name: FSL run-record observations with an initial isolated prepared-probe inventory
  version: fsl-bench run-record/v3
statistical_design:
  population: >-
    The initial prepared-probe slice has exactly seven deterministic synthetic
    rows named in this plan and emitted by fsl-bench-probe census
    initial-prepared-probe. This denominator is not the complete request,
    Wayne-family, customer-shaped, conformance, or long-running corpus. Those
    populations require separate census rows before any coverage percentage.
  sampling: >-
    Retain every individual observation. Separate counter-free wall runs,
    allocation profiles, route probes, and engine probes. Record selected and
    actually executed backends separately. Preserve refused, unsupported,
    incomplete, timed-out, and failed rows as censored or negative evidence.
  repetitions: 5
  estimator: median
  error_model: >-
    Host load, competing clients, cache state, process setup, and within-run
    sampling noise. Phase timers may overlap and never add to critical-path
    wall unless their intervals are known to be disjoint.
  uncertainty: >-
    Publish each raw paired observation, median, IQR, paired difference,
    session noise, and censored-negative count. Do not compare an earlier
    collection as a threshold.
  decision_rule:
    comparator: lt
    baseline: prior-collection
protected_apparatus:
  - fsl-bench/src/run_record.rs
  - fsl-bench/src/bin/fsl-bench-probe.rs
  - fsl-bench/src/counters.rs
negative_controls:
  - kind: gain-within-noise
    description: >-
      A performance claim uses an interleaved same-host session with five
      current-main and five candidate rounds. A candidate counts as faster only
      when its median beats the current-main median by more than the session
      noise computed from that same session. Earlier collections are not
      thresholds.
  - kind: suppressed-observation
    description: >-
      The passive Analyze selection seam exposes echoed request entries and
      selected providers, but not attempted or admitted counts, execution
      receipts, or fallback receipts. Do not infer those values from selection.
  - kind: stale-evidence
    description: >-
      Keep fresh/reused process and cold/warm request modes distinct. Name the
      host for each collection; do not compare evidence from a different host
      as if it came from the paired session.
  - kind: apparatus-edit
    description: >-
      Changes to the run-record schema, probe generators, or measurement seam
      require a new current-main/candidate comparison for affected workloads.
  - kind: selective-reporting
    description: >-
      Retain every raw observation, including refusals, unsupported and
      incomplete results, timeouts, failed rows, and unavailable metrics. Do
      not omit rows or zero-fill missing measurements.
relationships:
  - target: ix://agent-ix/filament-spec-language/NFR-147
    type: measures
---

# Record exact paired workload and route measurements

## Decision Use

This plan defines an inventory and record format. The inventory alone is not a
performance result, does not claim complete corpus coverage, and does not gate
a release or merge. A performance claim needs the same-session paired
comparison described here and in `fsl-bench/BENCHMARKING.md`.

## Population

The initial population is exactly the seven deterministic prepared probe rows
listed under Coverage census. They cover state graph, exact symmetry-reduced
state graph, safety, weak-fair liveness product, frame candidates, observation,
and one checked-package read. This is not the complete request corpus, a Wayne
family denominator, or the customer-shaped, example, conformance, and
long-running populations. Those need their own stable rows before a coverage
percentage is reported.

For QSL-5070, customer inputs comprise the published `filament-examples`
population and internal FSL workflows. The examples inventory enumerates every
case in the pinned Git tree's system manifests, preserving its command family,
declared exit, and any declared verdict. The inventory marks the configured
campaign cases, and runtime artifacts provide observed outcomes, routes, and
wall time. Report a count against the named source population and a wall share
only against the named measured denominator. A route without runtime evidence
or a comparison with missing archived parity input is a censored negative in
the collection, with its specific reason retained.

The separate source-and-controls inventory has 26 definitions from
`fsl-bench/src/run_record/corpus.rs`, including ten independent graph
families covering 31 catalogue variants, repository-owned controls, benchmark
definitions, checkout-dependent example definitions, two generated replay
controls, and the internal lock edit/debug/replay workflow. The generated
controls cover source/package handling and the exact budget for 100,000 inputs.
The lock workflow retains the source edit, the original replayed
counterexample, and the edited result. The ten draft families at archived revision
`65366fa5fe` carry their exact native/reference parity obligations separately
from current-source graph counts. This inventory records definitions and
obligations; it does not claim draft parity or example execution.

The measured long scope includes the controller-refinement request and a
separate prepared Service sampling probe. Their timings retain the complete
request and prepared boundaries, respectively, and the two observations have
no shared population weight. The generated replay controls stay in the
conformance inventory.

## Collection Procedure

`fsl-bench-probe census initial-prepared-probe` emits the seven-row inventory
without running workloads. For later measurement, use one process per input
and repetition on one host. Alternate current main and candidate for five
rounds per side, record load before and after each round, and retain each raw
observation. Counter-free wall measurements, route and engine counters, and
allocation profiles are separate runs. Keep setup and preparation explicit in
the row scope; complete-request costs include startup, preparation, output,
and independent checking, while an isolated prepared probe reports only its
named run interval. Exact results, counters, refusal points, and evidence are
compared before making a speed claim.

Native invocation collection is opt-in and wraps an already-created
`AnalyzeExecution` with the command API's `execute_observing_native` callback.
The helper snapshots selection before consuming the execution and returns the
original command result unchanged beside the ordered invocation receipts. Each
receipt retains the original request index and backend identity. A callback
means native item work was entered; it does not establish a returned native
result or provider/tool execution. Provider execution, total executed items,
and non-Engine request executions remain unobserved by this callback.
Prebuilt refusal-only closures that never enter native item dispatch emit no
native invocation callback; their absence is not evidence that a provider ran.

The phase-aware command boundary is opt-in through
`with_analyze_execution_observing_phases`. It can measure request intake,
preparation including selection, native-adapter evaluation, and settlement.
The shared Analyze item runner records route attempts, admissions, native
adapter entry, and native adapter return at those boundaries. A native return
includes typed refusal and does not by itself establish a completed verdict.
Request-wide route totals require evidence from specialized and external
routes as well. The model-check settlement probe records independent checking
inside adapter evaluation. Its interval overlaps evaluation. Only measured
disjoint intervals may be summed.

The opt-in `run_observing_phases` entry uses the original Run path. The
snapshot-lasso route records input intake, request preparation, clause
compilation and admission, temporal evaluation, and result settlement. Other
Run variants report only the owner boundaries they reach. `example-phases`
times canonical serialization separately from the admitted command intervals.

The pilot collector `fsl-bench-probe example-observation <system> <case>
<examples-root>` is a one-off command-pipeline observation. Its timer starts at
native request intake and ends after the native canonical outcome is
serialized. It excludes process startup, manifest resolution, report encoding
and output, and post-timer debug metadata. The pilot preserves the original
result or typed refusal bytes, records their byte length, and compares the
result with the pinned example manifest's integer `expect_exit`. These rows
are preliminary command-pipeline observations only. They do not establish
exact parity and are not complete-request observations for schema-v3 paired
summaries or corpus-coverage counts.

The `example-campaign` collector runs same-binary A/A calibration using fresh,
identical subprocesses in alternating order. It verifies the clean examples
revision before collection and again at close. Its wall interval covers parent
spawn through captured output and process exit. A pair contributes statistics
only after both processes return the manifest's expected completed outcome and
their canonical result bytes match. The raw artifact retains refused or
otherwise censored pairs. A/A calibration estimates repeatability. Route
identity, absence of fallback, and baseline/candidate speedup each require
their own evidence. QSL-5070 holds the collected observations and the
denominator for each reported coverage share.

## Interpretation

The decision rule's `prior-collection` means the current-main arm of the same
interleaved session. It is not an earlier stored benchmark result or a fixed
threshold. Phase timers can overlap, so only known disjoint intervals may be
summed. A selected route is not an executed route without a receipt. Exact and
fingerprint identities have different correctness scopes. Counter-free
execution must preserve its semantic order, verdict, first witness, typed
refusal and locus, and evidence bytes. Missing measurements remain explicit
`NotMeasured` values. The explicit engine's stored-state counter can count
bytes before candidate denial and misses retained liveness sites, so it is not
a complete logical-charge or stored-state receipt.

## Record contract

One `fsl-bench/run-record` value at version 3 represents one process observation. It
identifies the corpus row and semantic family, source and harness revisions,
toolchain, host and CPU, worker count, load before and after, competing clients,
seed, selected and executed backend, exact or fingerprint identity mode, and
fresh/reused process plus cold/warm request mode. Missing values include a
reason; they do not default to zero. The passive Analyze snapshot counts
request entries echoed by selection, including pre-negotiation refusals, and
selected providers. It does not expose attempted or admitted counts. Executed
and fallback counts stay explicitly unmeasured until a provider receipt is
exposed after execution.

The required `wall_scope` is `complete_request` or `prepared_probe`.
The existing `request_wall_ns` field records elapsed time within that scope.
Only `complete_request` observations can enter a paired request summary.
Both arms use the same harness revision. Contradictory completed verdicts
for the same workload and seed invalidate the session, including
contradictions between rounds. A round without established exact parity
remains visible but contributes no timing statistics.

The record separates scoped wall time from critical-path wall time and named
phase durations: intake, preparation, enumeration, evaluation, identity/order,
merge, property, parent retention, transfer, settlement, serialization, and
independent checking. It separately records route attempts, admitted routes,
selected routes, executed routes, fallback, first refusal and source locus,
workers used, candidate and edge counts, duplicate rate, width histogram,
materializations, logical charges, stored-state bytes, evidence bytes, and
output artifact bytes.
Overlapping phase timers are explicitly marked so their sums are not presented
as request wall time.
The passive Analyze selection seam reports echoed request entries and selected
providers, but does not observe attempts or actual admission; attempted,
admitted, executed, and fallback counts remain explicitly unmeasured there.

Paired observations retain both revisions and every raw round. Summaries report
medians, IQRs, paired differences, the noise measure defined in
`fsl-bench/BENCHMARKING.md`, and censored negatives. Allocation requests, peak
live allocation, process RSS, stored state bytes, evidence bytes, and logical
storage charges are independent metrics and are never substituted for one
another.

The explicit engine's width histogram counts each completed raw expansion
once, by emitted successor count. Bins zero through fifteen are exact widths.
The last bin counts widths sixteen and greater. Refused or unfinished
expansions are outside this observed denominator.

## Coverage census

The current census slice is an inventory of exactly seven prepared synthetic
probe workloads. It fixes stable IDs and distinct verdict obligations before
measurements are collected. It does not run the workloads or report a selected
backend, executed backend, baseline wall share, or coverage percentage.

| Stable ID suffix | Prepared probe input | Verdict obligation |
| --- | --- | --- |
| `mc/state_graph/objects-2/values-2` | Two-object, two-value ring | Exact counter-free result: 4 states and 8 edges |
| `mc/state_graph_symmetric/objects-3/values-3` | Three-object, three-value ring with exact symmetry | Exact symmetry-reduced result: 18 states and 54 edges |
| `mc/safety/objects-2/values-2` | Two-object, two-value safety product | 4 product states, 8 edges, and `Holds` |
| `mc/liveness/objects-2/values-2` | Two-object, two-value weak-fair liveness product | 12 product states, 28 edges, and `Holds` |
| `mc/frame_candidates/fields-2/range-1` | Two fields over the inclusive range zero to one | Exact counter-free enumeration: 4 states and 16 edges |
| `mc/observation/records-1` | One unrelated record | Exact counter-free result: 2 states and 2 edges |
| `package/read/models-1` | One prepared checked-package fixture | The checked package is read successfully |

These rows describe isolated prepared probes. They are not full command
requests, the Wayne-family denominator, examples, conformance requests,
customer-shaped source, or long-running requests. Those broader populations,
including narrow chain, skew, duplicate-heavy diamonds, wide frontier, real
edit/debug/replay, rejected unbounded controls, guarded-action and wide-frame
encodings, and the ten draft oracle families, remain separate census work.
The named draft oracle-family gap is CounterGrid, WrappingCounter, TokenRing,
Buffer, Peterson, FlagMutex, TestAndSet, NoLock, TwoPhaseCommit, and Dining.
Their mention registers coverage work only; this slice does not claim to have
run the referenced draft tests on current main.
The machine-readable inventory is emitted by
`fsl-bench-probe census initial-prepared-probe` using the existing `CorpusRow`
schema. Missing measurements remain explicit `NotMeasured` metrics.

Coverage is not a correctness claim. Every reported percentage uses the
explicit census denominator and a named verdict obligation. Historical rows
are labelled historical and never used as a same-session threshold. Missing
corpus access, phase counters, or backend execution evidence is listed as a
ranked gap before performance tuning.

## Open evidence gaps in this slice

This change defines the record contract; it does not claim that the corpus was
measured. The remaining work is ranked by what blocks a defensible comparison:

1. **Complete corpus census and Wayne families:** enumerate stable IDs and denominators
   for existing examples, conformance cases, customer-shaped requests, long
   jobs, and each named semantic family. The seven-row initial prepared-probe
   denominator above does not satisfy this broader census. No broad corpus run
   or wall-share baseline is included here.
2. **Route and execution receipts:** the passive selection snapshot echoes
   request entries and selected providers, but does not expose attempts or
   admitted counts. No per-item receipt ties an outcome to its actual provider,
   so executed and fallback counts remain unmeasured.
3. **Phase timing:** the ordinary command path exposes complete-request wall
   time, not separate intake, preparation, enumeration, evaluation,
   identity/order, merge, property, parent, transfer, settlement, serialization,
   or independent-check intervals. The schema does not invent these values.
4. **Engine and allocation coverage:** existing explicit-engine probes expose
   only their documented work counters. Other routes do not yet publish a
   common candidate/edge/duplicate/width/materialization view, allocation
   profiles, or stored-state accounting. RSS and logical charges remain
   separate.
5. **Paired collection and summaries:** `fsl-bench::run_record::paired`
   summarizes complete-request wall observations. It requires at least five
   attested exact-compatible, counter-free pairs; retains censored raw pairs
   while excluding incomplete or fallback pairs from timing statistics; and
   reports median, IQR, and relative MAD session noise. No comparative
   observations have been collected, so this plan makes no performance claim.

## Collection method

Use the same current-main and candidate builds in an alternating paired run on
one host. Record the environment before and after every round. Counter-free
wall measurements use the ordinary route. Allocation measurements and
instrumented route/engine counters use separate runs. Fresh process startup,
request preparation, code size, cache retention, output, and independent
checking remain in the complete-request cost even when a kernel-only time is
also reported.

Exact-result parity, typed resource stops, first witness, and evidence are
checked before any speed claim. Fingerprint rows are diagnostic and cannot
stand in for exact identity. A timeout, fallback, refusal, unsupported route,
or censored run remains visible and is not scored as a win.
