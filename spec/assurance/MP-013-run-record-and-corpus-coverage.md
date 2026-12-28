---
id: MP-013
title: Record exact paired workload and route measurements
type: MeasurementPlan
status: active
owner: peter
metric: fsl.bench.run_record
definition_version: fsl.bench.run_record-v1
stage: baseline
ground_truth_kind: mechanical
objective:
  direction: lower
subject_identity:
  name: FSL complete request and engine work on an explicitly identified corpus row
  version: fsl-bench run-record/v1
statistical_design:
  population: >-
    Named FSL examples, conformance requests, customer-shaped source, and
    long-running requests, with an explicit denominator by semantic family.
    Each request and each separately measured route is a distinct row.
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
    baseline: same-session-current-main
protected_apparatus:
  - fsl-bench/src/run_record.rs
  - fsl-bench/src/bin/fsl-bench-probe.rs
  - fsl-bench/src/counters.rs
negative_controls:
  - kind: semantic-order
    description: >-
      Instrumentation is caller-owned and passive. A counter-free execution
      retains its original semantic ordering, verdict, first witness, typed
      refusal, locus, and evidence bytes.
  - kind: selected-versus-executed
    description: >-
      A negotiated or selected backend is never reported as executed without
      an execution result. Record the selected route, actual route, fallback,
      refusal, and incomplete outcome independently.
  - kind: exact-versus-fingerprint
    description: >-
      Exact identity and fingerprint runs use distinct labels and never share
      a performance claim or correctness scope.
  - kind: cold-versus-warm
    description: >-
      Fresh process, reused binary, cold request, and warm repeated request
      remain distinct observations; preparation and code size remain charged.
  - kind: missing-corpus-data
    description: >-
      Every percentage names its denominator. Unmeasured rows and unavailable
      counters carry an explicit reason and are never zero-filled or omitted
      from coverage summaries.
relationships:
  - target: ix://agent-ix/filament-spec-language/NFR-147
    type: measures
---

# Record exact paired workload and route measurements

## Record contract

One `fsl-bench/run-record` value at version 1 represents one process observation. It
identifies the corpus row and semantic family, source and harness revisions,
toolchain, host and CPU, worker count, load before and after, competing clients,
seed, selected and executed backend, exact or fingerprint identity mode, and
fresh/reused process plus cold/warm request mode. Missing values include a
reason; they do not default to zero. The passive Analyze snapshot counts its
admitted and selected requests, while executed and fallback counts stay
explicitly unmeasured until a provider receipt is exposed after execution.

The record separates request wall time from critical-path wall time and named
phase durations: intake, preparation, enumeration, evaluation, identity/order,
merge, property, parent retention, transfer, settlement, serialization, and
independent checking. It separately records route attempts, admitted routes,
selected routes, executed routes, fallback, first refusal and source locus,
workers used, candidate and edge counts, duplicate rate, width histogram,
materializations, logical charges, stored-state bytes, evidence bytes, and
output artifact bytes.
Overlapping phase timers are explicitly marked so their sums are not presented
as request wall time.

Paired observations retain both revisions and every raw round. Summaries report
medians, IQRs, paired differences, the noise measure defined in
`fsl-bench/BENCHMARKING.md`, and censored negatives. Allocation requests, peak
live allocation, process RSS, stored state bytes, evidence bytes, and logical
storage charges are independent metrics and are never substituted for one
another.

## Coverage census

The census gives an explicit count denominator and measured baseline wall share
for examples, conformance, customer-shaped source, and long-running requests.
It separates a hand-written graph oracle from compiler-accepted customer
source, a backend selected during negotiation from the backend actually run,
and the full request from kernel-only timing. It retains graph, safety,
liveness, frame-candidate, observation, and checked-package rows; narrow chain,
skew, duplicate-heavy diamonds, wide frontier, real edit/debug/replay, and
rejected unbounded controls; both guarded-action and wide-frame encodings; and
the ten draft oracle families named by the architecture study. Each row records
its own verdict obligation and unsupported or incomplete outcome.

Coverage is not a correctness claim. Every reported percentage uses the
explicit census denominator and a named verdict obligation. Historical rows
are labelled historical and never used as a same-session threshold. Missing
corpus access, phase counters, or backend execution evidence is listed as a
ranked gap before performance tuning.

## Open evidence gaps in this slice

This change defines the record contract; it does not claim that the corpus was
measured. The remaining work is ranked by what blocks a defensible comparison:

1. **Corpus census and Wayne families:** enumerate stable IDs and denominators
   for existing examples, conformance cases, customer-shaped requests, long
   jobs, and each named semantic family. No broad corpus run or wall-share
   baseline is included here.
2. **Executed-route receipts:** `with_analyze_execution` exposes admitted and
   selected routes before execution, but no per-item receipt tying an outcome
   to its actual provider. The snapshot leaves executed and fallback counts
   unmeasured.
3. **Phase timing:** the ordinary command path exposes complete-request wall
   time, not separate intake, preparation, enumeration, evaluation,
   identity/order, merge, property, parent, transfer, settlement, serialization,
   or independent-check intervals. The schema does not invent these values.
4. **Engine and allocation coverage:** existing explicit-engine probes expose
   only their documented work counters. Other routes do not yet publish a
   common candidate/edge/duplicate/width/materialization view, allocation
   profiles, or stored-state accounting. RSS and logical charges remain
   separate.
5. **Paired collection and summaries:** no new runner in this slice writes
   paired raw observations, medians/IQRs, session noise, or censored-negative
   summaries. Those must be collected from alternating same-host runs before
   this plan can claim an NFR-147 comparison.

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
