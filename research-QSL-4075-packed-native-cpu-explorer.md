# QSL-4075 research: packed native CPU model explorer

## Decision

**GO** for a bounded, separately reviewed implementation proposal. Generate a
model-specific transition kernel from checked FSL input and keep EN-1's
existing search, result settlement, and replay contracts authoritative. The
first implementation should be a CPU-only, safety/reachability slice. The
router selects it automatically only when the entire request matches its
published profile; other requests use the existing exact reference engine.
Once native preparation starts, typed refusals and failures do not trigger a
silent switch. This is not a claim that the full feature is implemented or
that the reported Warpspec speedups transfer to FSL.

Do not route this through the existing scalar execution backend seam. ADR-029
EB-1's `ExecutionBackend` evaluates selected package entries and clauses; EB-7
defines `fsl-jit` as a checked-term translator. A state graph engine has
different inputs, outputs, completeness conditions, and replay obligations.
The least disruptive placement is an EN-1 engine provider in the model-check
layer, with a generated transition kernel kept behind that provider. A new
crate is justified only if the dependency graph can keep code generation out
of `fsl-analyze` without introducing a reverse dependency; decide that during
the implementation design. Do not change FR-101's public contract or silently
fall back to another engine.

## Evidence and limits

Warpspec's author reports compiling a TLA+ specification plus config into a
fixed-shape `no_std` Rust state machine. For PaxosCommit RM=3, its CPU path
reports 1,357,590,081 distinct states in 74.9 seconds on 24 threads, while
TLC reports 4 h 40 min on 24 workers. The author attributes much of the CPU
gain to static type/range analysis, bit-packed state, and avoiding dynamic
value trees. The same report says 152 of 191 exhaustive examples matched TLC
and 39 were refused at compile time. Those are author-reported results on
another language and machine, not an FSL performance forecast.

The relevant architecture pattern is a compact state representation plus a
single successor-emission path. The author reports that consolidating action
branches through an enabled-action mask and one sink path improved a GPU
kernel, while making its CPU variant about 3% slower. Therefore FSL should
benchmark CPU alternatives instead of importing GPU-specific claims. The
article also describes rebuilding a counterexample with parent pointers only
after a failure; FSL can consider that only if the reconstructed trace passes
the existing native replay path and remains exactly reproducible.

FSL has a promising checked-input boundary: FR-120's `ModelSystem` builds
finite state-model successors, FR-101 owns canonical breadth-first exploration,
and ADR-018 assigns every-behaviour model-check outcomes to EN-1. FSL's
existing `fsl-bench` model-check axes measure state graph, safety, liveness,
frame candidates, and observation; they are the baseline workloads. They
already expose distinct-state and edge throughput and include workload
fingerprints, memory probes, fingerprinting, and spill variants. A generated
kernel is most likely to help successor construction and state-key work, not
every part of temporal product exploration, certificate construction, or
settlement.

## Architecture and semantic boundaries

- Keep FR-101's canonical successor and state-key ordering, limits, horizon,
  cancellation, outcome types, and sample behavior. The generated path is an
  EN-1 implementation choice, not a new outcome or verdict.
- Preserve source-order/action ordering and duplicate transition accounting
  required by FR-101 and ADR-018. State packing must be injective over the
  admitted finite domain; overflow or an unrepresentable value is an explicit
  refusal or resource stop, never truncation or a colliding key.
- Keep temporal liveness, fairness, SCC/product work, symmetry, and replay on
  their existing exact path for the first slice unless each is separately
  qualified. In particular, a safety-only generated path must not claim an
  every-behaviour liveness result.
- Route recursively unbounded or dynamically shaped values, unbounded
  integers, unsupported maps/sets/sequences, dynamic calls, and other
  out-of-profile shapes to the current exact reference engine; do not guess a
  finite bound. If native preparation is invoked for one, return a stable
  typed refusal naming the construct and source locus.
- FR-1070's implementation profile is finite fixed-identity populations with
  Boolean, binary64, bounded-integer, enum, finite-reference and recursively
  optional fields, plus a bounded scalar Boolean/equality clause grammar.
  Profiles are versioned: widening the field, operation, frame or expression
  grammar requires its own parity and replay evidence before routing.
- Treat `fsl-aot` as an evaluated alternative only. ADR-029 EB-6 specifies an
  AOT contract for checked function/clause evaluation through a driver
  generator and PL-3 framing. It does not define a whole-model search engine
  and is not evidence that a shipped `fsl-aot` crate exists. Extending the
  contract would widen that seam and conflate entry evaluation with EN-1.
- Keep `fsl-jit` out of the first design. ADR-029 EB-7's Cranelift path
  translates checked terms for evaluation; its acceptance, parity, and
  resource contract do not supply graph storage, traversal, or replay.
- The provider may use Cranelift directly to compile its finite transition
  IR; it must not call or depend on `fsl-jit`. Such a direct dependency needs
  its own pinned workspace dependency evidence and is justified only by the
  state-transition ABI and preparation budget owned here. QSL-5063 places
  this generator in `fsl-native-model`, consumed by `fsl-engine-explicit`,
  and exact-pins all six Cranelift components to `=0.137.3` in the workspace.
  The scalar backend uses the same version pins but remains in `fsl-jit`;
  there is no generator dependency on `fsl-jit` or `fsl-analyze`.
- FR-1070's native preparation limits are operational caller bounds, excluded
  from `ModelCheckRequestIdentity`. They may turn execution into a named
  incomplete stop, but do not change the semantic request identity or a
  completed proof. The common stop record retains the actual setting, bound,
  and measured need; certificate identity does not include preparation cost.
- Typed refusals carry checked declaration occurrence identity and the
  original artifact/coordinates when present. The smallest inadmissible
  child is selected by category: declaration for unbounded integer or
  population identity, type node for unsupported values, expression node
  for unsupported syntax/calls, operation declaration for effects/results,
  frame clause for frame violations, and request item/reduction selection for
  features rejected before preparation. Generated nodes have identity but no
  source coordinates; offsets are never guessed from text.

## Benchmark and go criteria

Compare the generated transition path against current EN-1 on the existing
`mc/state_graph`, `mc/safety`, `mc/liveness`, `mc/frame_candidates`, and
`mc/observation` workloads, plus a checked-package workload that exercises
the proposed finite-layout subset. Report compile/prepare cost separately
from warm search, states/s, edges/s, peak RSS, stored state bytes, refusal
coverage, and exact result parity. Repeat paired A/B rounds on the same host
in one session using the live method in `fsl-bench/BENCHMARKING.md`.

Run ablations for the proposed M1–M4 dimensions (seen-set strategy,
level-parallel search, compact state storage, and fingerprint/spill choices)
one at a time; label any combination explicitly. Do not attribute a gain to
packing when it came from changing search or collision policy. Fingerprint
mode is approximate and cannot be used for an exact FR-101 verdict unless a
lossless verification path proves no collision can suppress a distinct state.
Disk spill must retain the current resource and cleanup guarantees.

Proceed beyond the bounded slice only if all generated and refused inputs
settle consistently, replayed counterexamples match, and at least one
predeclared successor-heavy axis improves beyond session noise without
material regressions in other admitted axes. If the compiler work, code size,
or refusal surface costs more than the measured savings, defer wider adoption
and retain EN-1 as the sole route.

## References

- [Warpspec author report](https://praveenperera.com/blog/tla-model-checking-4600x-faster-on-a-gpu/)
- [Warpspec architecture](https://github.com/praveenperera/warpspec/blob/master/docs/architecture.md)
- FSL [FR-101](spec/functional/FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md), FR-120, ADR-018, ADR-029, and `fsl-bench/BENCHMARKING.md`.
