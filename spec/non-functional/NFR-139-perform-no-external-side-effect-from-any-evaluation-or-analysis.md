---
id: NFR-139
org: agent-ix
title: "Perform no external side effect from any evaluation or analysis"
type: NFR
quality_attribute: safety
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-215
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-206
    type: references
  - target: ix://agent-ix/filament-specification/FR-182
    type: depends_on
---
# NFR-139: Perform no external side effect from any evaluation or analysis

## Statement

Every FSL evaluation, simulation, exploration, analysis and replay shall
observe or recommend only: it shall read its inputs and return typed
results, and shall perform no external business side effect, start no
process, open no network connection and invoke no effect adapter. The sole
file-write exception is private, run-scoped scratch storage for an explicit
model-check spill request (FR-126); scratch is not caller output and cleanup
is attempted before every return.

## Scope

This is the language's side of the observe-or-recommend boundary (FSpec
FR-182). FSL provides that boundary with the constructs it already has; it
adds no construct for it. A protocol `attempt`, `effect` or `commit` is a
modelled step: the protocol system applies it to the model state it holds in
memory (FR-206, FR-215) and to nothing outside. Every result FSL returns
(a verdict, a counterexample, a simulated behaviour, an enabled step) is a
recommendation in FSpec FR-182's sense. Executing an effect needs an
authority grant and an idempotency key, which only FSpec FR-182's effect
adapter holds, outside the language; no FSL crate depends on or calls one.

The rule covers the crates that evaluate and analyse: `fsl-semantics`,
`fsl-package`, `fsl-eval`, `fsl-analyze`, `fsl-route` and `fsl-replay`,
in their shipped source (test code is outside the rule). The command-line
front end and the language server read and write the files a user names and
are outside this rule.

For the FR-126 spill strategy, only the analysis engine may create private
scratch files in its run-scoped scratch directory. It shall not open, replace,
or append to caller inputs or outputs. A positive resident-memory ceiling that
prevents further progress even after spill returns FR-126's
`Stopped{ResourceExhausted, ReachedLimit}` and never a completed answer.
Scratch creation, read, write, verification or removal errors return FR-126's
typed `ModelCheckRefusal::SpillStorage`, not a model verdict. Scratch is
removed before a return when cleanup succeeds. A cleanup failure is itself the
typed refusal and names the failed operation and run-local segment, without
claiming that the scratch directory was removed. This guarantee covers
returned outcomes, not abrupt process termination or power loss.

## Rationale

An analysis that could act on the world would turn a counterexample search into a sequence of real business actions. Keeping every FSL result a recommendation is what lets a user run exploration and replay freely and leaves authority and idempotency with the one component that holds them.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
| --- | --- | --- | --- |
| Uses of process, network or effect-adapter APIs in the shipped source of the listed crates | 0 | 0 | Test |
| Persistent files written outside caller output by an exploration or simulation | 0 | 0 | Inspection |
| Spill scratch files remaining after a returned model-check outcome whose cleanup succeeded | 0 | 0 | Inspection |

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| NFR-139-AC-1 | The shipped source of `fsl-semantics`, `fsl-package`, `fsl-eval`, `fsl-analyze`, `fsl-route` and `fsl-replay` (every `.rs` file under each crate's `src`, excluding files named `tests.rs` and files under a `tests` directory) contains no use of `std::process`, `std::net`, `Command::new` or `TcpStream`, and none of those crates' manifests names a dependency that provides process spawning, networking or an effect adapter. | Test (TC-2024) |
| NFR-139-AC-2 | Exploring a protocol whose `attempt` applies an operation that writes a model field, and simulating it, changes only the in-memory model state of the returned states and writes no file outside the caller's output. | Inspection (TC-2024) |
| NFR-139-AC-3 | With FR-126 spilling forced for exact and fingerprint model checks, scratch is private to the run and no caller input or output is created or modified. A successful completion, cancellation or non-storage refusal removes the run's scratch. A positive ceiling that prevents further progress returns `incomplete` with `spill_memory_bytes`; a scratch create/read/write/flush/verify/close/remove error returns `ModelCheckRefusal::SpillStorage`, never a model verdict or certificate, and names the store, operation, stable error category and segment when available. | Test (TC-3245) |

## Verification

TC-2024 scans the listed crates (row 1 and 2) and inspects an exploration and a simulation (row 3). TC-3245 additionally inspects the model-check scratch-store lifecycle through each returned exit path.
