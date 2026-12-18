---
id: FR-1054
org: agent-ix
title: "Prepare engine evaluations through the execution backend"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/US-030, type: traces_to }
  - { target: ix://agent-ix/filament-spec-language/FR-294, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/ADR-018, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/ADR-024, type: depends_on }
---
# FR-1054: Prepare engine evaluations through the execution backend

## Description

EN-1's explicit-state search and ADR-024's statistical EN-4 SHALL evaluate
checked expressions through the caller-selected `ExecutionBackend`. EN-4
here means ADR-024 ST-1, not ADR-018's Kani engine row. Preparation belongs
to the engine run, not to a state expansion or a sample.

## Inputs

The checked subject, a strict primary execution plan and optional caller-
selected alternate, separate prepare and evaluation limits, the worker
allocation and cancellation handle. A plan names its evaluator, optional EN-1
exploration mode and accounting-policy identity. Direct FR-294 execution
continues to request one backend and never selects an alternate.

```rust
pub struct ExecutionPlan<Evaluator> {
    pub evaluator: Evaluator,
    pub exploration: Option<ExplorationMode>,
    pub accounting_policy: AccountingPolicyIdentity,
}
pub struct ExecutionPlanRequest<Evaluator> {
    pub primary: ExecutionPlan<Evaluator>,
    pub alternate: Option<ExecutionPlan<Evaluator>>,
}
```

The primary is mandatory. The alternate is one explicit caller choice, not a
search order over installed backends. Accounting-policy identity is bound at
both preparation and invocation. Compile-work and generated-code-byte ceilings
remain separate from that semantic policy identity.

## Outputs

The existing engine result plus non-semantic execution provenance, or the
seam's typed refusal, preparation stop or call failure. Provenance records the
original request, the primary refusal when one occurred, and the actual plan
selected. It is outside the FR-286 semantic outcome identity.

## Behavior

- Before search or sampling and before any semantic debit, the engine SHALL
  select and prepare every checked entry and worker needed by guards,
  successor construction, invariants and sampled event or measure evaluation,
  including their transitive function calls. Every worker SHALL report ready
  before any worker begins the run.
- The engine SHALL reuse that prepared value for every state or sample in
  the run. If the prepared type is `Send + Sync`, workers MAY share an
  immutable prepared value; otherwise each worker SHALL prepare its own
  value once before evaluating work assigned to it.
- Each evaluation SHALL own its mutable frame, meter, admitted input and
  cancellation state. Workers SHALL share no mutable evaluation frame.
- `filament.value.accounting/v1` SHALL preserve its established stop
  descriptor and next-charge semantics. A pending logical stop slot belongs
  only to a later accounting identity that is explicitly implemented and
  selected; it SHALL NOT be inferred for an unknown identity.
- The primary plan is strict. A caller-selected alternate MAY be tried once
  only after a typed, eligible preflight refusal: an unavailable backend,
  unsupported reachable entry or eligible host-resource refusal. The report
  SHALL retain the requested primary, its refusal and the actual selected
  plan. A semantic admission refusal, prepare Limit, Cancelled or Fault SHALL
  stop without trying the alternate. A prepared artifact whose accepted
  accounting-policy identity differs from its invocation SHALL fault.
- An unsupported selection SHALL preserve its typed cause. No backend switch
  occurs after selection or after any search/sample work begins.
- Reuse SHALL NOT reuse a previous call's result, spent budget or object
  bindings. Scheduling SHALL preserve the engine's canonical result for
  the same semantic inputs and limits.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1054-AC-1 | A recording backend over an EN-1 model with a guard, successor and invariant observes one prepare per run and calls for all three entry kinds across at least ten expansions; statistical EN-4 over ten samples likewise prepares once and evaluates every sample through that backend. No prepare occurs inside an expansion or sample. | Test |
| FR-1054-AC-2 | With four workers, a shareable backend has a compiling `Send + Sync` assertion and one shared prepared value; a deliberately non-shareable backend prepares exactly once per used worker inside that worker. No worker begins until every required worker is ready. A refusal by any worker drops the successful worker-local preparations without running work and is eligible for the caller's alternate only when every refusal is eligible. The same fixture yields the interpreter's result in both modes, with independent per-call meter totals and object bindings. | Test |
| FR-1054-AC-3 | With primary JIT and alternate interpreter, an unsupported reachable guard on JIT is recorded and the interpreter is selected before any search work; the report retains both requested plans, the primary refusal and actual interpreter. A semantic admission refusal, prepare Limit, Cancelled or Fault never selects the alternate. A policy mismatch after preparation faults. Direct FR-294 calls remain strict with no alternate. | Test |

## Dependencies

The seam and call failures are owned by FR-294. Engine settlement remains
ADR-018 and ADR-024; this requirement adds no verdict vocabulary.
