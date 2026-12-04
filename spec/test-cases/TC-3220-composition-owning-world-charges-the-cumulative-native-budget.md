---
id: TC-3220
title: Composition owning world charges the cumulative native budget before work
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1044
    type: verifies
---
# TC-3220: Composition owning world charges the cumulative native budget before work

## Description

Verify that package analyze construction charges semantic-value's actual
before-work requests for the root and premise-component owning worlds to one
invocation `NativeJoinBudget`, including work already spent reading composition
facts. The source route and package requests without a composition retain their
existing results. This verifies FR-1044-AC-16.

## Test Procedure

1. Build an admitted package whose owning type environment requires native
   work. Measure the actual work requests with a sufficient
   `NativeJoinBudget`, then exercise zero allowance and the exact measured
   allowance.
2. Start with a budget that has admitted prior composition-fact work, then
   spend one unit of the ledger first, then allow exactly the measured world work. Check that the first
   unpaid request refuses before semantic-value performs that work and that
   the denial reaches the command boundary.
3. Run a composition package route with a root package and premise-component
   package. Compare its result with the source route and exercise a package
   request without a composition as a control.

## Expected Results

- Zero allowance returns the first world work denial before the type
  environment changes. The exact measured allowance succeeds and preserves
  the package's closed declaration set and unit table.
- The later denial retains the first unpaid amount and consumed count, returns
  `stage_limit_exceeded` for `i2.work_units` with exit 22, and emits no partial
  item.
- Root and premise-component worlds consume one cumulative ledger. The source
  route and a package request without a composition retain their prior results.
