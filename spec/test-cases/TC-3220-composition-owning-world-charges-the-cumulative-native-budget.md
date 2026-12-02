---
id: TC-3220
title: Composition owning world charges the cumulative native budget before work
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1044
    type: verifies
---
# TC-3220: Composition owning world charges the cumulative native budget before work

## Scope

FR-1044-AC-16.

## Method

Exercise the package world's caller-provided semantic-value before-work hook
with an admitted package that has an owning type environment requiring native
work. Measure the builder's actual work requests once with a sufficient
`NativeJoinBudget`, then repeat with zero allowance, an exact allowance and a
limit one unit below the measured total after prior work has already been
admitted into the same budget. Check that the command boundary preserves a
world denial as `stage_limit_exceeded` for `i2.work_units`, with exit 22.
Exercise the composition package route with the root package and a premise
component package to check that both world builds share the invocation's
ledger and that the normal package result agrees with the source route.

## Expected

- Zero native work allowance returns the caller's first world work denial
  before the type environment is changed.
- The exact measured allowance succeeds, preserving the package's closed
  declaration set and existing unit table.
- A later denial after earlier charges preserves the first unpaid work amount
  and consumed count, returns `stage_limit_exceeded` for `i2.work_units` with
  exit 22, and emits no partial item.
- Root and premise component worlds consume one cumulative native ledger.
- The source route and a package request without composition retain their
  prior result.
