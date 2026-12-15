---
id: TC-3310
title: "Imported operation conditions on both model routes"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-940
    type: verifies
---
# TC-3310: Imported operation conditions on both model routes

## Description

Exercise FR-940-AC-85 on an imported Counter model. The unit permits
`inc` below 3 and requires the new value to exceed the old value by one.
Start the sole counter at 0 and judge the candidate with value 1.

## Test Procedure

For each row, expand the initial state and judge the candidate independently
on the checked source and its emitted, strictly admitted package. Observe
the first decisive false imported condition during each evaluation.
Positions count from zero within the operation's own list.

| Case | Imported requires | Imported ensures |
| --- | --- | --- |
| 1 | false | none |
| 2 | none | false |
| 3 | true, false | none |
| 4 | none | true, false |
| 5 | `self.value = 0` | `self.value > pre(self.value)` |
| 6 | none | false |

In case 6 alone give the operation a required object result whose type
has no instances in the candidate state. Leave the result unbound.

## Expected Results

1. Cases 1 to 4 yield no successor. Judgement rejects the precondition
   for cases 1 and 3 and the postcondition for cases 2 and 4. Both routes
   identify `ix://test/counter/Counter/inc` in package `test/counter`.
   The respective kind and position pairs are requires 0, ensures 0,
   requires 1 and ensures 1.
2. Case 5 yields the single increment to 1 and accepts the candidate.
3. Case 6 yields no successor and rejects the candidate at the
   postcondition check. No result can be bound, so neither evaluation
   identifies a false clause.
