---
id: TC-466
title: "S6a evaluates state clauses over their observations, pre reads and reaches"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-107
    type: verifies
---
# TC-466: S6a evaluates state clauses over their observations, pre reads and reaches

## Description

Verify the truth values of the ConfigVersion clauses, observation-qualified
reads under `pre`, and `reaches` semantics under caller bounds.

Scope: FR-107-AC-1, FR-107-AC-2, FR-107-AC-3.

## Test Procedure

Admit FR-108's case documents (FR-106) and call `evaluate_clause` with
explicit caller bounds and a direct `Cancel` handle.

1. `ParentOrder` over healthy-parent, absent-parent and violating-parent;
   `NoCycle` over healthy-parent, cycle and self-loop; `VersionAdvances` over
   unchanged-version, advanced-version and changed-version.
2. Over changed-version, evaluate the postconditions
   `pre(self.versionNumber) = 2`, `self.versionNumber = 4` and
   `pre(present(self.parent) implies deref(value(self.parent)).versionNumber = 1)`.
3. Use a variant of TC-458's fixture package that adds operation
   `probe(target: ConfigVersion)` on `ConfigVersion`, with no result and an
   empty frame, and the clause
   `pre ReachesTarget using v on Config::ConfigVersion::probe { reaches(self, target, parent) }`.
   Snapshot `chain` holds `a`, `b`, `c` with `a.parent = b`, `b.parent = c`,
   `c.parent` absent; snapshot `loop` holds `a` with `a.parent = a`. Each
   invocation uses the same snapshot as pre and post:
   a. `self` `a`, `target` `c`, over `chain`;
   b. `self` `a`, `target` `a`, over `chain`;
   c. `self` `c`, `target` `a`, over `chain`;
   d. `self` `a`, `target` `a`, over `loop`;
   e. case (a) with sufficient and insufficient search bounds.

Tag the tests `#[trace("TC-466", "FR-107-AC-n")]`.

The tests read evaluation's typed outcome and common stop record directly.
The Boolean is absent when a search bound stops traversal. A pre-cancelled
control returns cancellation at the defined poll point without a Boolean.

## Expected Results

- Step 1: `Completed(true)`, `Completed(true)`, `Completed(false)`;
  `Completed(true)`, `Completed(false)`, `Completed(false)`;
  `Completed(true)`, `Completed(true)`, `Completed(false)`.
- Step 2: all three `Completed(true)`.
- Step 3: (a) `Completed(true)`; (b) `Completed(false)`; (c)
  `Completed(false)`; (d) `Completed(true)`; (e) sufficient bounds complete
  as (a), while insufficient bounds return `Incomplete` with no Boolean.
