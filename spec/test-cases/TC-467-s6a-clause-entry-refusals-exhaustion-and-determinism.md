---
id: TC-467
title: "S6a clause entry refuses bad selections and is deterministic"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-107
    type: verifies
---
# TC-467: S6a clause entry refuses bad selections and is deterministic

## Description

Verify bounded outcomes, the entry's input refusals, determinism and the S6a
seam probe for the `ProtocolClause` arm.

Scope: FR-107-AC-4, FR-107-AC-5, FR-107-AC-6.

## Test Procedure

1. Evaluate `ParentOrder` over healthy-parent with a zero search bound, then
   again with sufficient bounds.
2. Call `evaluate_clause` with the name `sameIdentity` (a function), and with
   the name `NoCycle` over observations admitted for `ParentOrder`.
3. Evaluate every FR-108 case that reaches S6a twice.
4. Run `xtask seam-probe` with the `ProtocolClause` S6a variant probed.

Tag the tests `#[trace("TC-467", "FR-107-AC-n")]`.

## Expected Results

- Step 1: a typed stopped outcome with no truth; then `Completed(true)`.
- Step 2: `InputRefusal::UnknownClause`; `InputRefusal::ObservationsMismatch`;
  neither enters evaluation.
- Step 3: equal `Evaluation`s.
- Step 4: E0004 at exactly the checked-in S6a seam list, which names the
  `ProtocolClause` arm.
