---
id: TC-1332
title: "Evaluate temporal evidence from the checked package's own nodes"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-532
    type: verifies
---
# TC-1332: Evaluate temporal evidence from the checked package's own nodes

## Description

Verify temporal evidence evaluated from a bare package and semantic equivalence with the two source routes. Scope: FR-532-AC-1 to FR-532-AC-12. **R** is the package of FR-517.

## Test Procedure

| Row | AC | Input | Expected |
| --- | --- | --- | --- |
| 1 | 1 | **R**'s four clauses over three packages; requests for `True`, `False`, `Pending` and each activation state; the three routes | equal completed semantic results; value- or search-limit stops have matching typed limit, setting, bound, required amount and locus |
| 2 | 2 | one clock row, one node id, one instance-bound atom, one operation, one interval, one operand edge replaced in turn in a reader-admitted package | `from_package` results differ from the unmutated ones; the in-process routes refuse `clause-unreadable` for the formula or operation cases |
| 3 | 3 | one authored clause per operator of the temporal list over `examples/config-version`, a distinguishing trace | equal completed verdict, settlement and support on all three routes |
| 4 | 4 | the FR-515-AC-22 clause and its swap; a clause with a non-first-use arena | `from_package` instance-bound sets `{0, 3}` and `{1, 3}`; valuations use first-use atom indices over `holds` nodes; the arena-keyed request reads another atom |
| 5 | 5 | the ledger binding and result identity from `from_package`; a ledger under source labels | `package.name()` component with no source identity label; the old ledger is another binding and is not read |
| 6 | 6 | duplicate `{ declaration, occurrence }` name rows | `AmbiguousName`; no other variant for any package |
| 7 | 7 | unbounded operator, timed interval, cycle, out-of-range operand, count mismatch; their readable counterparts; an overflowing tick sum | `clause-unreadable`; readable results; `history_span` `Incomplete` |
| 8 | 8 | two clauses of different nodes; a foreign `binding`; several occurrences with and without a selector; ordinals 7 then 3 | own rows; `binding-mismatch`; `occurrence-required`, `occurrence-unknown`; paired by key |
| 9 | 10 | `always[0,3] (holds(p) and holds(p))` against `always[0,3] holds(p)`; valuations of atom 0 and of atom 1 | one atom; one lookup per visited position; atom 1 not read; equal completed semantic results |
| 10 | 11 | gated on the aggregate-node dependencies: `on origin always[0,3] (sum(v) over past[0,2] <= 15)` with samples 3, 4, 5, 6, event-position false-extension, `Complete { through: 3 }`, closed scope; threshold 14 | the view reads the entry; `truth = True`; for 14 `truth = False` with `DecisiveCounterexample`; equal completed semantic results on the three routes |
| 11 | 12 | an occurrence with no name row; a capture of unprojectable type; the rows present | `clause-name`, `capture-type`; capture names and types are read from package bytes |
| 12 | 9 | search the evaluator and constructors for source activation, profile and clock reads and for `SourceIdentity` in `LedgerBinding` | none outside the cross-check |

Tag the test `#[trace("FR-532-AC-1", ..., "FR-532-AC-12", "TC-1332")]`; row 1 also carries FR-516-AC-18.

## Expected Results

Each row's Expected column.
