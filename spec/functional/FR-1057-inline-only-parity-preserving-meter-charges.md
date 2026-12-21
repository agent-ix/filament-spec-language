---
id: FR-1057
org: agent-ix
title: "Inline only outcome-preserving bounded operations"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/US-030, type: traces_to }
  - { target: ix://agent-ix/filament-spec-language/FR-295, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-561, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-276, type: depends_on }
---
# FR-1057: Inline only outcome-preserving bounded operations

## Description

Generated code MAY inline a bounded operation when checked types prove its
result fits the machine representation. The backend SHALL preserve the
interpreter's value, typed outcome and cancellation behavior.

## Inputs

Checked types, caller bounds and cancellation state.

## Outputs

The operation result or typed stopped outcome, with interpreter parity.

## Behavior

- The inline path SHALL use checked arithmetic and honor caller bounds before
  any later semantic operation. Overflow or a reached bound SHALL produce the
  interpreter's typed outcome without wrapping or publishing a partial value.
- Pending cancellation SHALL produce the same cancellation outcome as the
  interpreter. Generated code SHALL NOT introduce another cancellation
  channel.
- The backend SHALL use FR-561's fixed kernel shim symbols for operations it
  does not inline; it SHALL NOT expose or mirror private kernel accounting
  state.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1057-AC-1 | For each inline operation, the result at both range ends matches the interpreter; an overflow or reached caller bound produces the same typed outcome and no partial value. | Test |
| FR-1057-AC-2 | A recursive, quantifier or arithmetic call that reaches a caller bound or cancellation produces the interpreter's typed outcome and location. | Test |
| FR-1057-AC-3 | The backend has no private-kernel layout offsets or accounting mirror; operations it does not inline use the ordinary kernel shims. | Inspection |

## Dependencies

The exact kernel owns the operations that the backend does not inline.
