---
id: FR-1082
org: agent-ix
title: "Confirm batched synthesis candidates natively"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-754, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-1037, type: depends_on }
---
# FR-1082: Confirm batched synthesis candidates natively

## Description

When a qualified accelerator evaluates finite synthesis candidates, the
synthesis owner SHALL preserve candidate order and native validation.

## Behavior

Encode the admitted finite domain and reference cost order exactly. Batch
independent evaluations and commit the canonical prefix before settling a
candidate or resource stop. Native validation retains original source or
package identity, value, constraints and any required cross-form agreement.
A validated candidate remains a candidate under the existing contract. Settle
`no-candidate` only after complete exact enumeration of the admitted domain.
A missing row, unqualified predicate or incomplete device batch cannot
establish absence.

The programmatic run selection may request the compiled CPU proposal backend
for checked source declarations over a bounded integer domain. Its admitted
subset has no cost ranking and uses a proven total fixed-width scalar
predicate. The reference enumerator still advances and commits each exact
candidate, applies the original search limits, and confirms any proposal
through the strict checked-package reader. Routes outside that admission,
including package-only runs, use reference enumeration. A failed batch is
discarded before reference evaluation resumes at the same candidate.

## Dependencies

[FR-754](./FR-754-build-check-and-run-a-bounded-synthesis-declaration.md) owns
enumeration and candidate status.
[FR-1037](./FR-1037-run-a-value-synthesis-from-the-run-request-s-synthesis-member.md)
owns the checked-package run path.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1082-AC-1 | Two satisfying candidates delivered out of order produce the same canonical candidate, visited count and validated status as the reference. Reaching a bound retains the native incomplete/unchecked disposition. Removing one output row cannot produce no-candidate, while a complete unsatisfiable finite fixture can. | Test |
| FR-1082-AC-2 | On a fixture with required candidate value 7, inject a structurally valid proposal marking 6 as satisfying. The independent native check returns the owned rejected disposition for 6, without validated status. | Test |
