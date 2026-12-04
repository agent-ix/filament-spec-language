---
id: TC-448
title: "An identical repeat registration is refused as a duplicate"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-075
    type: verifies
  - target: ix://agent-ix/filament-specification/FR-290
    type: verifies
---
# TC-448: An identical repeat registration is refused as a duplicate

## Description

Verify that registering a backend identity a second time, with a descriptor
equal in every descriptor member -- identity, provider origin, advertised
pairs, retained `domains`, and evidence-kind set -- is refused like any other
second registration of that identity, and the registry holds no registration
of it. Scope: FR-075-AC-7.

Mirrors filament-specification's TC-282 DB-01 and DB-02 vectors
(FR-290-AC-10); this test case verifies the rule against `fsl-route`'s real
`Registry`.

## Test Procedure

1. Register backend `A` advertising `value-validity` and no evidence kinds.
2. Register `A` again with the same members: identity, origin, advertised
   pairs, `domains`, and evidence-kind set.
3. Register a third, unrelated backend `B`.
4. Compute the candidate set for `value-validity` with no named backend, and
   one item naming `A`.
5. Read the registry's registration refusals.

## Expected Results

Step 2 is refused with `invalid_capability`/`duplicate-backend` keyed `A`.
Step 4's unnamed candidate set holds `B` only, and the item naming `A`
receives the unknown-backend marker. Step 5 reports one refusal, for `A`. The
result is identical however many times the equal descriptor is repeated, and
independent of where in the sequence `B` is registered.
