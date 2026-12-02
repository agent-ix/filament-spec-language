---
id: TC-3218
title: "The state-core source runner accounts for every case and keys every gap"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-350
    type: verifies
---
# TC-3218: The state-core source runner accounts for every case and keys every gap

## Description

Verify the state-core runner, its ticket-key registry, the required
source-coverage set, and the `FSPEC_FULL_QUALIFICATION` behavior. Scope:
FR-350-AC-21 to FR-350-AC-25 and FSpec FR-322-AC-567.

## Test Procedure

1. Run the pinned published state-core fixtures; confirm every case id is
   accounted for.
2. Remove one registry entry for a non-matching case; add an entry for a case
   that matches; add an entry for an unknown case id; blank a ticket key; use
   a valid key naming a closed issue; pin a different failure reason for a
   keyed case.
3. Remove the published fixture.
4. Run with `FSPEC_FULL_QUALIFICATION` unset and set over a corpus with a case
   lacking an adapter, a keyed state-core case, and a required source-coverage
   entry.
5. Remove a required unproduced-list entry for an operation or node form no
   case emits; add an entry for a produced item; blank a key. Confirm the
   intentionally no-producer forms and `state`/`snapshot` are outside the
   source-coverage registry and still retain their package-reader behavior.

## Expected Results

- Step 1: every case matched or keyed, none unaccounted.
- Step 2: each alteration fails the run, naming the case id; the closed issue
  key is rejected even though it names an existing issue.
- Step 3: the run fails before any case.
- Step 4: unset lists keyed gaps without failing; set fails for a missing
  adapter, an AC-23 state-core key or a required source-coverage entry.
- Step 5: each alteration fails the run naming the operation or form.
