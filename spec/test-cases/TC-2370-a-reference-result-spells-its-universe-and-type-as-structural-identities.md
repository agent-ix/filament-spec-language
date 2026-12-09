---
id: TC-2370
title: "A Reference result spells its universe and type as structural identities"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-650
    type: verifies
---
# TC-2370: A Reference result spells its universe and type as structural identities

## Description

A Reference result spells its universe and type as structural identities.

Scope: FR-650-AC-9.

## Test Procedure

Call `same` over the healthy current snapshot with the population reference to `child`, pass the completed value back, then call it with a hex-string universe and with an extra member in `object_type`. Test: `fsl-command/tests/it/run_value_spellings.rs` `a_reference_result_spells_structural_identities`.

Tag the tests `#[trace("TC-2370", "FR-650-AC-9")]`.

## Expected Results

- `universe` is a `{package, path, ordinal}` object. `object_type` is exactly `{"owner_effective_type":null,"original":{"package":"example/config-version","node":"ix://example/config-version/ConfigVersion"}}`, as FSpec FR-181-AC-21 requires, and `identity` is `"6368696c64"`. The passed-back value completes identical.
- The hex-string universe refuses `invalid_runtime_input`/`wrong-value-kind`, with message `reference conversion MalformedWire at /universe` and details exactly `{"path":"/universe"}`. The extra member refuses the same code and cause with message `reference conversion MalformedWire at /object_type` and details exactly `{"path":"/object_type"}`. Both refuse at stage `call`, exit 20, with no result document.
