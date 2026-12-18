---
id: TC-2142
title: "A checked package of another document type is refused"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-760
    type: verifies
---
# TC-2142: A checked package of another document type is refused

## Description

A checked package of another document type is refused.

Scope: FR-760-AC-4.

## Test Procedure

Emit a current S4 package and admit it through `filament_contract_model::CheckedPackage::read` with bounded limits and its producer evidence. Replace `contract_version` with `filament.checked-package/v2` and read the mutated bytes with the same limits and evidence.

Tag the tests `#[trace("TC-2142", "FR-760-AC-4")]`.

## Expected Results

- The result is `Refused` with code `UnknownContractVersion` and `contract_version` `filament.checked-package/v2` at `/contract_version`; no package is admitted.
