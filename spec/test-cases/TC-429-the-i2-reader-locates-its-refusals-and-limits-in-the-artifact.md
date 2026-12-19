---
id: TC-429
title: "The I2 reader locates its version refusal and its limits in the artifact"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-096
    type: verifies
---
# TC-429: The I2 reader locates its version refusal and its limits in the artifact

## Description

Verify FR-096's O-22 reader: the I2 reader carries IR's version refusal as
`unknown_wire`/`unsupported-wire` naming the actual and expected versions at
`/contract_version` in the artifact, locates IR's limits
at IR's pointer, and gives its own byte ceiling and a refusal at no value
no locus. This catches an
empty pointer standing in for a located failure.

Scope: FR-096-AC-9, FR-096-AC-10, FR-096-AC-18.

## Test Procedure

1. Read bytes whose `contract_version` is `filament.checked-package/v2`.
2. Read a v3 wire whose graph has more nodes than node bound `B`.
3. Read bytes longer than the artifact byte ceiling.
4. Read bytes that are not JSON.
5. Read a v3 wire carrying one space after the opening brace.

Tag the tests `#[trace("TC-429", "FR-096-AC-n")]` with the AC each backs.

IR's own depth limit is IR's to delete
(ADR-030 D-8 O-1).

The bound and noncanonical fixtures are current v3 packages. The version-refusal fixture changes the current discriminator to v2. The malformed JSON control uses bytes that are not JSON.

## Expected Results

- Step 1: `StageFailure::Refused`, code `unknown_wire`/`unsupported-wire`,
  `actual` `filament.checked-package/v2` and `expected`
  `filament.checked-package/v3`, locus `Locus::Artifact` with pointer `/contract_version`.
- Step 2: `StageFailure::Limit`, kind node count, bound `B`, IR's consumed
  counter, locus `Locus::Artifact` with IR's pointer.
- Step 3: kind input bytes and no locus.
- Step 4: a refusal with no locus.
- Step 5: the envelope refusal carries the native code `noncanonical_wire`, not `invalid_package`.
