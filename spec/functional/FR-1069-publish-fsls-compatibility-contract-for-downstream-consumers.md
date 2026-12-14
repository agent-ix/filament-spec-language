---
id: FR-1069
title: "Publish FSL's compatibility contract for downstream consumers"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-344
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-345
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-1052
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-760
    type: references
  - target: ix://agent-ix/filament-specification/FR-660
    type: depends_on
---
# FR-1069: Publish FSL's compatibility contract for downstream consumers

## Description

FSL SHALL state in this requirement what a downstream agent-ix consumer (the
driver, the integration suite, the protocol and codegen crates) relies on, so
that no consumer reaches a private item.

## Inputs

- The public libraries of the FSL workspace and the Cargo manifests of their
  consumers.

## Outputs

None: this requirement states the contract.

## Behavior

- **Surface classes.** The refinement gates are the public library
  `fsl_qualification::refinement` (FR-344), driven by the developer-only
  `xtask refinement` CLI; they have no driver verb. The certification
  default is `fsl_replay::CertificationPolicy::{for_assurance_selections,
  for_profile_selected}` (FR-1052). A provider's party is
  `fsl_route::ProviderParty` (FR-288), stated by the host's registration
  call. The developer-only gate checks (`xtask::refinement::layering_check`)
  are not a consumer contract.
- **API version expectation.** A consumer states the FSL version it expects
  with a Cargo `tag`, or a registry `version`, in its committed manifest
  (FSpec FR-660-AC-3); FSL adds no `rev` clause and no run-time version
  handshake. `Application::BUILD` names a build and is never a gate. Wire
  compatibility is the exact format identity of the wire in use.
- **Case-based evidence.** A refinement gate result (FR-343, FR-345) covers
  the listed cases of one corpus in one build. It is never a requirement
  record, a claim settlement or a `proved`: no type of
  `fsl_qualification::refinement` converts into a terminal record or a proof
  result, and every gate report holds `scope` `listed-cases` and no `proved`.
- **One certification default.** FR-1052's default policy has one definition,
  `CertificationPolicy::for_assurance_selections`; `fsl-command` keeps none
  of its own.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1069-AC-1 | No type in `fsl_qualification::refinement` converts into `TerminalRecord`, `ProofResult` or a settlement, and the reports of a versioning run and a layering run each hold `scope` `listed-cases` and no `proved`. | Test (TC-3309) |
| FR-1069-AC-2 | `CertificationPolicy::for_assurance_selections` and `for_profile_selected` are the only definition of FR-1052's default: every route in `fsl-command` that reads the default calls them, and `fsl-command` holds no function that tests the selections for the assurance profile. | Test (TC-3309) |

## Dependencies

- FSpec FR-660: version expectations in Cargo files only.
- FR-344, FR-345: the gates and their reports.
- FR-1052: the certification policy.
- FR-288: the provider party.

## References

- QSL-4486 (TOOL-03).
