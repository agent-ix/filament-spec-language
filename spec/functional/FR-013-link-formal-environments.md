---
id: FR-013
title: "Resolve native units against exact formal environments"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-002
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-005
    type: depends_on
---
# FR-013: Resolve native units against exact formal environments

## Description

When a native unit is linked under the formal-environment binding profile, the linker shall produce an immutable correspondence to its exact selected Contract IR declarations.

## Inputs

An owned ParsedUnit, a borrowed slice of validated Contract IR
DeclarationEnvironment values and caller-configured LinkLimits, each with a published default and used as given
with no ceiling. The public
`link(unit, environments, limits)` API is specified in
[the binding contract](../../docs/formal-environment-linking.md).

## Outputs

An immutable LinkedPackage borrowing the selected environments and owning the
original ParsedUnit, or the existing Box<Diagnostic> with a link phase and no
package. Declaration identities retain RequirementRef ownership, declaration
kind/path and original IR SourceSpan. Native occurrence spans retain exact source
bytes and the two source labels of FR-001 (authority and identity).

## Behavior

This profile uses existing IR canonical declaration bytes as its explicit formal
model artifact. Its package is the owner's exact PackageId namespace; its version is the exact
decimal spelling of the positive IR requirement revision. An import is selected by
that exact package, requirement and revision. This profile does not reinterpret
historical Filament artifacts or add a model decoder. All declarations/dependencies
inside an environment participate in that canonical artifact.

Every import is resolved before exposing a package. Missing package, stale
revision, ambiguous exports and missing declarations have distinct codes.
Repeated aliases contribute candidate exports; no first/last precedence is
inferred. A context needs one record and an explicit state value named self with
that record type. Field, value, enum and local references retain their respective
owners/scopes. Record/option/collection shape propagation enables field lookup;
it is not a Boolean/definedness judgment and cannot authorize evaluation.

The initial formal profile resolves current invariants, lexical let/quantifier
bindings, grouping, conditionals, fields, scalar operators and the present/value/
size/pre names. Native reference dereference/reachability and operation clauses
require their concrete semantic mapping and return unsupported_construct in this
profile. Snapshot availability, guarded unwraps, scalar inference, unit/type
equality and Boolean roots remain FR-006's subsequent checking phase.

**QSL-1810 disposition:** the `0-draft` linker carrier of the criteria retired below (`link`, `LinkedPackage`, `LinkLimits` and `src/linking*`) is deleted under ADR-011 M-6c, ADR-033 and FR-499. Each retired criterion is retained as migration history and is not an active acceptance obligation; import resolution on the spine is owned by FR-099 and FR-111.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-013-AC-1 | **RETIRED in QSL-1810; historical only.** LinkedPackage preserves exact source identity, bytes and all native/formal declaration loci after successful exact import selection. Ruling: the `link` stage, `LinkedPackage` and `LinkLimits` were the `0-draft` front end deleted in QSL-1810 (ADR-011 M-6c, ADR-033, FR-499); the spine resolves imports against supplied libraries and definition bundles under FR-099 and FR-111, which own no formal-environment linkage, so there is nothing left to assert. | Test (TC-030) |
| FR-013-AC-2 | **RETIRED (import digest removed).** An import is selected by its exact package, requirement and revision, and no digest exists to substitute. | Test (TC-030), retired |
| FR-013-AC-3 | The spine checker resolves lexical scopes, record fields, values and enum variants to their exact local or owner-qualified identities. A missing qualified-name target, a function that is not declared or a `let` binder used past its body refuses `missing_declaration` without a checked result; a qualified member reference whose qualifier names a declared enum that lacks the case refuses `ill_typed` without a checked result (FR-317-AC-6). An unresolved bare name in a Boolean right operand skipped by a literal left operand remains `ill_typed` and is still checked, as required by FSpec FR-006-AC-5. (The `0-draft` linker that first asserted this was deleted in QSL-1810; the criterion is carried by the layer-3 checker.) | Test (TC-031) |
| FR-013-AC-4 | **RETIRED in QSL-1810; historical only.** Unsupported reference/operation mappings refuse with unsupported_construct and never yield a package or Boolean result. Ruling: the `link` stage, `LinkedPackage` and `LinkLimits` were the `0-draft` front end deleted in QSL-1810 (ADR-011 M-6c, ADR-033, FR-499); the spine resolves imports against supplied libraries and definition bundles under FR-099 and FR-111, which own no formal-environment linkage, so there is nothing left to assert. | Test (TC-032) |
| FR-013-AC-5 | **RETIRED in QSL-1810; historical only.** Exact caller limits are admitted, a required next operation above a configured limit returns resource_exhausted, an input above a default links once that limit is raised to fit it, and zero does not disable a limit. Ruling: the `link` stage, `LinkedPackage` and `LinkLimits` were the `0-draft` front end deleted in QSL-1810 (ADR-011 M-6c, ADR-033, FR-499); the spine resolves imports against supplied libraries and definition bundles under FR-099 and FR-111, which own no formal-environment linkage, so there is nothing left to assert. | Test (TC-033) |
| FR-013-AC-6 | **RETIRED in QSL-1810; historical only.** Ambiguity diagnostics retain every conflicting formal declaration locus, and prior calls or candidate order cannot expose partial linkage. Ruling: the `link` stage, `LinkedPackage` and `LinkLimits` were the `0-draft` front end deleted in QSL-1810 (ADR-011 M-6c, ADR-033, FR-499); the spine resolves imports against supplied libraries and definition bundles under FR-099 and FR-111, which own no formal-environment linkage, so there is nothing left to assert. | Test (TC-034) |

## Dependencies

- [FR-005](FR-005-link-shared-model.md) owns the existing exact/missing/ambiguous/stale/atomic criteria TC-020–024.
- [FR-006](FR-006-check-defined-expressions.md) owns actual typing and definedness after linkage.
- [FR-010](FR-010-report-native-outcomes.md) owns the shared native diagnostic envelope.
- [IT-005](../integration/IT-005-qualify-native-model-consumption.md) requires real public IR consumption.
