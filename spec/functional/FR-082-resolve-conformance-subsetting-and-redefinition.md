---
id: FR-082
title: "Resolve conformance, subsetting and redefinition over the closed declaration set"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-012
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-081
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-056
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-151
    type: depends_on
  - target: ix://agent-ix/filament-specification/AD-006
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-semantic-value/FR-108
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-259
    type: references
---
# FR-082: Resolve conformance, subsetting and redefinition over the closed declaration set

## Description

When checking a specialization, a subsetting feature or a redefining member
against the declaration it narrows, the model checker SHALL decide conformance
over the closed ancestor graph the admitted domain package declares. The model
checker SHALL check every independent variance axis the redefined member kind
defines. The model checker SHALL report every failing axis rather than
stopping at the first.

This requirement is FSL's own binding of filament-specification
[FR-151](ix://agent-ix/filament-specification/FR-151)'s conformance and
redefinition rules into the compiler's behavior. It does not restate FR-151's
axis table; it states the checker's exhaustiveness, boundedness and refusal
contract for applying it.

## Inputs

- The effective view [FR-081](FR-081-preserve-model-correspondence-and-declaration-identity.md)
  produces, and each effective declaration's declared `supertypes`, `subsets`
  and `redefines` edges.
- Field value types and typed multiplicities; operation parameter types,
  multiplicities, result types and declared effect frames (`modifies`,
  `creates`, `deletes`).
- Established postcondition facts available for a narrowing field
  redefinition's refinement obligation.
- `ModelNormalizationLimitsV1`, and the expression checker's
  `TypeEnvironmentLimits`.

## Outputs

For each checked redefinition or subsetting relation: an admitted conformance
result, or a `Refused` outcome carrying every failing axis (member kind, axis
name and typed cause), or a typed incomplete result naming the limit setting,
configured bound and attempted count. For the expression checker's
type-environment admission, a reached ceiling is a stage failure,
`StageFailure::Limit(LimitExceeded)`. A configured storage-bound denial is a
typed stop carrying the storage owner's setting, byte bound and needed amount.
A physical allocator failure remains a distinct typed resource refusal with
the upstream request amount and unit, as specified below.

## Behavior

### Conformance is closed-graph reachability, not a display match

The model checker SHALL decide that a type `S` conforms to a type `T` exactly
when `S` and `T` are the same effective type or a chain of declared
`supertypes` edges reaches `T` from `S`, walked over the admitted domain
package's own declared edges only. It SHALL NOT treat two declarations that
share a display name, and are not the same effective declaration, as
conforming.

### Every independent axis is checked, and every failure is reported

For a redefining field, the model checker SHALL check the value-type axis,
the multiplicity axis and the refinement-obligation axis independently. For a
redefining operation, it SHALL check arity, each parameter's type and
multiplicity, the result type and multiplicity, and effect-frame inclusion
independently. It SHALL collect every failing axis of the member under check into
one `Refused` outcome rather than returning after the first failing axis.

### Unequal arity carves out the parameter axes

Arity is checked first. When a redefining operation's parameter count does
not equal the redefined operation's, the model checker SHALL refuse with a
type-mismatch cause naming the arity difference and SHALL NOT check any
per-parameter type or multiplicity axis for that pair — there is no
parameter-by-position correspondence to check across an unequal parameter
list. The result-type, result-multiplicity and effect axes remain
independent of arity and are still checked and reported on their own. This
is filament-specification [FR-151](ix://agent-ix/filament-specification/FR-151)'s
arity row ("equal parameter count; when unequal, no parameter axis is
checked"), which this exhaustiveness requirement's own "every independent
axis is checked" rule above does not override.

### Subsetting and redefinition targets must exist and must not cycle

If a subsetting or redefining member names a feature that is not declared on
a supertype the owner conforms to, the model checker SHALL refuse it with a
redefinition-target cause naming the missing target. If the declared
`supertypes` edges of the admitted package contain a cycle, the model checker
SHALL refuse specialization for every declaration on the cycle with a
specialization-cycle cause, and SHALL derive no conformance edge across the
cycle.

A cycle is identified by the set of its supertype edges, so two directed
cycles over the same nodes with different edges are two cycles. A declaration
is refused once per cycle it lies on, at its own declaration: a declaration on
two cycles is refused twice, once listing each. A cycle is reported at the
first extension, in deterministic edge traversal order, that closes it; a
later extension that closes a cycle with the same edge set is checked and not
reported again. The refusals follow cycle detection order and, within one
cycle, declaration-key order. Each refusal's typed cause carries the
declaration it is raised at and the cycle's type declaration keys in path
order, rotated to start at the least key.

### The refinement obligation admits no partial pass

A narrowing field redefinition written by an exposed operation SHALL be
admitted only when an established postcondition fact of that operation proves
the narrowing; absent that fact, the model checker SHALL refuse it with an
unproved-refinement cause naming the missing obligation kind. The model
checker SHALL NOT discharge that writer's obligation on the strength of the
field's declared shape alone. When no exposed operation writes the field,
no writer refinement obligation arises.

The field-domain obligation is decided over exact integers. The redefined
field's declared scalar bounds and a postcondition's comparison literal are
exact integers in `i128::MIN..=i128::MAX`, the ceiling FR-091 fixes for
every integer bound and literal, and the checker SHALL NOT narrow either to
a smaller width. A scalar domain whose bounds exceed `i64`, such as
`[0, 18446744073709551615]`, and a literal above `i64::MAX` take part in
the obligation like any other.

### Presence and multiplicity are separate narrowing axes

The model checker SHALL read a field's optionality from its declared
`presence` ([FR-056](FR-056-admit-domain-package-model-declarations.md);
FSpec `model-complete.md` Presence row) and never from its multiplicity.
A field redefinition whose redefined field is `optional` and whose
redefining field is `required` narrows presence, and SHALL engage FSpec
FR-151's `field-presence` obligation whatever the two multiplicities are.
A redefinition whose two fields declare the same presence engages no
obligation through presence. Its multiplicity axis engages the obligation
FR-151 gives a narrowed multiplicity, judged from the two declared bounds
alone. An upper bound of `1` does not make a field optional for this
check.

### Ancestor and conformance walks are bounded

The model checker SHALL count every `supertypes` edge an ancestor-chain or
conformance walk follows against the caller's `ancestor_steps` edge bound,
carried in `ModelNormalizationLimitsV1` (and, for population admission, in
`PopulationAdmissionLimitsV1`), before following the edge. `ancestor_steps`
counts the edges one walk follows, so under multiple supertypes it counts
the walk's closure, never a chain depth; each walk starts a fresh count.
Each walk runs over an explicit stack, not native recursion. The limit has a
published default of 16777216 edges (NFR-012) and no ceiling: the caller
raises or lowers it, and the value is used as given. If the next edge would
exceed the bound, the model checker SHALL stop with typed `Incomplete` naming
`ancestor_steps`, its setting, configured bound and needed edge count
(ADR-030 D-1), and SHALL NOT report a conformance or non-conformance verdict
for that walk. The common stop is `stage_limit_exceeded`/`edge-count-exceeded`
with `setting`, `bound` and `needed` (the first count over the bound), and no
`Locus` for an admitted package walk (FR-096). The setting is
`model.ancestor_steps` during model normalization and
`admission.ancestor_steps` during population admission, including a model walk
re-run by observation admission.

The expression checker's type-environment admission uses the separate
`environment.ancestor_steps` edge bound (FR-255). If a type's ancestor closure
would follow more edges than this bound, it returns the same common typed edge
stop. Attribute flattening is reported as a discrete flattened-slot count;
`environment.work_units` counts one flattened-slot visit per effective type;
retained type-environment storage is bounded by the checker storage owner.
These counts and storage limits are stage-local. They are bounded independently
and do not share a scalar usage budget.

### The expression checker decides the same relation over the same edges

The expression checker's type environment SHALL admit a package's object
types with the same declared `supertypes` edges the model walks, and SHALL
give the same verdict the model gives at evaluation:

- A supertype naming no admitted object type, and a `supertypes` cycle, SHALL
  refuse the environment.
- Admission SHALL use the `environment.ancestor_steps` edge bound. An object
  type whose ancestor
  closure would follow more `supertypes` edges than the limit SHALL refuse
  the environment with a stage limit (`LimitExceeded`, limit kind edge
  count) naming the limit. Check time is the stricter side: it counts each
  type's full closure, while an evaluation walk from that type follows at
  most those edges and may stop early, so every conformance question the
  checker answers, evaluation completes with the same answer.
- Admission SHALL report the discrete count of flattened attribute slots,
  counting each exposed slot once per effective type. Storage needed for the
  flattened view is bounded by the checker storage owner. The admission
  algorithm SHALL grow in proportion to the flattened-slot count.
- Each object type's attributes SHALL be flattened once, at admission: its
  own fields and every ancestor's. A field another field of the set
  redefines SHALL be hidden, and its redefiner SHALL take its one storage
  slot. When several redefinitions of one field reach a type, only the one
  whose owner is more derived than every other SHALL stay exposed; if none
  is, the environment SHALL refuse with a redefinition-conflict cause. A
  field with an inherited field's name that does not redefine it SHALL
  refuse as a duplicate member, and a `redefines` naming no field of a
  proper ancestor SHALL refuse with a redefinition-target cause. The
  exposed field SHALL narrow every field it stands for: required wherever
  one of them is, and admitting only values that field's type admits. A
  reference field of type `Reference<T>` SHALL, under
  `filament.model.complete/v1`, admit a redefining field of type `Reference<S>`
  exactly when `S` conforms to `T` in the closed FR-151 effective view:
  `S` is `T` or a proper subtype of `T`. This covariance SHALL preserve the
  reference's qualified identity and SHALL NOT admit an implicit downcast.
  Reverse or unrelated target types SHALL refuse `ill_typed`/`variance-result`.
  Covariance SHALL NOT discharge a writer's refinement obligation: narrowing
  an object-typed domain written by an exposed operation still requires an
  established postcondition fact and SHALL refuse
  `undefined_expression`/`unproved-refinement` with obligation `no-proof-form`
  when no FR-146 fact form expresses that narrowing.
- `deref(r).f` SHALL resolve `f` in `r`'s static type's flattened set, and
  SHALL read the one slot of the referenced object's own type that stands
  for that field.

### Shared-registry storage failure retains its measured request and unit

When shared type-environment admission reports an allocator denial under
[FSV FR-108](ix://agent-ix/filament-semantic-value/FR-108), the expression
checker SHALL stop with `StageFailure::Refused` carrying a typed registry
allocation cause, catalog `resource_exhausted`/`allocation-failed`.
This is an admission resource refusal, in category refusal; it produces no
type environment or checked package. Its calling stage is S3 expression
checking, including a caller that invokes this admission while reconstructing
a checked package. Re-reporting by a caller SHALL retain the originating
admission stage and the typed payload.

The registry allocation payload SHALL identify type-environment storage and
carry exactly one `requested` field, rendered as `<unit>:<amount>`:

| Unit | Meaning of `requested` |
| --- | --- |
| `bytes` | The byte amount passed to the failed reservation, in unpadded base-10. |
| `additional-elements` | The additional element count passed to the failed collection reservation, not its length or final capacity, in unpadded base-10. |

FSL SHALL preserve the amount and unit observed at the upstream production
reservation boundary without inferring bytes from a count, multiplying by a
guessed element size, or substituting a configured budget. This payload has
no configured bound or setting. An allocation failure in this admission
SHALL NOT become `StageFailure::Limit`, malformed
input, an ill-typed declaration, a Boolean `false`, cancellation, or an
`InternalFault` or kernel checked-invariant cause.

When upstream instead reports reservation-size arithmetic or representation
overflow, FSL SHALL preserve that distinct typed capacity/size resource
failure as `resource_exhausted`/`reservation-size-overflow`, preserving the
upstream `StorageRequest` amount and native unit. It SHALL NOT report
`allocation-failed` or claim a measured allocator-denied request for that
case. This requirement does not require converting native reservation counts
to bytes.

The registry's resource-failure causes and payloads are:

| Code | Cause | Payload |
| --- | --- | --- |
| `resource_exhausted` | `allocation-failed` | Exactly `requested`: the native unit and upstream amount as `<unit>:<amount>` (`bytes` or `additional-elements`, then unpadded base-10 amount). |
| `resource_exhausted` | `reservation-size-overflow` | `upstream`: the exact upstream `StorageRequest` amount and unit rendered as `<unit>:<amount>`; `<unit>` is `bytes` or `additional-elements`, and `<amount>` is unpadded base-10. Preserve the capacity/size arithmetic or representation overflow reason. |

When either storage failure stops admission, FSL SHALL expose no admitted
descriptor prefix, registry index, member key join, type environment, or
checked package from that attempt. FSL SHALL run no evaluator stage before this
denial. Admission retains no partial record state. Retrying identical
declarations after removing the denial SHALL give the same complete admitted
environment and member links as a fresh successful attempt.

The `TypeEnvironmentLimits` denials above SHALL use the common stop record
with limit kind, configured bound, needed count and setting. FSV owns the
fallible storage design and reservation measurement;
FSL owns this consumer mapping. Canonical reader/encoder allocation at the
calling sites of [FR-259](FR-259-encode-identities-and-read-json-through-filament-canonical-at-any-depth.md)
continues to carry requested **bytes** under its own typed cause, with no
bound or setting. A registry request, even when measured in bytes, SHALL NOT
be presented as canonical `IdentityRefusal::Allocation`.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-082-AC-1 | Given a redefining operation whose parameter type, result multiplicity and effect frame each independently violate their axis, the checker's `Refused` outcome names all three failing axes with their own typed cause, not only the first one checked. | Test (TC-218) |
| FR-082-AC-2 | Given a member redefinition naming a target absent from any supertype the owner conforms to, and separately a declared `supertypes` cycle, each is refused with its own named cause (redefinition-target, specialization-cycle) and no conformance edge is derived across the cycle. | Test (TC-219) |
| FR-082-AC-3 | Given a conformance walk that follows `n` `supertypes` edges, the checker with `ancestor_steps` at `n − 1` stops with the common typed edge-limit record naming `ancestor_steps`, bound `n − 1` and attempted count `n`, and reports neither conformance nor non-conformance for that walk; at `n` it gives the conformance verdict. A 10,000-long chain's conformance walk completes on a thread with a 512 KiB stack at the default `ancestor_steps`, and no outcome names a depth. | Test (TC-220) |
| FR-082-AC-4 | Given a narrowing field redefinition with no established postcondition fact proving the narrowing, the checker refuses unproved-refinement; given the same redefinition with the obligation established, the checker admits it. | Test (TC-221) |
| FR-082-AC-5 | Given a redefining operation whose parameter count differs from the redefined operation's, the checker's `Refused` outcome names exactly the arity failure with a type-mismatch cause and checks no per-parameter type or multiplicity axis for that pair; the result-type, result-multiplicity and effect axes are still independently checked and reported when they also fail. | Test (TC-239) |
| FR-082-AC-6 | Given one set of object types and `supertypes` edges, the expression checker's type environment is never less strict than the model's evaluation-time walk: a supertype naming no admitted type and a `supertypes` cycle refuse at both; a chain whose environment closure fits `environment.ancestor_steps` admits with the same answer to every conformance question; a chain one edge past it refuses at check time with the common typed edge-limit record, as the model's walk over it stops at evaluation naming `ancestor_steps`. Anything check time admits, evaluation completes. | Test (TC-219, TC-220) |
| FR-082-AC-7 | Given a linear type chain, the environment reports the exact flattened-slot count: each effective type has one slot for every exposed field in its lineage. A checker storage owner whose byte bound cannot retain the flattened view returns a typed storage stop naming its setting, bound and needed amount and exposes no partial environment. | Test (TC-220) |
| FR-082-AC-8 | Given a field `f` declared `optional` with multiplicity `[1, 1]`, redefined by a field declared `required` with multiplicity `[1, 1]` and written by an exposed operation whose postcondition establishes no presence fact, the checker refuses `unproved-refinement` with obligation `field-presence`; with `present(self.f)` established it admits the redefinition. Given `f` and its redefinition both declared `required` with multiplicity `[0, 1]`, or both `optional` with multiplicity `[1, 1]`, written by the same operation with no established fact, the checker admits the redefinition and engages no obligation. | Test (TC-896) |
| FR-082-AC-9 | Given a domain package whose scalar type `Wide` is bound to `[0, 18446744073709551615]` (its bounds written as decimal strings, FR-056), a field `f: Wide` redefined by a field of scalar type `Narrow` bound to `[0, 9223372036854775808]`, and an exposed operation writing `f` whose stated postcondition is `self.f <= 9223372036854775808`, the checker admits the redefinition; with the postcondition `self.f <= 9223372036854775809` it refuses `unproved-refinement` with obligation `field-domain`. | Test (TC-911) |
| FR-082-AC-10 | With valid declarations and sufficient configured limits, an isolated allocator seam denies a real production reservation during shared registry, index or traversal construction. S3 returns `StageFailure::Refused` with `resource_exhausted`/`allocation-failed` and exactly one `requested` field containing the upstream native unit and amount as `<unit>:<amount>` (`bytes` or `additional-elements`, then unpadded base-10), with no bound or setting. The consumer neither returns false nor reports a limit, malformed/type refusal, cancellation or fault. | Test |
| FR-082-AC-11 | A production reservation-size arithmetic or representation overflow reaches FSL as `resource_exhausted`/`reservation-size-overflow`, preserving the upstream amount and native unit, never `allocation-failed` or a fabricated measured allocator-denied request. A genuine allocator denial with representable request remains the AC-10 case. | Test |
| FR-082-AC-12 | Denial after earlier descriptors or member links have been staged exposes no admitted prefix, index, key join, environment or checked package; evaluation invocation count and evaluator-stage usage are both zero. Removing the denial and retrying identical declarations gives the same complete environment and member links as fresh admission. | Test |
| FR-082-AC-13 | For the same valid declaration fixture with allocation enabled, an `environment.ancestor_steps` bound of N−1 stops at the needed edge count N and the bound N admits. A checker storage refusal reports the upstream byte request and leaves no partial type environment. Malformed input, cancellation, FR-259's 4096-byte canonical allocation control and released checked-invariant causes retain their existing classifications and payloads. | Test |
| FR-082-AC-15 | Types `A` (`supertypes: [B, C]`), `B` (`supertypes: [A]`) and `C` (`supertypes: [A]`) are refused as four `invalid_model_binding`/`specialization-cycle` refusals: `A` and `B` each listing `[A, B]`, then `A` and `C` each listing `[A, C]`, so `A` is refused once per cycle. Types `A` (`supertypes: [C]`), `B` (`supertypes: [C]`), `C` (`supertypes: [D]`) and `D` (`supertypes: [B]`) are refused as three refusals, at `B`, `C` and `D`, each listing `[B, C, D]`; `A` only leads into the cycle and is neither refused nor listed. Types `A` and `B` of two-node cycle `A -> B -> A` are refused at `A`, then at `B`, each listing `[A, B]`. | Test (TC-1020) |
| FR-082-AC-16 | Under `filament.model.complete/v1`, given `S` a proper subtype of `T`, a field of type `Reference<T>` redefined by `Reference<S>` with identical multiplicity and presence and no outstanding writer refinement obligation passes the value-type axis and preserves qualified reference identity. A reverse or unrelated target type refuses `ill_typed`/`variance-result` and admits no implicit downcast. If an exposed operation writes the narrowed object-typed domain and no FR-146 fact form expresses the narrowing, the checker refuses `undefined_expression`/`unproved-refinement` with obligation `no-proof-form`. | Test |
| FR-082-AC-17 | The model conformance stage runs inside the checker, after source resolution, structural assembly and clause checking and before dispatch linking. A source or clause refusal is reported without running this stage. Each lineage check uses its explicit ancestor-edge bound and common limit record; a stopped walk withholds the conformance verdict. A redefinition whose target is reached through several direct supertypes is judged along each of them, and one failing lineage refuses the axis. | Test |

## Dependencies

- **Upstream:** [FR-081](FR-081-preserve-model-correspondence-and-declaration-identity.md)
  supplies the effective declarations this requirement checks;
  filament-specification FR-151 owns the normative variance-axis table and
  AD-006 owns the model-view decision to keep conformance edges, subsetting
  and redefinition in the checked model view.
- **Downstream:** [FR-083](FR-083-resolve-unique-most-specific-dispatch.md)
  uses this requirement's conformance relation to decide dispatch
  applicability and dominance.
- [FSV FR-108](ix://agent-ix/filament-semantic-value/FR-108) owns shared
  admission storage and its native reservation failure units (IR-713).
  [TC-914](../test-cases/TC-914-registry-allocation-preserves-native-units.md)
  specifies the FSL consumer checks for AC-10 through AC-13 after upstream
  delivery. It does not qualify an unpublished carrier or replace the
  upstream storage tests.
- This requirement's behavior touches the same compiler surface as
  [FR-068](FR-068-split-expression-checking-into-check-stage.md), which
  declares a bounded, temporary `model` → `check` import edge confined to
  exactly the names FR-068-AC-9 and FR-068-CON-5 list. This requirement does
  not alter, widen or contradict that edge; it specifies conformance and
  redefinition behavior only.

## References

- Linear QSL-254 (AC-8: presence and multiplicity are separate narrowing axes).
- Linear QSL-642 (AC-9: the field-domain obligation over exact integers up to i128).
- Linear QSL-678 (AC-10 through AC-13: shared-registry storage failures).
