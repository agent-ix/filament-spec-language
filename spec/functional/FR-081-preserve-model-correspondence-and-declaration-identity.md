---
id: FR-081
title: "Preserve immutable model correspondence and original/effective declaration identity"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-012
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-056
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: references
  - target: ix://agent-ix/filament-specification/FR-150
    type: depends_on
  - target: ix://agent-ix/filament-specification/AD-006
    type: depends_on
  - target: ix://agent-ix/filament-specification/interface_004
    type: references
---
# FR-081: Preserve immutable model correspondence and original/effective declaration identity

## Description

When the model binder normalizes the original declarations
[FR-056](FR-056-admit-domain-package-model-declarations.md) admits from one
domain package, it SHALL derive one immutable correspondence between each
original declaration and the effective declarations, where selected rules
derive them. Every original
declaration key SHALL survive unchanged in that correspondence. Every derived
declaration SHALL carry a structural identity key built only from the
correspondence's own parts. No identity, key or ordering the binder
produces SHALL depend on a display name, a registration order or any state
held outside the one `DomainPackage` value and limits the caller supplies.

This requirement is FSL's own binding of filament-specification
[FR-150](ix://agent-ix/filament-specification/FR-150) ("Preserve original and
effective model declarations") and [AD-006](ix://agent-ix/filament-specification/AD-006)'s
model-view decisions into the compiler's actual types and behavior; FR-150
states the normative rule, this requirement states FSL's binder contract for
it.

## Inputs

- The original declarations [FR-056](FR-056-admit-domain-package-model-declarations.md)
  builds, each keyed by `(domain package identity, IR node identity)`.
- The declared `supertypes`, `subsets` and `redefines` edges each original
  declaration carries as an inline property (never a second producer record).
- The selected `filament.model.complete/v1` definition and its rule manifest
  `filament.model.complete.rules/v1`.
- The caller's `ModelNormalizationLimitsV1`, including its model-local
  declaration, derivation, ancestor-edge and normalization-visit bounds.

The selection identities above stay as they are: no consumer's selection
changes, so FR-056 and every requirement or test that selects them keep their
text. Only the identity domains `filament.model.effective-declaration/v2`,
`filament.model.effective-view/v2` and `filament.model.object-universe/v2` and the
rule identities `filament.model.normalize.inherit/v2`, `.subset/v2` and
`.redefine/v2` are new. `filament.model.complete/v1`,
`filament.model.complete.rules/v1` and the selection identities of
`complete/v1` stay at `/v1` and are edited in place in filament-specification
to carry them. Model normalization limits are FSL stage limits and do not use
the kernel value-accounting contract.

## Outputs

An immutable original-to-effective view — one `EffectiveId`-keyed entry per
resolved effective declaration, each retaining its original declaration key
and an ordered derivation-fact trail, together with the complete retained
original declaration inventory — or a typed refusal or incomplete
result. A completed view also answers, for any state machine type, its
effective states and effective transitions, and, for any two declared types,
whether one conforms to the other.

## Behavior

### Original identity never moves

The model binder SHALL treat each original declaration's key as filament-specification
[FR-150](ix://agent-ix/filament-specification/FR-150) fixes it: never minted,
renamed or merged, and never carrying an edge the domain package does not
declare. This requirement does not restate FR-150's keying rule; a
supertype, subset or redefine edge exists in the correspondence only when the
admitted declaration itself carries it.

### Effective identity is a structural key over the correspondence, never over display text

The correspondence owner SHALL retain the exact intake inventory and actual
FCD origins, separately from its effective-entry set. Phase-2 qualification
applies only to the kinds selected by FSpec `model-complete.md`; a scalar,
clause or population without a qualify rule remains an original without a
fabricated effective entry or fact. Every effective entry and fact input SHALL
refer to a key from this inventory. Retention introduces no additional
effective-declaration visit and no effective preimage member.

Each effective declaration's identity is the structural pair
`{owner_effective_type, original}` of the `filament.model.effective-declaration/v2`
domain, compared by equality of that pair; no hash of it is computed or
compared. Its derivation facts are carried separately and are not identity
components. The model binder SHALL NOT read a `title`, `displayName` or any
other presentation field when computing an identity, a key, an ordering or a
resolution decision. Two
admitted declarations for which the selected normalization rules derive
effective entries, with equal declared shape but distinct original declaration
keys, SHALL yield distinct effective declarations; the binder SHALL NOT
collapse those derived declarations by an identity-equivalence rule. An
original whose kind has no selected derivation rule remains in the exact
original inventory without acquiring an effective identity from this guarantee.

A variant type is an effective type and each of its cases an effective member of
it, each with one `qualify` fact `[declaration]` and no other (FR-056
"Effective identity of a variant type"). A case's `original` is its case node's
declaration key, so its identity does not depend on the order of the
`variants` list.

### An identity uses its owner and original declaration key

An effective declaration's identity SHALL be the structural pair
`{owner_effective_type, original}` defined by filament-specification FR-150.
`owner_effective_type` is `null` for an effective type and the effective
identity of the owning type for an effective member. `original` is the
original declaration key admitted by FR-056. The identity SHALL NOT include
supertype paths, inheritance facts, subset or redefine facts, or their
expanded paths. It SHALL NOT depend on presentation fields.

The effective declaration's derivation facts SHALL retain its provenance
separately from its identity. An `inherit/v2` fact SHALL carry the effective
identity of exactly one direct parent: for an effective type, a direct
supertype; for an effective member `(T, m)`, the effective member `(P, m)` of
each direct supertype `P` of `T` that has one. The phase-4 subset and redefine
facts SHALL retain the declaration-key inputs and rule that produced them.
No fact SHALL contain an expanded ancestor path. A diamond stores one inherit
fact per direct parent edge.

A derivation fact is `{ordinal, rule, inputs, parent}`. `parent` is `null`, or
`{domain, original}` naming one effective declaration by its domain and
original declaration key, and only an `inherit/v2` fact carries one.

The retained derivation facts are the one-edge facts: one qualify fact for an
effective type and for a member of the type that declares it (an inherited
member has none), one inherit fact per direct parent (carrying that parent's
identity), and the phase-4 subset and redefine facts of the declaration's own and its
redefiners' original declarations, each once. A diamond stores one inherit
fact per direct edge, never one per path. Hidden declarations (a redefined or
losing member) are computed, retained and ordered by key exactly as visible
ones; hiding is not part of any key.

The full path-form derivation, every distinct inheritance path included, is
the deterministic expansion of the retained facts through the parent
identities the view holds. A reader expands it on demand under its own limits;
the binder SHALL NOT encode an expanded path into an identity. The expansion of a
declaration equals the path-form facts in phase, input and rule order, with
multiplicity retained, where a fact's path is as follows. An inherit fact
expands to one fact per distinct path from the declaration's type to the
owner, in ascending-key depth-first order. A redefine fact on `(T, r)` or
`(T, t)` expands to exactly one fact per redefiner `r` reaching `T`, carrying
the least path from `T` to `r`'s owner (the first in that order), whether one
or several paths reach the owner; a subset fact on `(T, s)` expands to one
fact per subsets target, carrying the least path from `T` to `s`'s owner. So
the expansion reproduces the path-form fact array exactly where one path
reaches each owner, and for a diamond it lists every path in the inherit facts
and the least path in the phase-4 facts. The effective view retains these
facts alongside each `{owner_effective_type, original}` identity, so a change
to a parent edge or phase-4 derivation changes the recorded provenance and
view even when the structural declaration identity is unchanged. Distinct
effective declarations in one view SHALL have distinct identities.

The binder SHALL compute every effective identity eagerly, hidden declarations
included, then every universe identity and the complete key-ordered view
identity. A parent link of the wrong kind, or
naming a declaration whose original or owner does not match the fact's inputs,
SHALL be refused by the strict reader. Every published identity vector is
replaced; a `/v1` identity is not an identity of the replacement, and the binder SHALL NOT
add a dual reader, relabelling, compatibility shim or public API alias.
The exact key grammar belongs to
[FR-150](ix://agent-ix/filament-specification/FR-150) and the selected
definition; this requirement does not create a second identity writer.

### Losing redefinitions are retained, not deleted

When two or more declared redefinitions of one member reach the same
effective type and one redefining owner is a proper descendant of every
other, the binder SHALL resolve that descendant's redefinition as effective
and SHALL retain every other reaching redefinition's entry in the
correspondence, marked as not the member a name resolves to. A losing
redefinition's original key, its
derivation facts and its own effective identity SHALL remain readable from
the correspondence for provenance and diagnostics.

### A conflicting redefinition exposes no effective member for either path

When two or more declared redefinitions of one member reach the same
effective type and no single redefining owner is a proper descendant of
every other — the "Losing redefinitions are retained" rule above does not
apply because no descendant exists to resolve the conflict — the binder
SHALL refuse normalization for that member with a derivation-conflict cause
naming the conflicting type, the member and every competing redefiner, and
SHALL expose no effective member for either reaching redefinition, winning or
losing. This is filament-specification [FR-150](ix://agent-ix/filament-specification/FR-150)-AC-5's
"conflicting derivations report both rule paths and expose no chosen
effective member," bound to this compiler's refusal type.

### The completed view exposes a state machine's effective states and transitions, and conformance

A completed view SHALL expose, for each state machine type `T` of its domain
package, `EffectiveView::state_machine(T)`: the effective states and the
effective transitions of `T`, which are the union of `T`'s own with those of
every ancestor (filament-specification FR-208). Each entry
SHALL carry its declaring machine, its original declaration key and its
position in that machine's list. A state entry SHALL also carry its name. A
transition entry SHALL also carry its `from` and `to` state keys, its `trigger`
operation key, its optional `guard` clause key and its emitted event type
keys, exactly as the declaring machine authored them. States are ordered by
the declaring machine's key ascending as UTF-8 bytes, then position; transitions likewise. The
accessor SHALL return nothing for a key that names no state machine type of the
package. A state or transition has no effective identity: they are not members,
so the accessor adds no entry to `declarations()`, no `normalize.inherit` or
`qualify` fact, no preimage member and no byte to any identity, and reading it
adds no normalization visits.

The view SHALL expose `EffectiveView::conforms(S, T)`, true exactly when `S`
conforms to `T` by FR-082's closed-graph reachability over the declared
`supertypes` edges, for any two declared types of the package, and false for
two types that share only a display name. The relation is read from the edges
the view retains; reading it adds no normalization visit and no limit
outcome, because normalization phase 3 already counted every declared
`supertypes` edge against the package's `ancestor_steps` limit when the view
completed, so a read follows only admitted edges.

A package refused or left incomplete has no view, so neither accessor is
reachable for it. Operations, fields and invariant clauses of a state machine
stay effective members in `declarations()` (FR-081-AC-2 and the inherit rule
above).

### Correspondence ordering never depends on IR node order

Replaying normalization over the same `DomainPackage` value with its IR
nodes presented in a different order SHALL produce a byte-identical
original-to-effective view: the same original keys, the same effective
identities and the same correspondence ordering. This is filament-specification
FR-150-AC-4's order-independence guarantee, bound to this compiler's
correspondence type.

### The binder holds no ambient registry

The model binder SHALL be a pure function of the one `DomainPackage` value
and the one limits value its caller supplies. It SHALL hold no static,
thread-local or process-global table of declarations, and no binder run
SHALL observe or be observed by another run's declarations. Given the same
`DomainPackage` and the same limits, every call SHALL produce byte-identical
original keys, effective identities and correspondence ordering, whether the
calls occur in the same process or in independent processes.

### Discrete normalization visits and incomplete results

The binder SHALL count its record and normalization visits against the
corresponding `ModelNormalizationLimitsV1` stage bounds before exposing a
derived fact. A denied count returns the common stop naming the setting,
configured bound and attempted count, and exposes no effective declaration
for the run. These are discrete model-normalization visits; they do not debit
an evaluator budget or use a kernel charge-point type.

Each direct supertype edge SHALL contribute one `normalize.fact` visit and
one `normalize.cycle-check` visit, regardless of how many paths reach its
target; an acyclic package does not count ancestor-path length. Independently,
`ancestor_steps` counts distinct supertype edges. `derivation_facts` counts
retained facts, not path-form facts of their expansion. An effective type's
identity is built in phase 3, before phase 4, because phase 4's visit order
uses it. That identity holds the type's own original key with a null owner;
its direct edges are retained in the `inherit/v2` facts. FSL does not hash
normalization inputs (FSpec FR-150), so `hashed_bytes` would bound nothing
and remains unavailable (FR-620).

In phase 4, count a type's derivation facts as its retained facts, its
qualify fact and one inherit fact per direct supertype. Each redefining member
contributes `m + r` visits to `normalize.redefinition-check`; each
(effective type, redefined member) reached by `c >= 2` redefiners contributes
`Σ (c − 1) × f(o)` visits to `normalize.conflict-check`. These are stage-local
visit counts, replacing the former work-unit accounting contract.

## Constraints

| ID | Constraint | Type | Validation |
| --- | --- | --- | --- |
| FR-081-CON-1 | The model binder SHALL NOT read `title`, `displayName` or any other presentation field of an admitted declaration for any identity, key, ordering or resolution purpose. | Design | Test (TC-216) |
| FR-081-CON-2 | The model binder's public entry point SHALL take the `DomainPackage` and limits as explicit parameters. | Design | Inspection |
| FR-081-CON-3 | The model binder SHALL declare no static, `OnceCell`, `thread_local` or other ambient state carrying declarations between calls. | Design | Inspection |

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-081-AC-1 | Given a domain package admitted by FR-056, every original declaration key the binder's correspondence names is byte-identical to the key FR-056 admitted for it; no key in the correspondence is absent from, or added beyond, the admitted set. | Test (TC-213) |
| FR-081-AC-2 | Two effective declarations derived from distinct original declaration keys are never equal, even when their declared shape (fields, types, multiplicities) is identical; each effective identity differs because its preimage's `original` component differs. | Test (TC-214) |
| FR-081-AC-3 | Given a three-level chain where a base type declares a member and two of its descendants each independently redefine it, so that both redefinitions reach the most specific type's effective member, the more specific (descendant) redefiner's entry is the one a name resolves to, and the less specific redefiner's entry remains present in the correspondence with its own original key, derivation facts and effective identity readable rather than being deleted. | Test (TC-215) |
| FR-081-AC-4 | Given two admitted domain packages that are byte-identical except for a `displayName`/title field on one declaration, every original key, effective identity and correspondence ordering the binder produces is byte-identical between the two runs. | Test (TC-216) |
| FR-081-AC-5 | Given the same `DomainPackage` value and the same limits, two independent binder invocations — including invocations in two separate process runs — produce byte-identical original keys, effective identities and correspondence ordering, with no observable interaction between the runs. | Test (TC-217) |
| FR-081-AC-6 | Given two declared redefinitions of one member reaching the same effective type where neither redefining owner is a proper descendant of the other, normalization refuses derivation-conflict naming both redefiners and their owning types, and the correspondence exposes no effective member for either redefinition — not the winning one FR-081-AC-3's descendant case would pick, because no descendant exists here. | Test (TC-237) |
| FR-081-AC-7 | Given the same `DomainPackage` value with its IR nodes presented in two different orders, normalization from each produces byte-identical original keys, effective identities and correspondence ordering. | Test (TC-238) |
| FR-081-AC-8 | Given two object types, one field, one operation and one scalar admitted by FR-056, the retained original inventory contains exactly their admitted keys and origins. Effective-entry/fact origins are a subset; the scalar with no selected qualify rule creates no qualify fact, effective entry or extra declaration visit. | Test |
| FR-081-AC-9 | Expanding the retained facts of every effective declaration through its parent identities yields the path-form facts of an independent enumeration over the original declarations, in phase, input and rule order with multiplicity, for a chain, a diamond and a hidden redefinition; a link naming a declaration of the wrong kind, owner or original is refused. | Test (TC-1022) |
| FR-081-AC-10 | Given two normalized views that differ by a source declaration key, parent edge or phase-4 derivation fact, each affected structural identity changes only when its `owner_effective_type` or `original` component changes, while the changed parent or phase-4 derivation is retained in the corresponding facts and changes the effective view; no two distinct effective declarations in either view share an identity. | Test (TC-1023) |
| FR-081-AC-11 | **RETIRED (FSL computes no hash).** The closed formulas of this criterion bounded the bytes of every identity, universe and view preimage; FSL computes each structurally without a hash-size limit. | Test (TC-1024), retired |
| FR-081-AC-12 | For a deterministic single-inheritance chain of 10,000 edges (10,001 effective types) run on a thread with a 524,288-byte (512 KiB) stack, normalization at the NFR-012 default limits eagerly computes every effective identity and the complete view with 20,001 retained facts. | Test (TC-1025) |
| FR-081-AC-13 | The FR-081-AC-12 case, run in an isolated process, has a peak resident set of at most 21,474,836,480 bytes and a wall time of at most 30 seconds in the benchmark profile on the reference host Terra, each measured from package input admission through retention of the complete result. | Test (TC-1025) |
| FR-081-AC-16 | Given a variant type with two cases, the effective view holds one effective type and two effective members of it, each derived from the key of its own declaration with one `qualify` fact; permuting the cases changes no effective identity or position. | Test (TC-1003) |
| FR-081-AC-17 | Given K2 plus `ExpressLifecycle` (supertype `OrderLifecycle`, state `Expedited`, one transition `Placed` to `Expedited` triggered by its own operation `expedite`), `state_machine(ExpressLifecycle)` returns states `Expedited` (declared by `ExpressLifecycle`, position 0), followed by `OrderLifecycle`'s `Draft`, `Placed` and `Cancelled` (positions 0, 1, 2), and transitions `ExpressLifecycle` `[0]`, followed by `OrderLifecycle` `[0]`, `[1]`, `[2]`, each with its authored `from`, `to`, `trigger`, `guard` and `emits`; entries are ordered by declaring machine key bytes (`ix://test/orders/ExpressLifecycle` before `ix://test/orders/OrderLifecycle`) and by position within a machine. | Test (TC-1049) |
| FR-081-AC-20 | In the AC-17 view, `state_machine(OrderLifecycle)` returns only `OrderLifecycle`'s own states and transitions, and `state_machine` of an object type or of an absent key returns nothing. | Test (TC-1049) |
| FR-081-AC-21 | In the AC-17 view, `OrderLifecycle` `[0]` carries guard `NotYetPlaced` and emits `OrderPlaced`. | Test (TC-1049) |
| FR-081-AC-18 | In the AC-17 view, `conforms(ExpressLifecycle, OrderLifecycle)` and `conforms(ExpressLifecycle, ExpressLifecycle)` are true; `conforms(OrderLifecycle, ExpressLifecycle)` and `conforms(ExpressLifecycle, Fulfilment)` are false; two types with equal display names and distinct keys do not conform (`ExpressLifecycleCopy` is a state machine of kind `lifecycle` with key `ix://test/orders/ExpressLifecycleCopy`, display name `ExpressLifecycle`, no supertypes, operation `expedite`, state `Expedited` and transition `[0]` `Expedited` to `Expedited`; `conforms` is false for `(ExpressLifecycleCopy, ExpressLifecycle)`, `(ExpressLifecycleCopy, OrderLifecycle)` and `(ExpressLifecycle, ExpressLifecycleCopy)`). `declarations()`, `type_identities()` and the view's identity are byte-identical to those of the same package computed without calling either accessor, and the states and transitions appear in no `declarations()` entry. | Test (TC-1049) |
| FR-081-AC-19 | Giving the AC-17 `ExpressLifecycle` transition the guard `NotYetPlaced` leaves the entries of AC-17 unchanged except that `ExpressLifecycle` `[0]` carries guard `NotYetPlaced`. A package that refuses (a repeated state name, a transition naming another machine's state) has no view and no accessor. | Test (TC-1049) |

## Dependencies

- **Upstream:** [FR-056](FR-056-admit-domain-package-model-declarations.md)
  supplies the original declarations this requirement normalizes;
  filament-specification FR-150 and AD-006 own the normative rule and model-view
  decisions this requirement binds; filament-specification interface_004 (I04)
  is the immutable checked-package boundary the resulting correspondence is
  carried across, as a `correspondence` node.
- **Downstream:** [FR-082](FR-082-resolve-conformance-subsetting-and-redefinition.md),
  [FR-083](FR-083-resolve-unique-most-specific-dispatch.md) and
  [FR-084](FR-084-admit-closed-populations-and-resolve-lookup.md) resolve
  conformance, dispatch and population membership over the correspondence
  this requirement produces.
- [TC-1022](../test-cases/TC-1022-model-identity-links-expand-to-exact-provenance.md),
  [TC-1023](../test-cases/TC-1023-model-identity-chain-is-unique-and-binds-ancestry.md),
  [TC-1024](../test-cases/TC-1024-model-identity-cost-is-linear.md) (retired) and
  [TC-1025](../test-cases/TC-1025-full-size-model-identity-case.md) verify the
  chain-link identity, its uniqueness and its full-size case.
- [ADR-013](../decisions/ADR-013-canonical-type-package-conversion-ownership.md)
  O-03 and O-05 record FSL's ownership of original declaration identity and
  effective declaration identity; this requirement states their behavioral
  contract, not their Rust module placement.
