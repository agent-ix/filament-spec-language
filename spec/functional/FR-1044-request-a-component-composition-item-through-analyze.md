---
id: FR-1044
title: "Request a component composition item through analyze"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-530
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-620
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-621
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-507
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-281
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-285
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-630
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-635
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-290
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-850
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-622
    type: references
  - target: ix://agent-ix/filament-specification/FR-348
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-491
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-492
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-290
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-489
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-176
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1051
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-1052
    type: references
---
# FR-1044: Request a component composition item through analyze

## Description

A `native-analyze/1` item that names a checked `compose` declaration SHALL
select that declaration's composition, through the `items` shape FR-620 reads
for every other claim, and FSL SHALL settle the composition and each of its
item-backed premise slots in the same request. FSL adds no verb and no request
member. FSL SHALL settle an `assume-guarantee` composition with its native
composition backend, after the composition's premise items and from their
records in the same request, by FSpec FR-176 rule AG-1 and FSpec FR-489
"Settlement". A composition under `protocol-refinement`,
`refinement-transfer` or `interface` that no registered composition-capable
provider can discharge settles `unsupported`, naming the `composition`
capability, exit 21 (FSpec FR-348-AC-4); FSL never settles such a composition
`proved` itself. A registered provider's answer is admitted only as FSpec
FR-331 states: its `proved` stands only over the request's own proved
component guarantees, and its `refuted` only as a declared interface mismatch
FSL recomputes from the declaration.

### Decisions

- **The selection is the existing item.** FSpec FR-491 "Derived item and
  slots" derives, for a `compose` declaration under any of the four rules, one
  FSpec FR-331 `composition` request item when the declaration is selected by
  name, and FR-530 compiles, emits and reads it
  (`RequestWriter::declaration_items`). A source request selects it as a
  refinement is selected (FR-630): `claim` the declaration's name, `kind`
  `composition`. This is chosen over a new verb or request family, which would restate FR-620's name lookup, kind admission,
  negotiation and outcome rules.
- **The family is `protocol`, under every rule.** FSpec FR-290's claim-form rows
  give a composition under `protocol-refinement`, `refinement-transfer` and
  `interface`, and an `assume-guarantee` declaration selected by name as an
  item of an analyze request, the kind `composition` and the family `protocol`.
  FR-507 states the same rows and reads the family from the claim's
  `correspondence`/`component_composition` node. An item of any other kind on
  such a claim is inapplicable by FR-507's rule.
- **An `assume-guarantee` selection is settled by the native composition
  backend.** It is the same FR-331 `composition` item as under the other
  rules, written with its `premises` and `assumptions`, and FSL settles it
  with the in-process composition backend `fsl-composition` that
  `Engines::fsl()` registers, after every premise item of its group has
  settled, reading those items' own records and no record from another run.
  The backend is not a negotiation candidate for any other rule, and the item
  is never sent to an external provider, whether or not one advertises
  `composition`. It applies FSpec FR-176 rule AG-1, the same rule FR-530's
  planner applies to an FSpec FR-492 request holding the same premise
  records, and gives the same label, cause, certification, counterexample or
  mismatch, and discharge record. The FR-621 record of a native composition
  item carries no FSpec FR-243 settlement basis member; its witness is the
  discharge record or the counterexample. It
  holds no fixed-point algorithm: every cycle is `unsupported` (FSpec FR-176
  "Cycles on the analyze route"). The other three rules keep the routed
  provider path: FSL adds no protocol-refinement, refinement-transfer or
  interface algorithm and no generic provider API, and until a registered
  backend advertises `composition` they settle `unsupported` naming
  `composition`.
- **The premises are derived; a caller may only restate their keys.** The
  slots are FSpec FR-491's, in its order. FSpec FR-520 keeps `premises` a
  caller item member, because it names slot keys and never a proof or a
  result: a proof or result is never external to FSL (FSpec FR-489). So FR-620
  is unchanged, and for a composition item only, FSL accepts a `premises`
  member that is the derived slot list exactly and refuses any other. The keys
  a result writes in `premises` hold the node ids of each `component-guarantee`
  slot as index segments of the graph of that slot's component package (FSpec
  FR-322 "Scope"); FSL resolves a restated key there before the comparison. The
  member of every other kind keeps its existing admission, a `realizability`
  item's `premises` groups (FR-571) included. A caller's item has no
  `assumptions` member: FR-620 closes the item, so a caller's `assumptions` is
  an unknown member.
- **The assumptions are request identity, derived beside the premises.** FSL
  writes the FSpec FR-331 `assumptions` member of every composition item it
  writes, beside `premises` and from the declaration alone (FSpec FR-491
  "Assumption binding"): one array per `component-guarantee` entry of
  `premises`, in `premises` order, each strictly ascending and holding the
  `premises` indices of the peer `component-guarantee` entries that
  guarantee's `rely` and `depends` members name, and empty when it assumes none.
  Under `protocol-refinement`, `refinement-transfer` and `interface` every array
  is empty. An `H` that no declared `guarantee` names contributes no index. FSL
  is the writer of that member and derives it from the declaration only; no
  public source item carries one (a caller's `assumptions` is an unknown member).
  The refusal of a wire `assumptions` that is not the derived array (a wrong
  length, an out-of-range, wrong-role or self index, an array not strictly
  ascending, or one that adds, drops or moves a peer index) belongs to the
  provider and reader that hold the FR-331 request (FSpec FR-331-AC-64), not to
  an FSL admission function. Two composition items equal except in a valid
  `assumptions` are different requests.
- **A premise item is its slot's item, not the clause requested alone.** A
  `component-guarantee` slot's item is `G` over `C`'s subject checked under
  exactly the assumptions of that slot's entry of the composition's
  `assumptions` (FSpec FR-491 "Derived item and slots"), and the assumption set
  is part of its slot key. FSL's typed slot key is the item's request identity
  plus that set (FSpec FR-492 "Request"). The item `declaration_items` writes
  for the slot is an ordinary `temporal-satisfaction` item: it has no
  assumptions member and FSL adds none, because FSpec FR-491 puts the set on
  the composition item and on the slot key only. So the `request` member of one
  guarantee under two assumption sets MAY be equal, and the two items are told
  apart by the typed key. FR-1083 governs assumption-aware engine checks. A
  proof under fewer assumptions is valid under more: its `proved` record fills
  the slot when its exact used set is a subset of the slot's assumption set,
  and the discharge record names that used set (FSpec FR-176 "Filling a
  slot by weakening"). Only a `proved` record fills a component-guarantee
  slot as a discharge. A `refuted` record is not a discharge; it can settle
  the composition only through FR-176's real-counterexample test, with an
  assumed check also meeting FR-1083's exact-context replay requirement.
  An `inconclusive` or other non-proved record never fills a slot.
- **The composition names its premises by slot key.** FSpec FR-331 `premises`
  holds `{role, key}` per slot and no result. A routed composition item holds
  the slots of FSpec FR-331's five roles (`component-guarantee`, `rely`,
  `liveness-dependency`, `fairness`, `environment`), which are FSpec FR-489's
  four premise lists and the component guarantees. FSpec FR-491 derives no
  `fixed-point` slot and FSL writes none (see the cycle rule below). FSL
  settles every premise item before it writes the composition item's outcome,
  and it never copies a premise result into the composition.
- **A declared interface mismatch refutes; a premise that did not prove does
  not.** FSpec FR-492 "Interface mismatch" decides a mismatch from the
  declaration alone, in one reason-major order: first every `absent` mismatch
  (a `rely` or `liveness-dependency` slot naming a peer `D::H` with no
  `component-guarantee` slot over `D`'s subject at `H`'s clause), over those
  slots in ascending slot order, and only when there is none every `weaker`
  mismatch (the peer's declared guarantee is conditional on a fairness
  constraint the composition supplies nothing that implies, FSpec FR-380
  "Fairness implication") in the same order. The first mismatch found settles
  the item, so an `absent` slot is reported although a lower slot is `weaker`.
  A provider's `refuted` answer for a composition item carries the FSpec FR-331
  `interface-mismatch` counterexample `{type, component, interface, premise,
  reason}`: `component` the peer's name, `interface` the node of the peer
  guarantee's clause, `premise` the `premises` index of the entry that needs it
  and `reason` `absent` or `weaker`. FSL admits that witness only when it
  equals the first mismatch FSL recomputes from the checked declaration, by the
  recomputation FR-530-AC-9 states for the planner entry. Under the three
  routed rules FSL decides nothing it was not asked: with no registered
  provider the item is still `unsupported`, and the recomputation only admits
  or refuses a provider's answer. Under `assume-guarantee` the native backend
  makes the same decision itself, after the cycle and scope answers and
  before it reads any premise record. A premise whose declared interface exists and is not weaker, whose own
  item did not settle `proved`, is never a mismatch.

### Native assume-guarantee settlement

The native composition backend decides, in this order, and the first answer
settles the item:

1. **Cycle.** A declaration whose dependency graph holds a cycle settles
   `unsupported`, form `fixed-point`, as Outputs gives, whatever composition
   profile it selects.
2. **Scope.** A declared guarantee whose item is not a `temporal-satisfaction`
   formula item under the infinite-trace profile, an edge whose ends are not
   one shared subject, and an edge whose bounded peer has another extent
   record settle `unsupported` with FSpec FR-176 "Scope"'s diagnostic,
   `reason` `item-kind`, `subject` or `extent`. `item-kind` also covers an edge
   that would join two profiles: one of its ends is such a guarantee, whose
   slot comes first. FSL decides one shared subject from
   the model packages each subject reads, the effective precondition and
   postcondition of each operation, and the content digests of the exact
   snapshot and universe bytes the operation's document provision holds, never
   from the native subject key `{initial_states, proof_bounds, universes}`
   alone.
3. **Interface mismatch.** FSpec FR-492 "Interface mismatch", reason-major,
   from the declaration alone; the `weaker` test reads the conclusion fairness
   (`supplies` and environment scheduling constraints) under FSpec FR-176
   "Fairness", so a `weak` `each` constraint never implies a `weak` `whole`
   one.
4. **Real refutation.** A `component-guarantee` premise item settled
   `refuted` whose counterexample replays on the shared subject, holds no
   closure stutter step, and is a safety violation or a lasso that satisfies
   every conclusion-fairness constraint settles the composition `refuted`,
   the lowest such slot supplying the counterexample (FSpec FR-176 "Failed
   component check").
5. **Premises.** Otherwise the first slot, in slot order, whose outcome is not
   `proved` or `supplied` decides: `unsupported` and `incomplete` keep their
   cause, and every other outcome, a `refuted` premise item whose
   counterexample is not real included, settles `inconclusive`,
   `premise-unproved` naming that slot with its `result`. When every slot is
   `proved` or `supplied`, the composition is `proved`.

A `proved` composition carries certification `uncertified`, or `trusted` when a
deciding premise is `trusted`: FSL has no independent checker that re-derives
the composition's discharge record from the packages (FR-1051), so the
backend's own fold never yields `certified`. Under a certified-proof
requirement it settles `inconclusive`, `proof-not-certified` (FR-1052). An
environment record is an assumption: it neither raises nor lowers the
composition's certification (FSpec FR-489 "Certification of the
composition"). The item states beside its verdict that the verdict holds only
under the environment records it used: its FR-621 `conditional_on` member
names each with the content digest of its canonical RFC 8785 bytes.

**The discharge record.** The composition item's FR-621 record carries the
FSpec FR-489 premise discharge record as the item's `discharge` member, in the
FSpec FR-492 `discharge` shape: `rule`, `run` (the content digest of the
analyze request's canonical RFC 8785 bytes), `order`, `fairness` (the
conclusion fairness), `environment` (`{name, digest}` per environment record
used), and per slot its `discharges` entry, a
  `component-guarantee` entry with `assumptions`, `assumptions_used` (the exact
  context of the proved premise item), `premise` (`request_index` and the typed slot key
of the premise item in this document), `documents` (the snapshot and universe
content digests) and `certificate` (the content digest of the premise item's
certificate bytes, or `null`), and a `rely` or `liveness-dependency` entry with
`by.slot`, the peer's own `component-guarantee` slot. The FSpec FR-331 result
entry has no member for this record, and FSL adds none: the record travels
beside the terminal record in the outcome document, never inside it. The
member is written on every native composition item settled at step 4 or 5,
whatever its label (`proved`, `refuted`, `inconclusive`, `unsupported` or
`incomplete`), and is absent on a cycle, scope or interface-mismatch answer
and on every routed item.

## Inputs

- A `native-analyze/1` request over a program that declares one or more
  `compose S rule R { ... }` (FSpec FR-491) with the component packages it
  imports.
- An `items` entry `{"claim": "S", "kind": "composition"}`, `S` the
  declaration's name. `kind` is required: the `protocol` family admits several
  kinds, so FR-620's `absent-kind` rule applies. The entry carries `required`,
  `backend` and `options` as any item does. It MAY carry `premises` and then
  only as Behavior states: the derived slot list, never a proof or result.

## Outputs

Each selected composition writes, in this order and only for the composition
it selects:

1. The FR-621 item at the entry's `request_index`.
2. Its premise items, after the caller's items and after FSpec FR-368's
   derived items, grouped per selected composition in the order of the
   caller's entries and, within a group, in FSpec FR-491 slot order: one item
   per `component-guarantee` slot. A `rely`, `liveness-dependency`, `fairness`
   or `environment` slot is not item-backed and writes no item. FSL writes no
   `fixed-point` item.

A premise item with the same request identity and the same assumption context
as another derived item is written once, at its first position, and shared.
The typed assumption context is part of the premise item's identity: two
`component-guarantee` slots whose keys differ in `assumptions` share an item
only when the proved item's used set is a subset of both slots' declared sets,
as FR-176 "Filling a slot by weakening" permits. For an `assume-guarantee`
item, FSL preserves the derived peer assumptions and requests an assumption-
aware check when an empty-set proof is unavailable (FR-1083). Other composition
rules use the empty set. A caller's own entry is never merged with a derived
item, and the same name listed twice writes two composition items, at two
indices, over one shared set of premise items.

- The composition item under `protocol-refinement`, `refinement-transfer` or
  `interface` has the `request` member `ClaimItem::request_item_wire` writes,
  its `premises` the derived slot list and its `assumptions` the derived array
  beside it, empty `candidates` when no backend advertises `composition`, and
  then a record `unsupported`, `settled_by` `disposition`, no `backend`, no
  counterexample, settled at negotiation (FR-621 `S6b`), with diagnostic
  `unsupported_projection`/`unsupported-requested-capability` naming kind
  `composition`.
- The composition item under `assume-guarantee` has the same `request` member,
  `premises` and `assumptions`, no `candidates` member, and is settled by the
  native composition backend after its premise items: `settled_by` `result`,
  `backend` `fsl-composition`. A `proved` record carries certification
  `uncertified` (or `trusted` when a deciding premise is), no proof `basis`
  member (its witness is the discharge record), stage `S6c`, and the
  `discharge` member. A real refutation
  has the record `refuted`, the deciding premise item's checked counterexample
  as its `counterexample` entry, `replay` naming that component guarantee's
  clause with `reproduced` `true`, stage `S8`, no `mismatch`, and the
  `discharge` member. An `inconclusive` record carries cause
  `premise-unproved{premise, result}` and the `discharge` member, stage
  `S6c`. A scope answer is a record `unsupported`, `settled_by`
  `disposition`, no `backend`, stage `S4`, with FSpec FR-176 "Scope"'s
  diagnostic, and derives no premise item.
- Every composition item carries FR-622's `axes`, the cycle answer and a
  scope answer included (`unavailable`, `null`, `null`, `unavailable`). A
  natively settled composition states the FSpec FR-489 basis of its label as
  `axes.settlement`, the `basis` FR-530's planner writes for the same premise
  records: `decisive-witness` when `proved` (FR-622 "Composition items").
- The composition item of a declaration whose dependency graph holds a cycle,
  under any of the four rules, is settled before any premise is read and
  before any request is written: no `request` member and no `candidates`, no
  negotiation, `claim_name` the declaration's name, record `unsupported`,
  no proof `basis` member (FSpec FR-243's `unavailable` settlement basis is not a
  member of a terminal record), `settled_by` `disposition`, no `backend`, stage `S4`
  (FR-621, an item settled by a disposition before any engine ran), diagnostic
  `unsupported_projection`/`unsupported-requested-capability` whose `detail`
  names the kind `composition`, the form `fixed-point` and the cycle's
  guarantees in edge order (FSpec FR-489 "Cycles"). It derives no premise item.
- A composition item settled `refuted` by an interface mismatch, admitted from
  a registered provider or decided by the native backend, has the record
  `refuted` with no proof `basis` member, the typed `interface-mismatch`
  witness as its `counterexample` entry built, not replayed (FR-621 `S7`), no
  `replay` member, no certification and no conclusion; its premise items keep
  their own records, in slot order.
- Each premise item carries its own record, extent, trust basis and
  certification (FR-530-AC-6), and is run by the engine that takes its clause.
  A routed composition inherits none of them: a `proved` premise does not make
  it `proved`, and a `refuted` one does not make it `refuted`. A native
  composition reads them only as "Native assume-guarantee settlement" states.
- The document's category and exit code are FR-285's multi-item code, the most
  severe present in the order 30, 20, 21, 22, 10, 11, 0.

## Behavior

- When an entry names a checked `compose` declaration under any rule, FSL SHALL
  resolve it by FR-620's name lookup and build the item `declaration_items`
  writes for it, whose `premises` are the derived slot list and whose
  `assumptions` are the derived array.
- When a composition under `protocol-refinement`, `refinement-transfer` or
  `interface` has no registered backend that advertises `composition`,
  FSL SHALL settle the item `unsupported` naming the capability, never
  `proved`, `refuted` or `inconclusive`.
- When an `assume-guarantee` composition is selected, FSL SHALL settle it with
  the native composition backend after every premise item of its group has
  settled, by "Native assume-guarantee settlement", and SHALL NOT send it to
  a registered external provider.
- When a premise item's slot has a non-empty assumption set, FSL MAY fill it
  with a `proved` item whose exact used set is a subset of the slot's declared
  assumptions. When no such proof is available, FR-1083 governs the
  assumption-aware check; an engine that cannot check that exact context SHALL
  not return a proof for the slot.
- When an entry names a name no declaration resolves, FSL SHALL settle that
  item `invalid-request` with `invalid_capability`/`unknown-claim` naming the
  name, and the request's other items still run.
- When an entry's `kind` does not apply to its claim, whether the claim is not
  a composition (`kind` `composition`) or is one (another `kind`), FSL SHALL
  settle that item `invalid-request` with FR-507's `inapplicable-kind` and its
  payload `request_index`, `capability` and `family`: `protocol` for a
  composition claim of any rule, the claim's own family otherwise.
- When an entry names a composition with no `kind`, FSL SHALL settle that item
  by FR-620's `absent-kind`.
- If a `kind` `composition` item carries a `premises` member that is not an
  array of closed objects `{role, key}`, `role` one of FSpec FR-331's five
  roles, then FSL SHALL refuse the whole request at the request stage with
  `invalid-request`, exit 20, naming the member's RFC 6901 pointer
  (`/items/<i>/premises`, or `/items/<i>/premises/<j>` and its member), running
  no item, as FR-620 does for any mistyped member. A `premises` member of an
  item of another `kind` keeps its existing admission.
- When a `kind` `composition` item carries a well-formed `premises` that
  parsed equals the derived slot list, FSL SHALL treat the item as one with no
  `premises`. Two lists are equal when they have the same length, and at each
  position the same `role` and the same `key` as parsed JSON values, so the
  order of an object's members is not significant and the order of the list
  is.
- If a `kind` `composition` item carries a well-formed `premises` that is not
  equal to the derived slot list (a slot removed, added, reordered, relabelled
  or with another key), then FSL SHALL settle that item, after name and kind
  admission and the cycle answer, `invalid-request` at stage `S4` with
  `invalid_runtime_input`/`invalid-value` at `/items/<i>/premises` (at
  `/items/<i>/premises/<j>/key` for a `component-guarantee` key whose subject
  identity carries another package than slot `<j>`'s component, with or
  without an index segment, and `malformed_wire`, with no cause, at the `node`
  member of an index segment the component's graph does not hold, FSpec FR-322
  "Scope"), as FSpec
  FR-492-AC-2 refuses a slot list that differs from the derived one, deriving
  no premise item for it, and the request's other items still run. The
  comparison is made after the declaration is checked, because the derived
  list does not exist before. An item naming an unknown name or a name that is
  not a composition keeps its code from the bullets above, derives no premise
  item and compares no `premises`.
- When a checked declaration's dependency graph (FSpec FR-491) holds a cycle,
  FSL SHALL settle the composition item `unsupported`, as Outputs gives, under
  every one of the four rules and whether or not a provider is registered,
  before it reads any premise, runs the planner or a provider, or writes a
  request to a provider, so that no supplied result, discharge entry or
  provider answer can make it `proved`. The cycle answer comes before any
  interface-mismatch decision. FSL SHALL derive no `fixed-point` slot or item;
  a selected composition profile does not apply on this route (FSpec FR-176
  "Cycles on the analyze route"). A declaration that is not well
  formed keeps its own located refusal (FSpec FR-491 "Static checks"), distinct
  from this answer, and the unit's other items are unaffected.
- When a component-guarantee premise does not settle `proved`, FSL SHALL
  return that premise's own record and SHALL NOT settle the composition
  `proved`; under `assume-guarantee` a `refuted` premise settles the
  composition `refuted` only when its counterexample is real, and
  `inconclusive`, `premise-unproved` with `result` `refuted` otherwise.
- When a request has no `items` member, FSL SHALL add the checked compose
  declarations to FR-620's default items, one `composition` item each in
  source order, with their premise items after FSpec FR-368's derived items,
  as FR-620's default rule gives every claim of the program. An
  `assume-guarantee` declaration is not a default item: FSpec FR-491 selects
  it by name only.
- When a `package` request (FR-850) selects the same unit's checked package,
  FSL SHALL settle the same items, records and exit code as the source request.

### Registered provider

- When a registered backend advertises `composition`, FSL SHALL negotiate the
  routed item of `protocol-refinement`, `refinement-transfer` or `interface`
  to it (FSpec FR-348-AC-3), and never an `assume-guarantee` item, and send it, through the
  external provider request (`Engine::external`, FR-635), the item with its
  derived `premises` slot keys, its derived `assumptions` and its `options`. The
  `options` are negotiated as for any provider item: FR-967 for a named backend,
  FR-243 and FR-635 against the candidates' manifests otherwise. FSL sends no
  premise result and no component proof with it, and adds no provider API,
  verb or grammar. FSL settles the provider's verdict as for any external
  provider, with these causes: `unknown` is `inconclusive` `solver-inconclusive`
  (FSpec FR-331); `proved` carries the certification FSL assigns the provider's
  origin (FR-635: `trusted` for a plugin, `uncertified` for a linked provider),
  never one the provider states, and is subject to the guard below; and
  `refuted` is admitted only as a declared interface mismatch, below.
- **Producer-only guard.** FSL SHALL apply FSpec FR-331's `core-guard cause`
  to every `proved` composition answer that carries `premises`, whether or not
  its request holds the component items. FSL decides from its own records of the
  same request, never from the provider: it reads each `component-guarantee`
  entry `k` by the request index of the item whose typed slot key was given, and
  a held item matches the entry only when its request identity and the derived
  `k`th `assumptions` array both equal the entry's, never by its claim node
  alone, so a guarantee equal on the wire but checked under other peer
  guarantees never discharges this one. When every entry is held and settled
  `proved`, the answer stands. Otherwise FSL SHALL replace it with
  `inconclusive`, cause `provider-answer-unconfirmed` and `premise` the
  `premises` index of the first `component-guarantee` entry, in `premises` order,
  whose matching item the request does not hold or does not settle `proved`
  (by an engine, by disposition before any engine ran, or not at all, and
  including a request that holds no component items), with no certification.
  The cause is not `replay-refused` and not `premise-unproved`. A composition
  with no `component-guarantee` entry has no premise to name, so the guard
  confirms nothing and the provider's `proved` is not replaced. FSL runs no
  composition algorithm of its own and adds no proof.
- **Provider-supplied causes.** FSL SHALL NOT let a provider, linked or plugin,
  supply `provider-answer-unconfirmed`: a result entry that carries it, on a
  `composition` item or any other, is refused `invalid_result`/`unknown-cause`
  at `/cause/type`, by the same reader that refuses `premise-unproved` and
  `transfer-not-preserving` from a provider.
- **Interface mismatch.** When a provider settles a composition item
  `refuted` with an `interface-mismatch` counterexample, FSL SHALL recompute the
  first mismatch from the checked declaration in FSpec FR-492's reason-major
  order. FSL SHALL settle the item `refuted`, with no proof `basis` member, as
  Outputs gives, only when the witness equals that mismatch in `component`,
  `interface`, `premise` and `reason`. The recomputation is the one
  FR-530-AC-9 states for the planner entry, so a `weaker` witness at slot 3 is
  not accepted when an `absent` mismatch exists at slot 4.
- **Malformed witness.** A linked provider's `interface-mismatch` is the closed
  type `InterfaceMismatch`, so a member missing, an extra member or a `reason`
  other than `absent` or `weaker` cannot be constructed there, and FSL has no
  reader refusal for it. A plugin provider's malformed `interface-mismatch` is
  the producer's FSpec FR-331 schema obligation (FSpec FR-331-AC-66), refused by
  the existing plugin-result readers. FSL SHALL NOT settle such a witness by its
  own cause.
- **Assignment counterexample.** When a provider settles a composition item
  `refuted` with an assignment counterexample, FSL SHALL keep the existing
  non-replayable handling of FR-290 "Replay context": `inconclusive`
  `replay-refused` with the code `unknown_required_feature`.
- **Well-formed witness that differs.** When a provider's `interface-mismatch`
  is closed and well formed but differs from FSL's recomputation, in any of
  `component`, `interface`, `premise` or `reason`, or answers a declaration that
  holds no mismatch, FSL SHALL refuse the entry as a reader refusal
  `invalid_result`/`invalid-value` at `/counterexample` (FSpec FR-331-AC-63), and
  SHALL NOT settle the item `refuted`. This refusal is distinct from the
  malformed-witness bullet and from the assignment path.

### Current system behavior

- **An item naming a composition over a `package` handoff.** Over a
  `package` handoff (FR-850), a request whose `items` name a composition
  declaration is refused whole at the request stage: category
  `unsupported`, `unsupported_construct`/`not-yet-implemented` naming the
  composition-owning-work-permission family (`items[<i>] composition owning
  execution is pending missing native before-work permission`), exit 21, no
  item. In a package that declares a composition, an item whose name stays
  unresolved after ordinary claim, declaration and model-alias resolution is
  refused the same way naming the `unnamed-claim` family, and is never settled
  `unknown-claim`. A name an ordinary row carries resolves as usual. A request
  with no `items` is not refused: its default items settle as AC-10 states.
- **Native budget of the `package` route.** The `package` route reads a
  selected composition's admitted facts, and the component package views its
  premise items run over, under the handoff's native-join budget (FR-531). The
  views are the ones the handoff's own join authenticated, so no component is
  joined again. The source route reads the checked declaration and charges no
  native-join budget for it. When a charge is denied, the `package` request is
  refused whole with `stage_limit_exceeded`, naming `i2.native_join_storage`
  for the denied storage charge, exit 22, no item. The source
  request over the same unit still writes its items, so the two routes differ
  only by this typed refusal.
- **Text mode.** Text rendering of the outcome belongs to the external driver.
  No test in this repository exercises it, and this requirement does not
  weaken the text half of the fixture.

## Acceptance Criteria

The fixture. The domain package `test/counter` is FR-620's Counter fixture
(field `value: Int[0, 3]`, operation `inc`), and a request's default subject
is that package with FR-620's one initialization snapshot `start` holding
counter `a` at 0, which is the initial state every clause below is checked
from. Two checked component packages each select `test/counter` as `M`:
`test/part-a` declares
`temporal Bounded using t0 over (c: M::Counter) clock "model-steps" on origin { always holds(c.value <= 3) }`
and `test/part-b` declares the same clause named `Capped`. Their subject
identities differ, being their own package's and `M`'s. The unit
`test/system` imports them as `A` and `B`, selects `test/counter` as `M`,
declares the clause `Local` (`always holds(c.value <= 3)`, family
`temporal-trace`), and declares, each over
`component PA from A using M; component PB from B using M; guarantee PA::Bounded; guarantee PB::Capped;`:
`Sys` under `interface`; `SysPR` and `SysRT` under `protocol-refinement` and
`refinement-transfer`; `SysAG` under `assume-guarantee`; `SysRely`, `Sys`
with `rely PB::Capped on PA::Bounded;`; `SysAGRely`, `SysAG` with the same
`rely`; `SysCycle`, `Sys` with that and `rely PA::Bounded on PB::Capped;`, and
`SysCyclePR`, `SysCycleRT` and `SysCycleAG` the same body under
`protocol-refinement`, `refinement-transfer` and `assume-guarantee`; and
`SysAbsent`, over the same components with only `guarantee PB::Capped;` and
`rely PB::Capped on PA::Bounded;`, under `assume-guarantee` (`PA::Bounded` is no
declared guarantee, so the peer interface is absent); `SysAbsentIf`, the same
body under `interface`; and `SysCycleAGP`, `SysCycleAG` with `using P`, `P` a
header alias selecting `filament.composition.guarantee-powerset/v1`. Three more
component packages each select `test/counter` as `M`: `test/part-c` declares
`Capped` as `test/part-b` does and adds a `pre` clause `c.value < 3` to
`M::Counter::inc`, which binds only the subjects of `test/part-c`'s own
clauses, so `PC::Capped`'s subject has another effective contract than
`PA::Bounded`'s; `test/part-w` declares
`temporal Window using w0 over (c: M::Counter) clock "model-steps" on origin { always[0,4] holds(c.value <= 3) }`,
`w0` selecting `filament.temporal.event-position.false-extension/v1`; and
`test/part-g` declares
`temporal Grows using t0 over (c: M::Counter) clock "model-steps" on origin { eventually holds(c.value = 3) }`
with no fairness. The unit `test/system-scope` imports `test/part-a` as `A`,
`test/part-c` as `C`, `test/part-w` as `W` and `test/part-g` as `G`, selects
`test/counter` as `M`, declares the clause `Local`, and declares under
`assume-guarantee`: `SysAGSubj`, over `component PA from A using M; component PC from C using M;`
with `guarantee PA::Bounded; guarantee PC::Capped; rely PC::Capped on PA::Bounded;`;
`SysAGWindow`, over `PA` and `component PW from W using M;` with
`guarantee PA::Bounded; guarantee PW::Window;`; and `SysAGLive`, over `PA` and
`component PG from G using M;` with `guarantee PA::Bounded; guarantee PG::Grows;`.
No other unit imports `test/part-c`, `test/part-w` or `test/part-g`. The unit `test/system-default` imports the same packages, selects `test/counter`
as `M`, declares no `pre` or `post` clause on `M::Counter::inc`, the clause
`Local`, then `Sys`. Every request runs through `fsl analyze`, machine and text mode.
A provider fixture is a recording provider registered with `Engine::external`
that advertises `composition`, keeps each request it receives and answers the
verdict the criterion names.

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1044-AC-1 | Over `test/system`, the item `{"claim": "Sys", "kind": "composition"}` writes the composition at `request_index` 0 with a `request` member whose `premises` are the two component-guarantee slot keys (the derived slot list), whose `assumptions` is `[[], []]` and empty `candidates`, and a record `unsupported`, `settled_by` `disposition`, no `backend`, diagnostic `unsupported_projection`/`unsupported-requested-capability` naming `composition`; it writes two premise items, `Bounded` at index 1 and `Capped` at index 2, each `proved` by EN-1; the document exits 21 and the composition is not `proved`. | Test |
| FR-1044-AC-2 | `SysPR` and `SysRT` write the composition as AC-1 does, each with a `request` member of family `protocol`, empty `candidates` and a record `unsupported` by `disposition` naming `composition` at negotiation, with premise items `Bounded`, `Capped` at indices 1 and 2, and exit 21. `SysAG` writes its composition at index 0 with a `request` member of family `protocol` whose `assumptions` is `[[], []]`, and premise items `Bounded` and `Capped` at indices 1 and 2, each `proved` by EN-1; its record is `proved`, `settled_by` `result`, `backend` `fsl-composition`, certification `uncertified`, stage `S6c`, with a `discharge` member, settled after both premise items; the document exits 0. | Test (TC-3307) |
| FR-1044-AC-3 | The items `{"claim": "Sys", "kind": "composition"}`, `{"claim": "Missing", "kind": "composition"}`, `{"claim": "Local", "kind": "composition"}`, `{"claim": "Sys", "kind": "temporal-satisfaction"}`, `{"claim": "Sys"}` and `{"claim": "SysAG", "kind": "temporal-satisfaction"}` settle, in order: `unsupported`; `invalid-request` `invalid_capability`/`unknown-claim` naming `Missing`; `invalid-request` `inapplicable-kind` with payload `request_index` 2, `capability` `composition`, `family` `temporal-trace`; `invalid-request` `inapplicable-kind` with `request_index` 3, `capability` `temporal-satisfaction`, `family` `protocol`; `invalid-request` `absent-kind`; `invalid-request` `inapplicable-kind` with `request_index` 5, `capability` `temporal-satisfaction` and `family` `protocol`; the document exits 20. | Test |
| FR-1044-AC-4 | Over `test/system`: (a) `{"claim": "Sys", "kind": "composition", "premises": P}`, `P` AC-1's `request.premises` with the members of each object written in reverse order, writes AC-1's items, records and exit; the same with `SysAG` and `P` its derived slot list (the same two keys) writes AC-2's items, records and exit. (b) With `P` having the `Capped` slot removed, the two slots swapped, or the second slot's `role` relabelled `rely`, and the same three variants over `SysAG`, each followed by the item `{"claim": "Local"}`, the composition item settles `invalid-request` at stage `S4` with `invalid_runtime_input`/`invalid-value` at `/items/0/premises` (the swapped list at `/items/0/premises/0/key`, its first key carrying the other component's package), no premise item is written, `Local` is `proved`, and the document exits 20. (c) `"premises": {}`, `"premises": [1]` and `"premises": [{"role": "nope", "key": {}}]` each refuse the whole request at the request stage, `invalid-request`, exit 20, naming `/items/0/premises`, `/items/0/premises/0` and `/items/0/premises/0/role`, and write no item. (d) `{"claim": "Missing", "kind": "composition", "premises": []}` settles `unknown-claim` and `{"claim": "Local", "kind": "composition", "premises": []}` settles `inapplicable-kind`, each per item with no premise item. (e) A FR-571 `realizability` item carrying `premises` `{"role_knowledge": [], "environment": []}` is not refused for `premises` and settles as FR-571 gives it. (f) An `assumptions` member on a caller's `Sys` or `SysAG` item refuses the whole request at the request stage as an unknown member, exit 20, naming `/items/0/assumptions`, and writes no item. | Test |
| FR-1044-AC-5 | `SysRely` (`interface`) selected as in AC-1 derives no assumption set: it writes `Bounded` at index 1 and `Capped` at index 2 each `proved` by EN-1, its `request` member's `assumptions` is `[[], []]`, no item is written for the `rely` slot, the composition is `unsupported` naming `composition`, exit 21. `SysAGRely` selected the same way writes `Bounded` at index 1 and `Capped` at index 2, each run under the empty assumption set and `proved` by EN-1, no item for the `rely` slot, and the composition's `request.assumptions` `[[], [0]]`; the composition is `proved`, `backend` `fsl-composition`, certification `uncertified`, and its `discharge` names, for slot 1, `assumptions` `[0]` and `assumptions_used` `[]`, and for the `rely` slot 2 `by.slot` 0; the document exits 0. | Test (TC-3307) |
| FR-1044-AC-6 | Over `test/system`, each of `SysCycle`, `SysCyclePR`, `SysCycleRT` and `SysCycleAG` writes one item and no premise item: no `request` member and no `candidates`, `claim_name` the declaration's name, a record `unsupported` with no proof `basis` member (FSpec FR-243's `unavailable` settlement basis is not a member of a terminal record), `settled_by` `disposition`, no `backend`, stage `S4`, diagnostic `unsupported_projection`/`unsupported-requested-capability` whose `detail` names kind `composition`, form `fixed-point` and `PB::Capped` and `PA::Bounded` in edge order; exit 21. This holds with no provider registered and with a provider fixture registered that answers `proved`: the provider fixture receives no request, no component item runs and no premise item is written, and the unit's other items settle unchanged. A cycle declaration with a `rely` of a component on itself still refuses `invalid_model_binding`/`malformed-declaration`, exit 20, distinct from this answer. | Test |
| FR-1044-AC-7 | **Withdrawn (QSL-2739).** The criterion selected a lattice-declaring profile for a unit; FSpec FR-489 defines no way a profile declares the lattice, FSpec withdrew its matching criterion, and no source unit can select one. AC-6 holds for every cycle under all four rules; no replacement. | Withdrawn |
| FR-1044-AC-8 | The items `Sys` twice (`kind` `composition`) write two composition items at indices 0 and 1 and the `Bounded` and `Capped` items once, at indices 2 and 3. With `SysAGRely` as a third entry, the compositions are at 0, 1 and 2 and `Bounded` and `Capped` at 3 and 4, shared by all three, with no further premise item: `SysAGRely`'s `Capped` slot (`assumptions` `[0]`) is filled by item 4 with `assumptions_used` `[]`, and `SysAGRely` settles `proved` as AC-5 states. | Test (TC-3307) |
| FR-1044-AC-9 | With `test/part-b`'s `Capped` replaced by `always holds(c.value <= 2)`, `Sys` writes `Capped` `refuted` with a counterexample ending in `value = 3` and `Bounded` `proved`, each keeping its own extent and certification, and the composition `unsupported` and not `refuted`; the document exits 21. Over the same unit, `SysAG` settles `refuted` by the native backend with `Capped`'s counterexample as its `counterexample` entry, `replay` naming `Capped` with `reproduced` `true`, stage `S8`, no `mismatch` and a `discharge` member, because the counterexample is a reachable state of the shared subject with no closure stutter step; that document exits 10. | Test (TC-3307) |
| FR-1044-AC-10 | Over `test/system-default`, a request with no `items` writes `Local` at index 0, `Sys` at 1, the subject's derived deadlock-freedom item at 2 (FR-620-AC-5), then the premise items `Bounded` at 3 and `Capped` at 4, and exits 21; over the unit's `package` handoff (FR-850) it writes the same items, records and exit code. | Test |
| FR-1044-AC-11 | With the provider fixture registered, `Sys` and `SysRely` each reach it as one `composition` item of family `protocol` through `Engine::external` with the derived `premises` and `assumptions` (`[[], []]` each), no premise result and no component proof; the existing provider options, limits and negotiation are unchanged. `SysAG` and `SysAGRely` never reach it: the fixture receives no request for them, and they settle by the native backend as AC-2 and AC-5 state. Their `request` members, equal except that `SysAGRely`'s `assumptions` is `[[], [0]]`, are different requests (FSpec FR-331-AC-64). A public source item carrying `assumptions` is refused as in AC-4(f). | Test (TC-3307) |
| FR-1044-AC-12 | With the provider fixture answering `proved` for `Sys`, when `Bounded` and `Capped` are held and `proved` the composition is `proved`, certified as the provider's origin gives (`trusted` plugin, `uncertified` linked); with AC-9's refuted `Capped` it settles `inconclusive`, cause `provider-answer-unconfirmed` with `premise` 1, no certification, and not `replay-refused` or `premise-unproved`. At the guard seam, an answer over a request that holds no component item, and over a held item with the same clause node and other identity members or another assumption array, settles `provider-answer-unconfirmed` naming the first entry; a `proved` answer for a composition with no `component-guarantee` entry stands. | Test (TC-3307) |
| FR-1044-AC-13 | A linked provider and a plugin provider fixture each answering `inconclusive` with cause `provider-answer-unconfirmed` for a composition item, and for an item of another kind, are refused `invalid_result`/`unknown-cause` at `/cause/type`, as is a cause `premise-unproved` or `transfer-not-preserving`; the settled item is the refusal and never the supplied cause. | Test |
| FR-1044-AC-14 | With the provider fixture answering `refuted` with an `interface-mismatch` witness for `SysAbsentIf` that names component `PA`, `PA::Bounded`'s clause node as `interface`, `premise` the `premises` index of the `rely` entry (1) and `reason` `absent`, the composition settles `refuted` with no proof `basis` member, with the witness as its `counterexample` entry, no `replay` member, no certification, no conclusion, category `violation` and exit 10, and its premise items keep their own records in slot order. A linked witness is the closed `InterfaceMismatch` type, so a malformed one is unconstructible and has no FSL reader refusal; a plugin witness with a member missing, an extra member or a `reason` other than `absent` or `weaker` is the producer's FSpec FR-331 schema obligation, refused by the existing plugin-result readers. A `refuted` composition answer carrying an assignment counterexample settles `inconclusive` `replay-refused` `unknown_required_feature`. At the recomputation seam, with a `weaker` mismatch at slot 3 and an `absent` one at slot 4, the slot-4 witness is accepted, and a well-formed slot-3 `weaker` witness is refused `invalid_result`/`invalid-value` at `/counterexample`; the complete slot list stays in slot order. A well-formed witness changed in `component`, `interface`, `premise` or `reason`, and one answered for `Sys` (no mismatch in its declaration), are each refused the same way. With the provider fixture answering `proved` for `Sys` over AC-9's refuted `Capped` (a declared interface that is present and not weaker, whose premise did not prove), the composition is `provider-answer-unconfirmed` and never `refuted`; with no provider registered `SysAbsentIf` is `unsupported` naming `composition`. `SysAbsent` (`assume-guarantee`), with or without the provider fixture, is settled by the native backend `refuted` with the same `absent` witness built at stage `S7`, and the fixture receives no request for it. | Test (TC-3307) |
| FR-1044-AC-15 | Over `test/system`, a `premises` restated as AC-1 writes it resolves each `component-guarantee` key in the graph of its slot's component package (FSpec FR-322 "Scope"). The key's `assumptions` member, a slot-key member beside `component_package` and never a member of `temporal.subject` (FSpec FR-492 "Request", FSpec FR-492-AC-18, FSpec FR-331), is the strictly ascending peer `component-guarantee` slot indices derived from that declaration (FR-530-AC-10, FSpec FR-491 "Assumption binding"), empty where it assumes none, on both writing and reading; indices are not node identities or semantic-graph indices. A restatement with a non-integer, negative, duplicate, reordered, out-of-range or different-owner slot, or with `assumptions`, `component_package` or any other unknown member under `temporal.subject`, is refused and writes no premise item. With the first slot's `claim` node index segment replaced by `{"node": 100000}` the item settles `invalid-request` with `malformed_wire`, no `cause` member, at `/items/0/premises/0/key/claim/node/path/<s>/node`; with that key's subject identity naming another package, with or without an index segment, it settles `invalid_runtime_input`/`invalid-value` at `/items/0/premises/0/key`, before any range check; with a component package that has no graph the item reports the typed cause (the emit limit as the limit cause) and not `invalid-value`. FSpec FR-322-AC-520's `NI-25`, `NI-26`, `NI-27` and `NI-28` vectors over `positive-dependency-call.json` and `positive-dependency-library.json` hold for the resolution FSL uses on both the writing and the reading side; `NI-29` is the contract-ir package reader's. | Test (TC-3155) |
| FR-1044-AC-16 | For a package analyze request selecting a component composition, each root and premise-component owning type environment is built through the package's existing world path. Their construction uses the caller's native storage allowance and checks cancellation. A denied native storage charge retains the original bound and needed amount and refuses with `stage_limit_exceeded` (`i2.native_join_storage`, exit 22) and no item. Source-route composition behavior and package requests without a composition are unchanged. | Test (TC-3220) |
| FR-1044-AC-17 | Over `test/system-scope`, `SysAGSubj` settles `unsupported` by disposition at stage `S4`, no `backend`, diagnostic `unsupported_projection`/`unsupported-requested-capability` whose `detail` names kind `composition`, form `assume-guarantee`, the edge `PC::Capped` to `PA::Bounded` and `reason` `subject`, and writes no premise item for it, although both components select `test/counter` and their native subject keys (`initial_states`, `proof_bounds`, `universes`) are equal; `SysAGWindow` settles the same way with `reason` `item-kind` naming `PW::Window`; each document exits 21. | Test (TC-3307) |
| FR-1044-AC-18 | The `proved` `SysAGRely` item of AC-5 carries a `discharge` member with `rule` `assume-guarantee`, `run.digest` equal to `sha256:` plus the 64 lowercase hexadecimal digits of the SHA-256 digest of the analyze request's canonical RFC 8785 bytes, `order` `[0, 1]`, `fairness` `[]`, `environment` `[]`, and per component entry `assumptions`, `assumptions_used`, `premise` (the premise item's `request_index` in this document and its typed slot key), `documents` exactly `[{"reference": R, "digest": D}]`, `R` the reference of `start` as the request spells it and `D` the digest of `start`'s bytes (one entry, since the default subject's universe is `start` itself), and `certificate` (the digest of the EN-1 certificate bytes, or `null` when the premise item carries none); it carries no `conditional_on`, and its `record` member carries no discharge record. With the certified-proof requirement (FR-1052) the same item settles `inconclusive`, `proof-not-certified{certification: uncertified}`. | Test (TC-3307) |
| FR-1044-AC-19 | For each of `SysAG`, `SysAGRely`, `SysAbsent`, AC-9's `SysAG` and `SysAGLive`, the native composition item's label, cause, certification, mismatch or counterexample, and discharge record other than `run`, `by.guarantee` and each component entry's `certificate` equal those FR-530's planner gives the FSpec FR-492 request holding the same premise records, documents and declaration. `certificate` is left out because an FSpec FR-492 premise result carries no certificate bytes, so the planner's entry is `null`, while the native entry is the digest of the premise item's certificate as the run writes it. `SysAGLive` settles `refuted` with `Grows`'s counterexample as its `counterexample` entry and `replay` naming `Grows`: `M::Counter::inc` sets `value` to any `Level`, so EN-1 refutes `PG::Grows` by a lasso that repeats `inc` at `value = 0`, which has no closure stutter step and, with no conclusion fairness, misses none, so it is real; that document exits 10. The premise item of an `assume-guarantee` slot runs its clause as declared, without `stutter_closure`, so EN-1 never returns a closure-stutter lasso for one; that such a lasso is not real, and leaves the composition `inconclusive` `premise-unproved` with `result` `refuted`, is FR-530-AC-21's, at the planner entry. | Test (TC-3307) |
| FR-1044-AC-20 | `SysCycleAGP` settles as AC-6 states for `SysCycleAG`, with the profile selected and held: no premise item, no provider request and `unsupported`, form `fixed-point`, both guarantees in edge order; exit 21. | Test (TC-3307) |

## Dependencies

- FR-530 (compile, emit and read the composition declaration and its derived
  item and slots); FR-620 and FR-621 (the analyze request, item resolution,
  default items and outcome document); FR-507 (the family and the
  `inapplicable-kind` rule; its rows for a composition are added with this
  requirement); FR-630 (the precedent for selecting a declaration by name);
  FR-850 (the package route); FR-281 and FR-285 (negotiation and exit codes).
- FR-635 (the registered external provider route a routed composition item reaches); FR-1051 (no checker re-derives a composition's discharge record, so it stays `uncertified`); FR-1052 (the certified-proof requirement); FR-621 (the item's `discharge` member); FR-290 (non-replayable items, for an assignment counterexample).
- FSpec FR-348 (the routed composition obligation and its interface-mismatch
  refutation), FSpec FR-491 (the declaration, derived item, slots, assumption
  binding and cycles), FSpec FR-492 (the slot key and the reason-major
  interface-mismatch order, the `discharge` record shape; its planner settlement
  is FR-530's), FSpec FR-176 (rule AG-1, its scope, shared subject, weakening,
  fairness and real-counterexample test, and cycles on the analyze route),
  FSpec FR-489 (the premise rule, the settlement table and the cycle answer), FSpec FR-290 (the
  family) and FSpec FR-331 (the `composition` item with `premises` and
  `assumptions`, the `interface-mismatch` counterexample and the
  `provider-answer-unconfirmed` core-guard cause).
