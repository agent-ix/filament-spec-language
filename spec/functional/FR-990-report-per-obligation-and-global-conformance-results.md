---
id: FR-990
title: "Report per-obligation and global conformance results with an independent closure record"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-024
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-896
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-895
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-636
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-890
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-059
    type: implements
  - target: ix://agent-ix/filament-specification/FR-247
    type: implements
  - target: ix://agent-ix/filament-specification/FR-061
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-433
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-285
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-212
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-428
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1032
    type: depends_on
---
# FR-990: Report per-obligation and global conformance results with an independent closure record

## Description

Every settled `global-conformance` item (FR-896), in either mode and with the
exceptions below, SHALL
carry FSpec FR-059's outputs as three members of its analyze item, beside
the FR-360 label: one result per obligation (`obligations`), the
complete-global-conformance closure record (`closure`), and one global
result (`global`). Over every behaviour, it also carries the projection
results that FR-896 reports beside the verdict (`projections`). The global
result is computed from the other two members, and the closure record is
never computed from the global result or from any per-obligation verdict.

An item over every behaviour that FR-125 "Instancing" settles before any
state is explored (`RequiresBound`, `NoInitialState`,
`conflicting-identity` or `NoInstance`), or that is declined before any
state is explored (FR-896, FR-1033), is decided over no protocol subject,
and SHALL carry none of `obligations`, `closure`, `global`, `projections`
and `counterexample`.

### `obligations`: one result per obligation

`obligations` holds one entry for each obligation FR-895 lists for the
protocol. Each causal edge, observation, channel, bound event node, control
node, window, compensation registration, `requires temporal` clause and
protocol instance has exactly one entry, in the protocol's canonical node
order and then by instance key. Each entry has these members:

| Member | Value |
| --- | --- |
| `obligation` | `{kind, node, instance[, role_instance]}`. `kind` is one of `causal-order`, `enabledness`, `duplicate-effect`, `channel-premise`, `constraint`, `control`, `window`, `compensation`, `requirement` or `closure`. `node` is the protocol node, channel or clause the obligation is about, by its checked identity. `instance` is the protocol instance's FSpec FR-287 runtime key, or absent for an obligation over every instance. `role_instance` is present only on a fan-out member's `control` obligation (below), and is that member's FSpec FR-737 replicated-role `instance` object reference |
| `verdict` | `satisfied`, `violated` or `pending` |
| `cause` | only with `violated`. Over a recording it is FSpec FR-059's cause: `unexpected`, `missing`, `misordered`, `duplicated` or `wrongly-correlated`. Over every behaviour it is `counterexample` |
| `basis` | `observed` over a recording. Over every behaviour it is `explored` for an obligation the model check decided, and `by-construction` for causal order, enabledness and the channel premises, which hold in the protocol system because it steps only enabled steps (FR-896) |
| `witness` | the evidence: over a recording, the indices of the observations that show the violation; over every behaviour, the index of the protocol counterexample (FSpec FR-433) in the item's `counterexample` member. Recording channel-premise, compensation and window obligations SHALL carry this array with every verdict, including `[]` when no observation supplies the judged evidence. A window without an evaluated clock reading carries `[]`, even when its observation exists. |
| `attempt_outcomes` | required on recording compensation entries only, including `[]` when there is no attempt: an array of closed `{observation, outcome}` members retaining each distinct admitted compensation attempt's original observation index and exact FSpec FR-236 label, in witness order. Recovery observations SHALL NOT rewrite these labels. |
| `violations` | on a violated compensation entry only, the ordered, distinct FR-059 compensation ordering or retry violations: `registration-after-commit`, `compensation-before-forward-effect`, `compensation-after-commit`, `retry-bound-exceeded` |
| `awaiting` | on a pending compensation entry that lacks one or more ordering inputs, the nonempty ordered subset: `registration`, `forward-effect`, `compensation-effect`, `commit` |

For recording compensation entries, `violations` is absent when the entry is
violated for another reason, and `awaiting` is absent for every verdict other
than `pending`; a pending entry for which only recovery state is unavailable
also omits `awaiting` (FR-057-AC-4). These members are not admitted on other
obligation kinds.
Each compensation entry retains its exact registration identity and
compensation definition for assessment and ordering, while publishing no
registration key and no `created` member. The registration identity is not an
ordering input beyond FR-990's exact subject and occurrence rules.

### Canonical obligation publication order

For publication of `obligations` in either recording or every-behaviour mode, the writer SHALL retain each result's exact checked assessment subject before rendering its public identity. A checked node compares by its admitted FR322 structural key, resolving operands through its actual owning graph and using the existing structural NodeKey comparison. Graph position, a local facade handle, wire NodeId bytes, a rendered qualified name, JSON object bytes, verdict, cause, basis and witness are not ordering authorities.

A single-node obligation is anchored by its checked subject node; a channel premise by the checked channel node. A communication or compiled edge is anchored by the source endpoint's checked node and retains both exact endpoint subjects. A checked case/branch/member with no emitted node uses the actual containing emitted control node and its admitted FR466 member selector (case/branch label or `then`/`timeout` position). This is checked containment, not text reconstruction. An instance-closure subject without a declaring checked node has no anchor: every anchored subject precedes it. A display string naming the protocol does not manufacture a closure anchor.

Compare lexicographically: primary anchor; protocol-instance key; replicated-role-instance key; typed subject class; exact declaring/member subject key; occurrence key. Compare anchored nodes by FR322, with unanchored closure after all anchored rows. Absent instance/role-instance precedes present; present keys retain their existing FR287/FR212 comparison. This preserves node-first then instance order. It adds no causal meaning.

Typed subject classes compare in this order: communication causal order; compiled-edge causal order; observation enabledness; duplicate effect; channel premise; bound-event constraint; control; window; compensation registration; temporal requirement; closure. These classes are retained owners, not a lexical comparison of public `kind`. Communication and compiled-edge classes both publish `causal-order` and remain distinct. Existing role-participation facts, when carried by an independently owning result form, are anchored by that checked role node and use the closure-fact class; this ordering rule grants no new public kind or result-form admission.

The communication's subject key contains the target checked node/member subject; its occurrence is the numeric `(send observation index, receive observation index)` pair admitted by FR737. A compiled edge's subject key contains source port (`enter` before `exit`), target checked node/member, target port and edge kind. Edge kinds compare as sequence, branch, join, repeat-progress, repeat-back, await-success, await-timeout, await-anchor, message, effect. A node/member subject compares its checked key first and then its admitted selector; FR466 labels compare in that artifact's UTF-8 label order, and `then` precedes `timeout`.

All observation-derived rows retain an explicit occurrence: enabledness uses its observation index; every observed bound-event constraint uses that position; each compensation-attempt window uses its attempt observation position; each observed await-window row uses its observation position. An existing constraint/await-window row emitted because no corresponding observation exists uses `NoObservation`, which precedes an observed numeric position. Static per-declaration/per-activation rows use `Static`, which precedes `NoObservation`; recording compensation registrations retain the minimum observation position across all of their actual defining Effect and CompensationAttempt observations, including revisits in both collection loops, while their original registration identity, group and evidence remain unchanged; no extra row is created by these markers. Within constraints, controls, windows, registrations and requirements, retain the exact declaring key before the occurrence: compensation windows include the actual compensation-template key, and activation requirements use their existing FR479/FR230 identity where applicable. This distinguishes repeated real occurrences without examining their truth, clock values or witness vectors. Behavioral per-declaration rows are static, not fabricated observations.

A recording `duplicate-effect` row names its effect node and instance.
It requires verdict `violated`, cause `duplicated` and exactly two distinct
`witness` indices in FR-895 order. Its occurrence compares by first witness,
then duplicate rank in the causal extension, then duplicate index. This
keeps separate rows for each later effect even when the first witness is
shared. The duplicate observation supplies the deciding trace position.

The writer SHALL sort only the publication projection after the assessment has selected all semantic/global/closure/first-violation/counterexample/replay facts. Retain all rows, including equal-looking communication and compiled-edge results. Equal complete subject keys are not deduplicated or repaired by sorting. The same ordered owner rows supply the item and nested terminal-record output; every incremental prefix applies this rule to its own completed assessment. This comparator does not select or alter any mode's obligation inventory.

For compiled-edge rows emitted per evaluated observation pair, the occurrence
compares `NoObservation` before the numeric `(source position, target position)`
pair, after the exact declaring edge key. No occurrence is inferred from
witnesses, verdicts or clock values.

Over every behaviour an obligation is `satisfied` when it holds on every
explored behaviour and exploration finished, `violated` when a behaviour
breaks it, and `pending` when a run limit stopped exploration before it was
decided. Over a recording the verdicts are FR-895's. An obligation is never
`satisfied` because no violation was found before a limit or before the
recording ended.

### `closure`: the complete-global-conformance closure record

`closure` is FSpec FR-247's record, kept as a fact of its own (FSpec FR-061,
fifth axis). Its members:

| Member | Value |
| --- | --- |
| `state` | `closed`, `open`, `incomplete` or `contradicted` (FSpec FR-247) |
| `premises` | the required closure-premise identities, each `{kind, instance, node[, role_instance]}` (below). `kind` is `execution`, `branch` or `workflow` |
| `producer` | `recording` or `engine` |

The required premises are the protocol's own facts, in FSpec FR-052's
authored partial order. There is one `execution` premise for each protocol
instance, keyed by its FR-287 runtime key, or a single one for a protocol
that does not activate `on each`. There is one `branch` premise for each
`choice` case, `parallel` branch and fan-out member of that instance, and
one `workflow` premise for each compensation workflow the instance
registers. They come from the checked protocol and never from the
observations.

**Premise identity.** A premise is the closed record `{kind, instance,
node[, role_instance]}`. Premises are authored protocol facts (FSpec FR-247
"Causal order"), so each component is read from the checked protocol and
none is inferred from a display name, a position or an observation:

- `instance` is the protocol instance's FSpec FR-287 runtime key. It is
  absent when the protocol does not activate `on each`, and present on every
  premise when it does.
- `node` is the checked identity of the node that closes the premise,
  spelled as an obligation's `node` is: for `execution`, the protocol's
  `finish` terminal; for `branch`, the `choice` case, `parallel` branch or
  fan-out node the branch is; for `workflow`, the step that registers the
  compensation workflow.
- `role_instance` is present only on the `branch` premise of a fan-out
  member, and is that member's FSpec FR-737 replicated-role `instance`
  object reference.

Two premises are the same premise exactly when every component is equal,
compared componentwise in the order `kind`, `instance`, `node`,
`role_instance`, and an absent component equals only absence. The list is
in FSpec FR-052's authored partial order of the premise nodes; a reader
compares a premise set by these identities and never by list position. A
premise whose `kind` and `node` disagree (an `execution` premise naming a
case node), whose `instance` is present for a protocol without `on each` or
names no activated instance, or whose `role_instance` names no member of the
fan-out is cross-wired or scope-mismatched.

**Fan-out members over a recording.** A fan-out node is a `choice` case or
`parallel` branch that holds a node owned by a replicated role (FSpec
FR-428). Its members in one protocol instance are the role instances that
the deployed system activated for that role in that instance. Which role
instances those are is a runtime binding (FSpec FR-212: a role instance is
bound explicitly, never computed), so neither the checked protocol nor the
observations supply it. The analyze request supplies it as the
recording-mode item's `population` member, and FSL passes it to the
recording assessor as a parameter beside the checked package and the
recording bytes. The FSpec FR-737 recording document is unchanged: its
recorder is the party under assessment, so the member list is not read
from it.

- **The parameter.** The assessor takes the activated population as either
  *known* or *unknown*, FSpec FR-285's two variants. A request item with a
  `population` member passes it known; an item without one passes it
  unknown. A known population is a list of entries `{role, instance,
  members}`: `role` is a replicated role's declared name; `instance` is the
  protocol instance's FSpec FR-287 runtime key, present exactly when the
  protocol activates `on each`; `members` is the duplicate-free array of
  that role's activated role-instance references, each an FSpec FR-737
  replicated-role `instance` object `{authority, identity}`. An empty
  `members` array is a supplied empty set, distinct from an absent entry.
  The item's FR-331 request identity covers the population, as FR-1032's
  covers the recording.
- **Enumeration.** For each recorded protocol instance, each fan-out node of
  that instance, and each replicated role that owns a node inside it, the
  required members are that role's `members` for that instance. Each
  required member contributes one `branch` premise `{kind: branch,
  instance, node, role_instance}` and one `control` obligation with the
  same `instance`, `node` and `role_instance`, in the role's FSpec FR-212
  canonical member order. A member's `control` obligation is `satisfied`
  when that member's observations inside the fan-out node reach the node's
  join or merge, and otherwise follows FR-895's rule for an absent
  deciding observation. The required premises and obligations never come
  from the members the observations name, so a member that is absent from
  the recording is still enumerated.
- **A member absent from the recording.** A required member whose premise
  the closure record omits makes the recording's premise set incomplete,
  and the recording is refused `invalid_runtime_input`/`invalid-value`
  naming that member's premise, by the strict-reader rule below. When the
  closure record lists the member's premise and the recording holds no
  observation by that member inside the fan-out node, the member's
  `control` obligation is `violated`, cause `missing`, with an empty
  `witness`, once `closure.state` is `closed`, and the item settles
  `refuted`; while the record is not `closed` it is `pending`. An absent
  member is never reported as incomplete closure while the population is
  known.
- **An unknown population.** Without a `population` member the required
  member set is unknown, and no complete set is invented. FSL still admits
  the recording and checks every fan-out premise the closure record states
  against the members its observations name. Every fan-out member's
  `control` obligation and the closure obligation of an instance with a
  fan-out node stay `pending`, `closure.state` is copied as stated, and the
  global result is `inconclusive`, cause `incomplete-closure-scope`
  whatever the stated closure state, `closed` or `open` (FSpec FR-059-AC-6;
  the `global` table). This is the only case in which a recording's
  closure is held incomplete because of membership.
- **Refusals.** A `population` member that is not an array, or an entry
  that is not a closed `{role, instance, members}` object, or a member that
  is not a closed `{authority, identity}` object with both strings
  non-empty, refuses the request `invalid-request` at the member's pointer
  (`/items/<i>/population/...`), exit 20, before any item runs, as FR-1032
  refuses a malformed document binding. `population` on an item that has
  no `recording` refuses the request the same way at `/items/<i>/population`.
  The following refuse the item `invalid_runtime_input` naming the entry or
  member, before any verdict:
  - an entry whose `role` the protocol does not declare (`missing-name`), or
    names a static role (`invalid-value`);
  - an entry with `instance` for a protocol without `on each`, or without
    one for a protocol that activates `on each`, or naming an instance the
    recording holds no observation of (`invalid-value`);
  - two entries for one `{role, instance}`, or one reference listed twice in
    one entry's `members` (`invalid-value`);
  - a fan-out role of a recorded instance with no entry (`missing-member`),
    since a known population that leaves a role out is neither known nor
    unknown for that role;
  - an observation or a closure premise naming a `role_instance` that is not
    among its role's `members` for its instance (`invalid-value`, naming the
    observation's index or the premise).

**Who produces the record.**

- **Over a recording**, the recording produces it: the recorder of the
  deployed system writes it into the FSpec FR-737 document, and FSL copies
  it. `producer` is `recording`. FSL checks the premise set against the
  premises the protocol requires for the recorded instances. An omitted,
  duplicated, cross-wired or scope-mismatched premise refuses the recording
  with `invalid_runtime_input` before any verdict, naming the premise (FSpec
  FR-059's strict reader). FSL never upgrades the stated `state`, and in
  particular never makes it `closed` because a `finish` was observed.
- **Over every behaviour**, the engine produces it from the protocol system,
  and `producer` is `engine`. A premise is closed when every explored
  behaviour that reaches it also reaches its declared closure: an execution
  reaches its `finish` terminal state, a branch reaches its join or merge,
  and a workflow reaches its commit or a FR-893 compensation outcome. The
  state is:
  - `closed` when every required premise is closed on every behaviour;
  - `open` when some explored behaviour never closes a premise: a deadlock
    short of `finish`, or a fair lasso that never reaches it;
  - `incomplete` when a run limit stopped exploration before every
    premise's closure was shown;
  - never `contradicted`: the protocol system is a function of its state
    key, so its closure facts cannot disagree. A `contradicted` record
    comes only from a recorder that reports its own closure facts as
    disagreeing.

  The run's completion is never itself the closure fact. A completed
  exploration with an unclosed premise gives `open`, not `closed`.

**Independence.** No other fact stands in for `closure.state`: not a closed
decision scope, a closed surrounding execution, a completed assessment, a
settled per-obligation verdict, nor a decisive counterexample. Changing the
closure record never changes a per-obligation verdict that was settled from
the observations or from exploration (FSpec FR-247-AC-5). FR-895's rule
that an absent observation is `pending` while the record is not `closed`,
and `violated`, cause `missing`, once it is `closed`, is the only way the
record affects a verdict. It reads the record and never writes it.

### `global`: the global conformance result

`global` has the members `label`, `basis`, `complete` and, when the label is
`inconclusive` or `incomplete`, `cause`. `label` is the item's FR-360 label:

| Condition | `label` | `basis` | `complete` |
| --- | --- | --- | --- |
| Any obligation `violated` | `refuted` | `decisive-counterexample` | `false` |
| Every obligation `satisfied`, and `closure.state` is `closed` with every required premise present | `proved` | `closed-scope` | `true` |
| Over a recording, no obligation `violated`, the protocol has a fan-out node and the activated population is unknown | `inconclusive`, cause `incomplete-closure-scope` | `unsettled` | `false` |
| No obligation `violated`, no run limit reached, and some obligation is `pending` or `closure.state` is `open`, `incomplete` or `contradicted` | `inconclusive`, cause `open-history` | `unsettled` | `false` |
| No obligation `violated`, and a run limit stopped the run | `incomplete`, cause `limit-reached`, naming the limit and the value used | `unavailable` | `false` |

The `contradicted` closure state takes the `open-history` row, as FR-895
settles any unviolated, incomplete assessment. The closure record's `state`
carries the detail, and no cause is added for it. A run that a limit
stopped settles by FR-636's budgets rule. This is FSpec FR-360's `failed`
with execution `resource-incomplete`, and FR-573 settles a stopped run the
same way. It is never `inconclusive` `open-history`, because the
undecided obligations come from the limit and not from the history. `complete` is
`true` in one case only: complete global success, which is FSpec FR-059's
judgement. The complete result is `proved` together with a `closed` record
that holds every required premise. A `refuted` result settles without
waiting for closure, because a violation that has been shown stays a
violation. The refutation's counterexample is FR-896's: the protocol
counterexample over every behaviour, or the recording prefix up to the first
violating observation over a recording. It replays as FR-991 states.

### `projections`: beside the verdict

Over every behaviour, `projections` holds one entry per role,
`{role, label, counterexample}`, with FR-890's `bounded` result and its
FR-574 counterexample when it is refuted. The entries are evidence that a
role can run its local graph without global knowledge. They are never inputs
to `obligations`, `closure` or `global` (FR-896). Over a recording the
member is absent.

### Decision: three members, and a closure record that nothing else can stand in for

FSpec FR-059 asks for per-obligation results, a global result and a
closure state that is kept independently of both. If these were one label,
a reader could not tell which promise broke, and could not tell a run that
showed no violation from a run that showed conformance. The members are
therefore separate, and only `global.complete` says that the protocol was
followed completely. The closure record must come from whoever can see
the executions end. For a deployed system that is the recorder, so FSL
copies the record and checks it but never creates it. Over every behaviour,
the protocol system is the execution, so the engine is the producer, and it
derives closure from terminal facts about the behaviours rather than from
the engine finishing its run. That keeps the five FR-061 axes apart in both
modes.

### Decision: the activated population is a request input, not a recording member

A fan-out member that the recording omits entirely leaves no trace in it,
so the member set cannot be derived from the observations. The recording
cannot be its source either: the recorder is the system under assessment,
and a member list it writes would let it omit a member and its premise
together, which no check could catch. The checked protocol's population
declaration is not the source because a replicated role spawns from its
population nondeterministically and at most `max n` at a time (FSpec
FR-428), so the population's universe is the set a role may draw from, not
the set a run activated; requiring every universe object would refute a
conforming run that activated fewer. The activated role instances are a
runtime binding that FSpec FR-212 says is supplied explicitly, so the
analyze request supplies them, as it supplies the subject's bindings to the
other analyses. Supplied, the required set is FSpec FR-285's `known`
variant and an absent member is a refutation or a refused premise set;
not supplied, it is `unknown`, and the result says so with its own cause
instead of reporting a closure that nothing established.

### Recording results without a native summary

After independent ordinary recording admission, the writer SHALL retain the
actual ordered raw obligations, witnesses, compensation attempts, closure and
provisioned recording identity when original native lifecycle evidence is refused,
a native prefix stops, or contextual result acquisition fails. It SHALL omit
`global`, `instance_recovery`, proof members and counterexample in precisely the
forms below. Ordinary recording, header or identity admission refusal gains no
retained-row exception. The existing declined/incomplete-input form remains
unchanged; a generic invalid-input diagnostic supplies no additional exception.

#### Lifecycle evidence refusal

The terminal diagnostic SHALL remain the closed `{code,cause,detail}` object.
The carrying item's existing `diagnostics` SHALL include a typed diagnostic with
`OutcomeLocus::Document`, equal catalog code/cause and details equal to the
terminal diagnostic's detail. The existing Document locus covers both recording
and invocation documents, distinguished as follows:

- A recording-evidence refusal retains its actual declined/invalid-input terminal
  and `invalid_runtime_input` diagnostic, with its actual `invalid-value`,
  `missing-member` or `unknown-member` cause. The matching Document locus has
  `document` equal to the original provisioned recording reference, the actual
  retained recording path or no path, and the actual recording-evidence pointer.
- A selection-evidence refusal retains its actual invalid-request disposition:
  `record.settled_by` is `disposition`, its diagnostic is present, and both result
  and cause are absent, as required by the original disposition writer. Its
  matching Document locus has no document reference, the actual retained
  invocation/request path or no path, and the actual fully attributed
  `/request/items/i/...` pointer, exactly equal to terminal `detail.member`. It
  SHALL NOT name the recording reference or substitute a recording-root pointer.
  An incremental selection-disposition prefix retains its observations, raw rows
  and diagnostic, and omits label and cause. No invalid-request label or synthetic
  declined cause is introduced.

The original FR-621 item keeps terminal fields inside `record` and typed item
diagnostics outside it. A base outcome item or incremental prefix keeps its own
existing terminal position. The shared recording reader SHALL classify these
actual positions and pass the carrying item's original borrowed diagnostics to
its duplicated terminal and prefix checks. A naked terminal entry without that
carrying diagnostic context SHALL NOT claim the exception. All entry, item,
duplicated-terminal and prefix readers SHALL use the same classification.

The byte reader and schema admit structural correlation only. For recording
refusal the Document reference SHALL equal the item's recording reference; for
selection refusal it SHALL be absent or null and the pointer SHALL equal the
original diagnostic's member. Missing or mismatched Document diagnostic,
reference, catalog, details or pointer, malformed pointers, and supplied global
or summary members SHALL produce the existing typed `invalid_result` recording
refusal at the first implicated entry-relative member. Schema checks SHALL NOT
preempt that typed semantic refusal. Pointer prefixes, catalog matches and
invalid-input alone establish no lifecycle provenance and SHALL NOT repair
absent diagnostics.

The original-session contextual reader SHALL additionally match the privately
retained native lifecycle-evidence refusal, its actual subtype, catalog,
recording selection or invocation association, request index, path, pointer,
terminal and accounting. Supplied diagnostics, public mutable facts and source
prose SHALL NOT create that authority.

#### Contextual acquisition failure

FR-621-AC-42's acquisition-only safe item SHALL carry its original request index,
actual read-failure category and closed diagnostic, `record` containing exactly
`settled_by: disposition`, and accounting containing exactly the same
`request_index` and `settled_by: disposition`. It retains the original raw rows,
closure and provisioned recording identity. It SHALL omit result, cause, backend,
executed counters, tool, limits, warnings, fingerprint, global, summary, basis,
certification, certificate, evidence, decisive, witness, counterexample and replay.
Native output and legacy `details.recording` SHALL share the same typed items.

An attributed entry failure SHALL retain its escaped entry-relative pointer
separately from the outer result locus. Other retained entries and whole-document
failures SHALL use the actual acquisition outer/root locus, without attributing
another item's failure to them. The original terminal and typed accounting,
including an accounting error, remain privately unchanged. An originally Complete
execution SHALL NOT be relabeled incomplete-input or replaced by this acquisition
disposition; original partial owners keep their actual terminal and accounting
applicability. Only within the actual carrying contextual acquisition-failure
display, an original partial/native-stop/lifecycle-evidence-refused owner whose
privately retained accounting is `Err` SHALL omit the entire public accounting
member while retaining that exact error privately and its actual terminal,
category, cause and typed sources publicly. Original `Ok` accounting remains
exact; an originally Complete acquisition display retains the two-field
disposition accounting even when its private original accounting is `Err`.
The shared reader SHALL admit only the corresponding finite partial failure
shape with its carrying failure context; the original contextual reader SHALL
also verify the original partial owner, stop/evidence provenance, actual Err and
item/session association. A naked entry, original `Ok`, Complete execution or
foreign context grants no omission. Present accounting retains its strict member,
identity and settlement rules. No null, empty object, from-terminal reconstruction,
successful accounting replacement or zero count repairs Err. Normal fresh result
writing remains fail-closed on accounting error. This exception introduces no
general non-proof accounting omission. Byte admission is shape-only and SHALL reject additional
accounting members, backend/proof/result/summary members and mismatched identities
or indices, without empty-array, zero or default repairs. A candidate acquisition
display SHALL NOT substitute for the original native completion.

#### Native prefix stops

The writer SHALL preserve the following actual native stop terminals, categories,
causes, accounting and typed sources, without relabeling them incomplete-input:

| Original owner | Existing public terminal and preserved fields |
| --- | --- |
| Requested or deadline cancellation, including nested Key/Expansion cancellation | `result: incomplete`, category `incomplete`, cause `{kind: cancelled, source: requested}` or `{kind: cancelled, source: deadline}`; no invented resource limit, value or setting |
| Native-join denial settled by the original Recording refusal owner | `result: declined`, category `refusal`, cause `{kind: refused, code: stage_limit_exceeded}`, with its actual closed diagnostic when present; preserve actual setting, charge kind, bound, amount and locus |
| Key or Expansion::Key encoding limit | The native producer SHALL borrow the actual nested `EncodingRefusal::Limit(LimitExceeded)` and construct the existing incomplete `LimitReached` terminal with `IdentityInputBytes`, its actual configured bound and no required amount; category `incomplete`, cause `limit-reached` with that actual limit/value/setting |
| Physical native allocation failure | The existing allocation-failed incomplete terminal, category `incomplete`, cause `{kind: limit-reached}` without configured limit/value/setting, and actual resource-exhausted/allocation-failed diagnostic, requested amount and location where retained |
| Checked overflow or insufficient next charge without configured LimitExceeded | The existing ResourceExhausted incomplete terminal, category `incomplete`, cause `{kind: limit-reached}` only; preserve actual catalog/source/diagnostic and any actual expansion-stop limit name or physical requested amount, without inventing a configured ceiling |
| Original poison or native invariant failure | The existing failed terminal, category `internal-failure`, actual runtime-invariant/established-invariant-broken cause, code, diagnostic and source; never caller-invalid recording or incomplete-input |
| Actual post-raw native recording representation or memory-owner `ModelKeyError::Unsupported` | The existing `disposition_unsupported_by` terminal retains `result: unsupported`, category `unsupported`, `settled_by: disposition`, actual deciding backend and the closed `unsupported_construct` / `not-yet-implemented` diagnostic with its actual detail; only `cause` is absent. The borrowed prefix projection retains `label: unsupported`, omits only cause and shares that diagnostic. Preserve actual original disposition accounting and typed native source, independently admitted rows, closure and recording identity; omit global, instance recovery, summary/projection and proof/counterexample/replay conclusions. No incomplete-input relabel, invented reason field or counters, dropped admitted rows or substitute memory capability is permitted. |

For the Key or Expansion::Key mapping, no ReferenceOutputError SHALL be
manufactured, and the existing ReferenceOutput arm SHALL NOT be treated as
handling nested Expansion. Diagnostic projection borrows the actual
LimitExceeded attempted value and setting. Native-join prefix denial retains the
original unpaid chunk amount separately from consumed and configured ceiling;
it SHALL NOT substitute consumed plus amount for the chunk. The existing
NativeJoinFailure attempted-total projection remains unchanged. No consumed zero,
absent bound or synthetic requested amount is supplied for another source flavor.

The unsupported row requires the actual post-raw typed `ModelKeyError::Unsupported`
owned by the original recording operation, including its actual native Key or
Expansion::Key source. A matching catalog also occurs for NoEncoding and other
failures and grants no such source authority. Shared byte admission checks only
the precise unsupported disposition/prefix shape; original-context validation
SHALL match the exact retained source, terminal, diagnostic/detail, accounting
and item/session association. The diagnostic preserves its actual existing map,
including the actual excluding backend where retained; a separate owned-reason
field is not invented from the private typed source. A genuine supplied Option
currently stops at the initial supplied-type guard, not the later shadowed
Option-specific branch. Original selected memory remains unchanged: the row
grants neither a Sc fallback nor a fabricated unsupported-memory failure for Sc.
An earlier unsupported guard before raw admission gains no retained-row owner;
the existing on-each workflow-start boundary gains no support or lifecycle
authority. The existing FR-621-AC-42 partial accounting-Err failure-display exception
does not become a normal native/prefix accounting-omission shortcut.

These finite stop forms do not establish a general non-proved omission rule.
Completed proved, refuted, inconclusive or pending recording results without the
required native summary remain invalid. Byte-shaped stop payloads grant no native
provenance: contextual validation SHALL match the original privately retained
native stop, terminal and accounting before admitting a recording reference.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-990-AC-1 | `global-conformance` over the FR-636 order fixture with no recording settles an item whose `obligations` has one entry per FR-895 obligation. The causal-order, enabledness and channel-premise entries are `satisfied`, `by-construction`, and every other entry is `satisfied`, `explored`. `closure` is `{state: closed, producer: engine}` with one `execution` premise and one `branch` premise for each of `Ship` and `Cancel`. `global` is `{label: proved, basis: closed-scope, complete: true}`, and `projections` holds `Buyer` and `Seller`. | Test (TC-2800) |
| FR-990-AC-2 | The fixture with the `receive` removed settles `global` `{label: refuted, complete: false}`. Its closure obligation is `violated`, cause `counterexample`, with a `witness` that indexes the item's deadlock counterexample, and `closure.state` is `open`. | Test (TC-2800) |
| FR-990-AC-3 | FR-895-AC-1's closed recording settles `closure` `{state: closed, producer: recording}` and `global.complete` `true`. The same recording with closure `open` settles `inconclusive`, cause `open-history`, with `complete` `false`, and the verdicts of the obligations its observations decide are unchanged. With closure `contradicted` it settles `inconclusive`, cause `open-history`, with `closure.state` `contradicted`. | Test (TC-2801) |
| FR-990-AC-4 | A recording whose closure is `closed` but whose premise set omits the `Ship` branch premise, lists the execution premise twice, or names an instance the protocol does not activate is refused `invalid_runtime_input` naming the premise, and no verdict is reported. A recording that observes `finish` but states closure `open` keeps `closure.state` `open`. | Test (TC-2801) |
| FR-990-AC-5 | A run of the order fixture with `max_states` 1 reports its undecided obligations `pending` and `closure.state` `incomplete`. `global` is `{label: incomplete, cause: limit-reached, basis: unavailable, complete: false}` and names `max_states`, which is FSpec FR-360 `failed`, execution `resource-incomplete`. It is never `proved` or `inconclusive`. | Test (TC-2800) |
| FR-990-AC-6 | `global-conformance` over the FR-636 order fixture with no recording settles `closure.premises` exactly `[{kind: execution, node: Flow::Done}, {kind: branch, node: Flow::Main::Decide::no}, {kind: branch, node: Flow::Main::Decide::yes}]`, with no `instance` member (the fixture does not activate `on each`) and no `role_instance`. FR-895-AC-1's closed recording whose premises are those three records is admitted. The same recording with an `instance` member on the execution premise, with the execution premise naming `Flow::Main::Decide::yes`, or with the two branch premises' nodes exchanged for a `workflow` kind is refused `invalid_runtime_input` naming that premise, before any verdict. | Test (TC-2831) |
| FR-990-AC-7 | The fan-out fixture is protocol `R` over the litmus domain with `role r each M::Cell from cells max 2 lifetime workflow` and `parallel Both` of branches `left` (event `LeftWork by r`) and `right` (event `RightWork by r`) joined `all`. With `population` `[{role: r, members: [x, y]}]`, a closed recording in which `x` and `y` each take both events and whose premises are the execution premise and the four `{branch, node, role_instance}` premises settles `proved`, `complete` `true`, with one `control` obligation per member per branch, each `satisfied` and carrying its `role_instance`. | Test (TC-2955) |
| FR-990-AC-8 | With the same `population`, a closed recording in which only `x` is observed and whose premises omit `y`'s two branch premises is refused `invalid_runtime_input` naming `{branch, node: R::Main::Both::left, role_instance: y}`, before any verdict. The same recording whose premises list `y`'s branch premises settles `refuted`, with `y`'s `control` obligations at `R::Main::Both::left` and `R::Main::Both::right` `violated`, cause `missing`; with closure `open` those obligations are `pending` and the item is `inconclusive`, cause `open-history`. | Test (TC-2955) |
| FR-990-AC-9 | AC-7's complete closed recording with no `population` member settles `inconclusive`, cause `incomplete-closure-scope`, `complete` `false`, with `closure.state` `closed` as stated and every member `control` obligation `pending`; it is never `proved`. The same recording with closure `open` and no `population` member also settles `inconclusive`, cause `incomplete-closure-scope` (never `open-history`), `complete` `false`, with `closure.state` `open` as stated and every member `control` obligation `pending` (FSpec FR-059-AC-6: a closed and an open closure record both settle `incomplete-closure-scope` while the population is unknown). | Test (TC-2955) |
| FR-990-AC-10 | With the AC-7 recording, a `population` entry for an undeclared role `q` refuses the item `invalid_runtime_input`/`missing-name`; an entry with an `instance` member, a `members` array listing `x` twice, and an observation by `z` not in `members` each refuse it `invalid_runtime_input`/`invalid-value`; a `population` with no entry for `r` refuses it `invalid_runtime_input`/`missing-member`. A `population` that is not an array, a member `{authority: "test"}`, and `population` on an item with no `recording` each refuse the request `invalid-request` at the member's pointer, exit 20. | Test (TC-2955) |
| FR-990-AC-11 | `global-conformance` with no `recording` and no `subject.protocol` over the FR-636 order fixture, with the universe `cores` `[q]` and an initial state holding no object under `q`, settles `inconclusive`, cause `no-instance`, never `failed`, and the item carries no `obligations`, `closure`, `global`, `projections` or `counterexample`. | Test (TC-2800) |
| FR-990-AC-12 | Recording, prefix and every-behaviour publication use the checked structural node-first order defined above; source and package adapters agree even when facade control handles differ. Both the communication and Message-edge causal-order rows remain, the item and terminal record arrays agree, and semantic/global/closure/first-violation/replay facts are unchanged by publication sorting. | Test |
| FR-990-AC-13 | Repeated observed constraints, compensation registrations, compensation-attempt windows and await windows at one subject and instance are ordered by their actual numeric observation position even when verdicts, clocks and witnesses differ. A missing-observation row precedes observed rows; static declaration rows precede missing-observation rows. Distinct compiled-edge observation pairs retain their numeric source/target occurrence. | Test |
| FR-990-AC-14 | Same-anchor rows compare instance, role-instance, typed subject class, exact declaring/member subject and occurrence in that order. A case retains its containing checked control and admitted label, communication precedes compiled edge for an otherwise equal subject, and unanchored instance closure follows all anchored subjects. No rendered name, graph position, facade ordinal, verdict, cause or witness determines this order; equal-looking rows are retained. | Test |
| FR-990-AC-15 | A recording-mode compensation entry publishes `violations` only for its ordered violation set and `awaiting` only for a pending entry with its ordered missing-input set; other kinds reject these members. Compensation and window entries carry their judged observation indices in `witness` for every verdict, while all remaining obligation entries retain their existing witness rules. | Test |
| FR-990-AC-16 | Recording channel-premise, window and compensation rows publish a `witness` array with every verdict in direct assessments, native items, terminal records and incremental prefixes. A pending or satisfied channel with no witnessing observations and a pending or missing window with no clock reading publish `[]`; an evaluated window publishes its observation index. Nested obligation `basis` stays `observed`, independently of the top assessment's `recording` basis. | Test |
| FR-990-AC-17 | A compensation registration with no attempts publishes `attempt_outcomes: []`. With a failed attempt at 1, successful recovery at 2 and successful retry at 3, it publishes exactly `[{observation: 1, outcome: failed}, {observation: 3, outcome: successful}]`; equal complete-key attempt replay adds no member. Other obligation kinds omit and reject `attempt_outcomes`. | Test |
| FR-990-AC-18 | Each `attempt_outcomes` child requires exactly `observation` and `outcome`: a nonnegative integer index and one of `successful`, `failed`, `timed-out`, `pending`. Missing or unknown child members, negative/fractional/string indices, null labels and aggregate recovery labels are rejected. Writers reject an unrecognized outcome instead of emitting a label the shared reader rejects. | Test |
| FR-990-AC-19 | Complete recording items and complete incremental prefixes carry typed `instance_recovery` facts in exact workflow-instance-key order. A prefix whose original native terminal is declined/incomplete-input carries label `declined`, that terminal's existing typed `cause` and closed `{code,cause,detail}` diagnostic, retains its raw obligations, and omits the whole summary. A complete prefix cannot inherit another prefix's incomplete authority; a generic invalid-input diagnostic supplies no omission exception. | Test |
| FR-990-AC-20 | Original source and genuine-package lifecycle-evidence refusals retain exact ordered independently admitted rows without global, summary or proofs. Recording evidence requires a matching typed Document diagnostic with the equal original recording reference, actual recording path or none and actual evidence pointer; selection evidence requires no document reference, the actual invocation path or none and fully attributed request pointer equal to terminal detail.member, preserving its disposition without result/cause and prefix without label/cause. Item, duplicated-terminal and prefix readers agree. Missing/mismatched document, catalog, details, malformed pointer and supplied global/summary reject; byte admission grants only shape. Same-session standalone and wrapper reads reject forged matching diagnostics over ordinary raw refusals or foreign original selections. Complete-owner acquisition safe items retain exactly two identity accounting fields even with private original accounting Err and retain actual pointer/outer locus; extra accounting/backend/proof/result/summary members reject. Actual cancellation, native-join denial, Key or Expansion::Key codec limit, allocation, overflow and poison retain the finite terminal/category/accounting/source forms above. Actual post-raw native Unsupported retains result/prefix label unsupported, absent cause, original unsupported disposition/backend/diagnostic detail/accounting/source and admitted rows without global/summary/proofs; an Option control reaches the initial type guard, not its shadowed later arm. Context verifies the exact typed source and original association, not catalog-only, NoEncoding, label changes or uncorrelated diagnostics; earlier unsupported guards gain no rows and selected memory/on-each boundaries gain no fallback or support. Native/legacy failure views agree; terminal/code/cause/detail/accounting/row-reference mutations and completed missing-summary substitutions reject. Only an actual carrying acquisition failure display of an original partial/native-stop/lifecycle-evidence-refused owner with original accounting Err omits the entire public accounting member, preserving that Err privately and the actual terminal/category/cause/sources; original Ok stays exact and native/legacy items agree. Contextual reading rejects omission over original Ok, Complete execution, foreign item/session or a naked entry; null, empty object, successful replacement, from-terminal reconstruction and invented counters never repair Err. Normal writing remains fail-closed on accounting error; completed missing-summary results reject. No native fact, terminal, zero, empty array or provenance is inferred from candidate JSON. | Test |
| FR-990-AC-21 | A recorded `duplicate-effect` violation names its node and instance and carries cause `duplicated`. The reader accepts witness `[2,0]`, preserves its order and rejects absent, repeated, shorter or longer witnesses, any other cause and the control-only `role_instance` field. | Test |

## Dependencies

- [FR-896](FR-896-decide-a-global-conformance-claim-over-the-protocol-system-or-a-recording.md):
  the claim, its two modes and the projections beside the verdict.
- [FR-895](FR-895-assess-a-recorded-protocol-execution-against-its-obligations.md):
  the obligation list and the recording verdicts.
- [FR-636](FR-636-request-protocol-analysis-items-and-replay-supplied-protocol-traces.md):
  budgets and the model-checking items.
- [FR-991](FR-991-publish-in-process-replay-of-a-global-conformance-counterexample.md):
  replay of the refutation's counterexample.
- [FR-1032](FR-1032-bind-a-protocol-recording-to-the-analyze-request-by-document-identity.md):
  the recording-mode item and its request identity, which the `population`
  member joins.
- FSpec FR-059, FR-061 and FR-247; FSpec FR-285 (known and unknown
  participation), FR-212 (role-instance binding and order) and FR-428
  (replicated roles).
