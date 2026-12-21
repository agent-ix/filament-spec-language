---
id: FR-043
title: "Evaluate bounded native temporal obligations under one selected profile"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/US-003, type: implements }
  - { target: ix://agent-ix/filament-spec-language/FR-042, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-044, type: references }
  - { target: ix://agent-ix/filament-spec-language/FR-045, type: references }
  - { target: ix://agent-ix/filament-spec-language/FR-050, type: references }
  - { target: ix://agent-ix/filament-specification/FR-090, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-091, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-092, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-094, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-048, type: references }
---
# FR-043: Evaluate bounded native temporal obligations under one selected profile

## Description

When a caller supplies an admitted `filament.compiled-protocol/1` temporal body or
a strict `filament.compiled-protocol/2` package (FR-050), its
exactly one selected temporal profile and an independently supplied observation
trace, the evaluator SHALL return the obligation's truth, settlement basis, exact
decision support and retained premises, or a located incomplete or refused result
that names the affected dimension.

## Semantic authority and boundary

Agent E owns native temporal meaning through
`ix://agent-ix/filament-specification/FR-090`, `FR-091`, `FR-092` and `FR-094`.
This requirement SHALL NOT define a native temporal interpretation of its own: it
specifies the compiler's evaluation of the artifact it emits. Each Behavior
subsection below names the owned rule it restates, and where an owned rule and
this evaluator diverge, the owned rule governs and this requirement is defective.

| Behavior subsection | Owned source |
| --- | --- |
| Profile and clock selection | `ix://agent-ix/filament-specification/FR-090` Behavior; the three profile definition artifacts |
| Operators — the eight bounded operators, inclusive intervals, `once[1,1]` | temporal-common.md "Temporal forms and obligations"; FR-091, FR-092 |
| Operators — lower-bound convention and the release/triggered duals | FR-091-AC-3, FR-092-AC-3; temporal-common.md until/since rule |
| Operators — order-sensitive refusal on equal coordinates | `ix://agent-ix/filament-specification/FR-090`-AC-4; temporal-timestamped-window.md |
| Atoms, constants and boundaries | FR-091-AC-2, FR-092-AC-2; the three profile definition artifacts |
| Progress, closure and settlement | FR-094 Behavior and FR-094-AC-1..AC-8; FR-091-AC-4 |

### Settlement basis is computed, never supplied

The evaluator SHALL compute every settlement basis and truth from the
evaluated result and the trace's premises alone, and its public API SHALL
accept no caller-supplied basis, truth or closure combination. No one-axis
substitution of basis, truth and closure can therefore be submitted.
FR-043-AC-10 verifies this by Inspection of the public API, and the
independence of the four axes by Test.

### Ratified semantic rulings

The merged native-temporal architecture and semantic amendment in
`filament-specification` PR #23 ratifies pointwise `not`, `and`, `or` and
`implies` at every offset the enclosing operator ranges over. It also ratifies
that a resource ceiling affects only the obligation whose required work could
not be completed: an already-settled sibling retains its truth, basis and exact
support. These are shared semantic rules, not local evaluator selections.

Agent F owns observation transport, storage, replay and completeness authority.
The trace is a caller-supplied input. Its completeness assertion, admitted order
and authoritative-origin claim are trusted as supplied and are not verified here;
they are retained as premises so a later contradiction can identify the results
that depended on them.

Agent B owns protocol activation, participation and result serialization. This
requirement produces no protocol result and no wire encoding of its own.

Native-to-TL mapping support is classified by
[FR-045](./FR-045-classify-temporal-mapping-support.md) and is not decided here.

## Inputs

The emitted temporal body — current-input binder, clock binding index,
activation, ordered captures and the closed temporal operation graph — together
with the declaration's admitted definition entry, which carries the selected
profile identity.

One caller-constructed observation trace supplying:

- its own asserted profile identity and its clock binding name;
- the declared clock parameters the profile requires — sample period, epoch and
  unit for fixed-sample, timestamp unit for timestamped-event, sequence authority
  for event-position — as opaque retained premises;
- its admitted positions, each with a clock coordinate in the profile's domain,
  an optional admitted order key, and a valuation map from `holds` leaf handle to
  Boolean. A required leaf absent from a required position's map is a missing
  valuation, not a false one;
- its decision-scope closure, its surrounding-execution closure, its
  assessment-execution disposition, its input-completeness assertion, and whether
  its lower boundary is an authoritative execution origin or a mere history
  cutoff;
- its admitted execution-origin identity, where the declaration activates on a
  whole-execution origin;
- a progress watermark in the profile's clock domain. The watermark is a
  progress assertion, not a second clock authority: it may settle a deadline
  only under the fixed-sample and timestamped-event profiles. Under
  event-position it is retained as a premise and SHALL NOT advance the clock.

Optionally, a caller-held progress ledger retaining what each binding — one
declaration, one clock binding name, one asserted profile identity — has already
asserted about its watermark, completeness and decision-scope closure. A caller
evaluating one declaration repeatedly as observation arrives carries one ledger,
so a contradicting assertion is refused rather than absorbed. Evaluation without
a ledger stands on the trace's own assertions alone and detects no contradiction
across calls.

On the checked-package route, valuation evidence is the evidence request of
FR-516, evaluated by `evaluate_temporal_evidence` over the clause's
`CheckedNodeId` and the selected occurrence (FR-515, FR-516). Each request
position carries its `observation` reference and a `valuations` map from atom
index (FR-532 "Atom index") to the atom's value at that position, and an
instance-bound atom's value is keyed under the instance's trigger identity in
`instance_valuations` (FR-524). A position therefore holds at most one value
per atom and instance: a repeated or contradictory value of one atom at one
position has no request form, and the trace's legacy `leaf handle to Boolean`
map is not an input of this route. The result is read from the request's
values alone; an atom the formula needs that the request does not value at a
position is missing-valuation incompleteness, never `false` (FR-516-AC-43).

FSL checks the request only against values FSL itself holds: the selected
occurrence SHALL be an occurrence of the clause node (`occurrence-unknown`,
FR-516), and every valuation key SHALL be an atom of the clause's formula
(`valuation-atom-unknown`, FR-516). A failing request returns
`Err(CallFailure::Admission)` with that cause and no result, leaving progress
state unchanged. FSL does not authenticate observation evidence (FR-516): the
`observation` references are opaque, compared with nothing and echoed byte
for byte. The retired native route's per-row `Refusal::Valuation` and its
causes are ruled under "Retired and moved criteria" below.

Caller-configured limits arrive as explicit values under
[NFR-008](../non-functional/NFR-008-bound-temporal-evaluation.md). The evaluator
consumes no ambient clock, installed default profile, file ordering, ingestion
order or backend capability report.

## Outputs

Per activated obligation: a settlement basis of `closed-scope`,
`decisive-witness`, `decisive-counterexample`, `unsettled` or `unavailable`; the
exact decision-support position set; and the retained premises. A settled or
unsettled assessable obligation carries truth `true`, `false` or `pending`.

Truth SHALL be absent where the basis is `unavailable`, and both truth and basis
SHALL be absent where activation carried no obligation to assess. A `pending`
truth SHALL NOT be emitted for an unavailable, incomplete or exhausted result:
those are distinct outcomes and collapsing them into `pending` is the failure
this vocabulary exists to prevent.

Otherwise one located `Incomplete` or `Refused` result naming the affected
obligation, position and dimension. An activation that could not be established
for one instance leaves every sibling instance separately inspectable.

## Behavior

### Profile and clock selection

The evaluator SHALL refuse a trace whose asserted profile identity differs
from the declaration's admitted definition entry, and SHALL refuse a trace
whose clock binding name differs from the declaration's emitted clock binding.

The evaluator SHALL NOT substitute, widen, default or nearest-match a profile,
clock, period, epoch, unit or sequence authority.

The evaluator SHALL retain the declared clock parameters in the result premises,
so that a changed period, epoch, unit or sequence authority yields a distinct
result identity and refuses reuse of an earlier result.

A `filament.compiled-protocol/1` body carries a clock binding name and the selected
definition entry's identity and revision, and no declared period, epoch, unit or
sequence authority. The `/1` entry points (`temporal::evaluate`,
`evaluate_with_progress`) that retained those trace values as unauthenticated
premises are retired (QSL-858 PR 1).

A strict `filament.compiled-protocol/2` package (FR-050) carries each temporal
declaration's binding: its definition identity and revision, and one typed clock
configuration. The evaluator SHALL authenticate the trace against that binding
before it visits any position (the `/2` entry points `evaluate_artifact_v2` and
`evaluate_with_progress_v2` are retired; the successor is the evidence call,
FR-522):

- a trace profile identity other than the binding's definition SHALL refuse
  `Refusal::Binding` with dimension `Profile`;
- a clock binding name other than the declaration's emitted one SHALL refuse
  `Refusal::Binding` with dimension `Clock`;
- a parameter map whose keys are not exactly those of the binding's clock
  alternative (FR-050: `sequence_authority`; `epoch`, `period` and `unit`; or
  `timestamp_unit`) SHALL refuse `Refusal::Binding` with dimension
  `ClockParameters`;
- with the keys exact, a value that differs byte for byte from the binding's
  canonical value SHALL refuse `Refusal::Binding` with the dimension of the
  first differing parameter in the order `epoch`, `period`, `unit` for a
  fixed-sample binding (`Epoch`, `SamplePeriod`, `ClockUnit`), and
  `SequenceAuthority` or `TimestampUnit` for the other two alternatives.

A refused authentication SHALL return no truth and retain no authenticated
binding. An authenticated evaluation SHALL retain the authenticated binding on
its report: the admitted package identity and version, the declaration, the definition
identity and revision, the clock binding name and the exact parameter map. The
definition identity and revision are authenticated by the strict `/2` reader
against the supplied definition entry (FR-050), so a `/2` result
satisfies `ix://agent-ix/filament-specification/FR-090`-AC-2 for every clock
parameter and the definition identity.

The evaluator SHALL interpret one interval tick as one admitted semantic-event
position under `filament.temporal.event-position.false-extension/v1`, one declared
sample under `filament.temporal.fixed-sample.false-extension/v1`, and one tick of
the declared timestamp unit under
`filament.temporal.timestamped-event.finite-window/v1`.

### Operators

The evaluator SHALL evaluate the eight bounded operators `eventually`, `always`,
`until`, `release`, `once`, `historically`, `since` and `triggered` over
inclusive integer intervals with `0 <= a <= b`.

The evaluator SHALL evaluate `not`, `and`, `or` and `implies` pointwise at each
offset as temporal Boolean connectives. They are not untimed: `not holds(p)` is
evaluated at every offset the enclosing operator ranges over, including offsets
where the selected profile's closed-boundary rule has made `holds(p)` false.

The evaluator SHALL require the left operand of `until` and `since` only between
the interval's lower bound and the witness, and SHALL evaluate `release` and
`triggered` as the Boolean duals of `until` and `since` respectively under that
same lower-bound convention.

The evaluator SHALL evaluate `once[1,1]` as strong previous, and SHALL admit no
separate weak-previous spelling or boundary.

The evaluator SHALL refuse `until`, `release`, `since` and `triggered` when two
participating positions carry equal clock coordinates and either lacks an
admitted order key, and SHALL NOT substitute ingestion order, arrival order or
trace index. An order key from a different admitted order authority SHALL refuse.

### Atoms, constants and boundaries

The evaluator SHALL treat `holds(expr)` as an atomic temporal valuation distinct
from a source constant, and SHALL preserve that distinction through evaluation
and through any grouping node.

While the decision scope is closed and its input is complete, under the two
false-extension profiles the evaluator SHALL evaluate an atomic valuation as
false at integer offsets outside the scope, and SHALL leave a temporal constant
at its authored value.

Under the finite-window profile the evaluator SHALL range quantification only
over admitted instants whose clock distance from the anchor lies in the inclusive
interval, and SHALL add no synthetic atom after closure. An instant exactly at
the inclusive upper endpoint SHALL participate before settlement.

If a finite window contains no admitted instant, then the evaluator SHALL emit
its empty-existential `false` or empty-universal `true` only where the trace
asserts completeness through the inclusive upper endpoint; otherwise the result
SHALL be pending with an `unsettled` basis, or incomplete where a required
valuation is missing.

If the input is incomplete, then the evaluator SHALL NOT apply false extension
and SHALL NOT apply finite-window empty truth, even where the decision scope is
labelled closed.

For a past operator, the evaluator SHALL require history through its computed
lower boundary, or an authoritative execution origin at the trace's lower
boundary. A mere history cutoff SHALL produce a missing-history incomplete result
rather than a Boolean.

### Progress, closure and settlement

The evaluator SHALL keep decision-scope closure, surrounding-execution closure,
assessment execution and input completeness as four independent dimensions.
Closing or completing one SHALL NOT close or complete another.

While the decision scope is closed and complete, the evaluator SHALL settle with
basis `closed-scope`.

While the decision scope is open, the evaluator SHALL settle only with basis
`decisive-witness` or `decisive-counterexample`, and only where every admitted
continuation preserves the Boolean over complete exact decision support. Every
other open future SHALL be `pending` with basis `unsettled`.

If a fact inside the completed decision-support set is missing, then the
evaluator SHALL report basis `unavailable` with no truth. A fact missing outside
that set SHALL remain a completeness gap and SHALL NOT falsify, delay or erase a
settled truth.

The evaluator SHALL settle a deadline at offset `D` from a progress watermark `W`
only while `W >= D` and completeness covers every required valuation through `D`.
A fixed-sample or timestamped progress assertion SHALL advance the clock through
`D` with no business event, settling the applicable bounded obligation. An
event-position clock SHALL NOT advance during silence.

If a progress watermark regresses under one binding, or a completeness assertion
is revised in conflict under one binding, then the evaluator SHALL return a typed
contradiction refusal naming the contradicted dimension and that binding's clock,
and SHALL NOT roll back progress, restamp closure or rewrite an earlier result. A
refused assertion SHALL leave the retained progress unchanged.

Progress asserted under any other declaration, clock binding or profile identity
is progress for a different binding and SHALL settle nothing here.

The evaluator SHALL accept a settlement basis only with its valid truth and
closure combination, and SHALL refuse any one-axis substitution.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-043-AC-1 | On one closed-complete position with `p` true, `always[0,1] holds(p)` is false with basis `closed-scope` and `always[0,1] true` is true under both false-extension profiles; the same distinction survives a grouping node and an enclosing connective, and neither the emitted graph nor evaluation folds the two. | Test (TC-122, TC-1277); Inspection |
| FR-043-AC-2 | The same valuations and the same numeric interval under event-position, fixed-sample and timestamped-event selections yield three results retaining three distinct profile identities and clock premises, the finite-window case true where the false-extension cases are false; no two of the three share a result identity. | Test (TC-122, TC-1277); Analysis |
| FR-043-AC-3 | A trace whose asserted profile identity or clock binding name differs from the declaration's admitted selection refuses before any position is visited and names that dimension; no default or nearest-compatible selection is inserted. | Test (TC-122, TC-1277); Inspection |
| FR-043-AC-4 | All eight bounded operators evaluate over inclusive intervals including the zero-width `[k,k]` form and a nonzero lower bound; `once[1,1]` is strong previous; `p until[1,2] q` is true with `p` false at the anchor and `q` true at offset one; `release` and `triggered` agree with the Boolean duals of `until` and `since` on the same traces. | Test (TC-122, TC-1277) |
| FR-043-AC-5 | `until`, `release`, `since` and `triggered` refuse when participating positions share a clock coordinate and either lacks an admitted order key, or when two order keys come from different authorities; the same positions with one admitted order evaluate, and reversing insertion order changes nothing. | Test (TC-122, TC-1277) |
| FR-043-AC-6 | `not`, `and`, `or` and `implies` evaluate pointwise: with `p` true at the single closed-complete position, `always[0,1] not holds(p)` is false and `eventually[0,1] not holds(p)` is true under false extension, distinguishing pointwise negation from an untimed reading. | Test (TC-122, TC-1277) |
| FR-043-AC-7 | A closed-complete scope settles with basis `closed-scope`; an open scope settles only with `decisive-witness` or `decisive-counterexample` and otherwise returns pending with `unsettled`; a fact missing inside completed decision support returns basis `unavailable` with no truth, while a fact missing outside it leaves the settled truth intact. | Test (TC-122, TC-1277) |
| FR-043-AC-8 | An incomplete input applies neither false extension nor finite-window empty truth even where the scope is labelled closed; an empty finite window emits empty-existential or empty-universal truth only under completeness through the inclusive upper endpoint. | Test (TC-122, TC-1277) |
| FR-043-AC-9 | A past operator whose computed lower boundary is the authoritative execution origin yields a Boolean, while the identical visible suffix under a mere history cutoff yields missing-history incomplete; an omitted interior history interval is incomplete at its exact position and never false padding. | Test (TC-122, TC-1277) |
| FR-043-AC-10 | Decision-scope closure, surrounding-execution closure, assessment execution and input completeness remain four independently represented dimensions; changing one cannot close or complete another. The public API accepts no caller-supplied settlement-basis/truth pair, and each result is constructed only from the evaluated trace and closed result vocabulary. | Test (TC-122, TC-1277); Inspection |
| FR-043-AC-11 | A fixed-sample or timestamped watermark reaching an inclusive deadline with complete valuations settles a silent obligation, an instant exactly at the deadline participates before settlement, an instant after it does not, and an event-position clock does not advance during silence. | Test (TC-122, TC-1277) |
| FR-043-AC-12 | A regressing watermark or a conflicting completeness revision under one binding returns a typed contradiction refusal without rolling back progress, restamping closure or rewriting an earlier result; a foreign clock, subject or binding cannot settle the obligation. | Test (TC-122, TC-1277) |
| FR-043-AC-13 | Repeated evaluation with identical inputs reproduces one result identity; a changed profile, clock binding, declared period, epoch, unit, sequence authority or ceiling yields a distinct result identity and the earlier result is neither reused nor rewritten. | Test (TC-122, TC-1277); Analysis |
| FR-043-AC-14 | Through the evidence call (FR-522) over a package whose declarations bind a fixed-sample (`epoch` 0, `period` 1, `unit` `ms`), an event-position (`sequence_authority` `seq`) and a timestamped-event (`timestamp_unit` `ns`) configuration, a trace with the exact profile, clock name and parameters evaluates and its report retains the package identity and version, declaration, definition identity and revision, clock name and parameter map. Each single change refuses `Refusal::Binding` before any position is visited, with no truth and no authenticated binding: another profile (`Profile`), another clock name (`Clock`), a missing or extra parameter key (`ClockParameters`), `epoch` 1 (`Epoch`), `period` 2 (`SamplePeriod`), `unit` `s` (`ClockUnit`), `sequence_authority` `other` (`SequenceAuthority`) and `timestamp_unit` `us` (`TimestampUnit`). | Test (TC-122, TC-1277) |
| FR-043-AC-15 | Through `evaluate_temporal_evidence` over the twin package of FR-516-AC-32 (one clause node, occurrences 7 and 3, different clock rows), two requests with equal positions and valuations, each selecting one occurrence with that occurrence's `binding`, are each evaluated against their own occurrence's clock row, and the results' `subject`s differ only in `occurrence` (FR-526-AC-21); over one occurrence, a request valuing one atom at positions 0 and 1 reads each value at its own position, and withdrawing either value gives a missing valuation located at that position and atom. | Test (TC-1277) |
| FR-043-AC-16 | Each of these single mutations of an otherwise valid evidence request returns `Err(CallFailure::Admission)` with the cause named and no truth or support: an `occurrence` naming no occurrence of the clause node (`occurrence-unknown`, FR-516-AC-33), and a `valuations` or `instance_valuations` entry keyed by an atom the clause's formula does not have (`valuation-atom-unknown`, FR-526-AC-29). Admission failure leaves progress state unchanged. Omitting a valuation the formula needs yields missing-valuation incompleteness, never `false` (FR-516-AC-43). | Test (TC-1277) |
| FR-043-AC-17 | Through `evaluate_temporal_evidence` over one occurrence of `on origin always[0,1] holds(p)` activated at position 0, with a `Complete { through: 1 }` scope of two positions and `p` valued true at position 1, the result is read from the request's valuations alone: `p` valued true at position 0 gives truth `True`, settlement `ClosedScope` and decision support at positions 0 and 1; no value for `p` at position 0 gives no truth and a missing valuation located at position 0 and `p`'s atom, with no instance, never `false`. | Test (TC-1277) |

## Retired and moved criteria

FR-043-AC-15, AC-16 and AC-17 stated the retired native report route
(`temporal::evaluate_v2`, `ValuationEvidence` rows and `Refusal::Valuation`,
deleted with `src/temporal`, QSL-858). They are rewritten above for the evidence
request of FR-516, and each part of the old text is ruled here.

- **AC-15, rows under occurrence keys:** ported. A request selects one
  occurrence; twin occurrences of one node give results that differ only in
  `occurrence` (AC-15, FR-526-AC-21).
- **AC-15, the multiset of repeated rows:** retired. `valuations` is a map
  keyed by atom index, so one position holds one value per atom and
  instance and a repeated row has no request form (FR-526 states the same
  for repeated support).
- **AC-16 `OccurrenceNotDeclared`:** ported as `occurrence-unknown`
  (FR-516-AC-33).
- **AC-16 `OperandNotInFormula`:** ported as `valuation-atom-unknown`
  (FR-516, FR-526-AC-29): a key the formula does not have is read by nothing
  and would change `input_identity` without meaning anything, so it is
  refused.
- **AC-16 `PositionNotAdmitted`:** retired. A value is a member of the
  request position it values, so no request form values a position the
  request does not hold; a position the formula needs and the request lacks is
  an absent value, the missing valuation of FR-516-AC-43.
- **AC-16 `AnchorMismatch`:** retired. The request carries one `anchor` and no
  value carries its own; an anchor naming no request position is the
  `Missing` result of FR-516-AC-23, not a refusal.
- **AC-16 `CaptureInstanceMismatch`:** retired. An instance-bound value is
  keyed by its instance's trigger identity in `instance_valuations` and is
  read only for that instance (FR-524), so no value can claim another
  instance's capture environment; the capture environment is the delivery's
  own `captures`, refused as FR-524's `surplus-capture` when it carries a fact
  the clause does not capture.
- **AC-16 `RevisionMismatch`:** retired. The request carries no per-value
  revision: each position carries an opaque `observation` reference that FSL
  echoes and does not authenticate (FR-516-AC-9). For a caller that carries
  the evidence and progress ledgers, a replayed correction is refused by
  FR-526's `unchanged-input` and predecessor rules and a regressing progress
  assertion by FR-502's ledger; a call without a ledger detects nothing
  across calls, as "Inputs" states.
- **AC-16, an omitted row is missing, never false:** kept (AC-16, AC-17,
  FR-516-AC-43).
- **AC-17, two identical rows and a true row beside a false row:** retired;
  neither has a request form (one value per atom and position).
- **AC-17, the legacy leaf-handle map:** retired; the request has no such
  map.

## Dependencies

- **Upstream**: [FR-042](./FR-042-publish-compiled-protocol-artifacts.md) emits the
  temporal body, clock binding requirement and closed operation graph consumed here.
- **Upstream**: [US-003](../usecase/US-003-evaluate-bounded-state.md) drives honest
  bounded outcomes.
- **Peer**: [FR-044](./FR-044-activate-temporal-obligations.md) owns activation and
  immutable captures; this requirement evaluates only an activated obligation.
- **Peer**: [FR-045](./FR-045-classify-temporal-mapping-support.md) owns
  native-to-TL mapping support classification.
- **Constrained by**:
  [NFR-008](../non-functional/NFR-008-bound-temporal-evaluation.md).
- **Upstream**: [FR-050](./FR-050-publish-authenticated-temporal-artifacts.md)
  emits and strictly reads the `filament.compiled-protocol/2` package whose
  temporal bindings carry the definition identity and revision and clock configuration the `/2`
  entry points authenticate (FR-050-AC-6). A `/1` result retains its clock
  parameters as unauthenticated premises, and no temporal-to-TL correspondence
  may claim them authenticated.
