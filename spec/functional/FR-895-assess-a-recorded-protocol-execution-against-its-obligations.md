---
id: FR-895
title: "Assess a recorded protocol execution against its obligations in replay mode"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-024
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-636
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-893
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-894
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-283
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-059
    type: implements
  - target: ix://agent-ix/filament-specification/FR-737
    type: implements
  - target: ix://agent-ix/filament-specification/FR-247
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-531
    type: references
  - target: ix://agent-ix/filament-contract-ir/FR-358
    type: references
---
# FR-895: Assess a recorded protocol execution against its obligations in replay mode

## Description

In *replay mode*, FSL SHALL assess a recorded execution of a deployed system
against a checked protocol and give one verdict per protocol obligation,
which is FSpec FR-059's conformance assessment. The recording is an FSpec
FR-737 `filament.protocol-recording/1` document. It holds:

- the observed sends, receives, attempts, effects, events, commits,
  compensation attempts and finishes, each bound to a protocol node, a
  role, a protocol instance and its FSpec FR-287 runtime keys;
- each role's local order;
- message correlations;
- clock readings;
- a complete-global-conformance closure record (FSpec FR-247).

A `global-conformance` item that carries a `recording` member (FR-896)
selects replay mode. Replay mode is separate from counterexample replay
(FR-217) and from `finite-replay` (FR-636):

- those two re-execute a trace in the engine's own spelling and decline a
  step the protocol does not enable;
- replay mode reads what a deployed system did, and reports a step the
  protocol does not enable as a violated obligation.

**Admission.** Before any obligation is assessed, the recording is refused
`invalid_runtime_input` when any of the following holds:

| Defect | Detail |
| --- | --- |
| An observation names a role the protocol does not declare | `missing-name`, naming the role and the observation's index |
| An observation names a node the protocol does not hold, or a node of another kind | `missing-name` or `invalid-value` |
| A runtime key is reused with different binding facts | identity contradiction, FSpec FR-058 |
| The recording names another protocol definition key | `invalid-value` |

Each of these is a defect of the recording's correspondence with the
protocol, not behaviour of the system.

**Obligations.** Each obligation below is one verdict: `satisfied`,
`violated` with an FSpec FR-059 cause (`unexpected`, `missing`,
`misordered`, `duplicated` or `wrongly-correlated`) and the observations
that show it, or `pending`.

| Obligation | Satisfied when |
| --- | --- |
| Causal order, one per communication and per observable Message/Effect edge in FSpec FR-059-AC-7's recording scope | the source's observation precedes the target's in the recording's causal order, which is each role's local order joined with the message correlations, never a timestamp |
| Enabledness, one per observation | every causal predecessor of the observed step (ADR-027 CI-1) has an observation in the same protocol instance that precedes it in the recording's causal order; "Enabledness predecessors" below states which steps are predecessors |
| Duplicate effect, one per distinct business-effect key after the first for one exact FR-894 occurrence | always `violated`, cause `duplicated`, with the first and duplicate observations as witnesses (FSpec FR-059-AC-16) |
| Channel premise, one per channel | deliveries respect the delivery policy (FR-894's `duplicate-delivery` only where duplication is admitted, loss only where it is admitted), FIFO order per key value, and capacity and overflow |
| Constraint, one per bound event node | the node's constraint holds over the observed record |
| Control, one per `choice`, `repeat`, `join` and `check` | the case taken has its guard true; a repeat runs within its `max`; a join fires only when its policy holds; a `check` holds |
| Window, one per `await` and compensation | the observed match or attempt falls within its `within` window by the recording's readings of the declaration's clock, the FR-640 configuration naming which clock that is |
| Compensation, one per registration | registration only after the forward effect and never after the commit; attempts within `attempts n`; each outcome in FR-893's partition |
| Requirement, one per distinct claim occurrence bound by `requires temporal` | the clause holds over the recording read as its trace subject, with one verdict rule for both routes. The package route uses the exact admitted occurrence and original package temporal declaration position carried by FSpec FR-464. Both routes apply FR-283 “Finite traces” to the samples, including finite-prefix semantics for infinite-trace, false extension for fixed-sample and event-position, and refusal for profiles requiring timestamped or timed input. A guarded clause none of whose guards is true creates no obligation (FSpec FR-093-AC-6), so it is satisfied when the recording is closed and pending when it is open |
| Identity claim, one per obligation instance of each temporal clause of the package that holds a step identity read (FSpec FR-828) of this protocol | the clause holds over the recording, each observation a position and each read taking the identities the observation's FSpec FR-051 bindings name, each obligation instance bound to one protocol instance by its FSpec FR-287 key (FR-894 "Step identity reads"); `violated` at the first observation where it fails. Every such clause of the package is assessed, requested or not, as every `requires temporal` clause is: declaring a clause that reads this protocol's identities makes it an obligation of the protocol's recordings, so adding one can turn a recording's `proved` into `refuted` |
| Closure, one per protocol instance | `finish` is observed and the closure record is `closed` with every required premise (FSpec FR-059-AC-5) |

FSpec FR-059-AC-7 owns the recording edge scope: communication and checked
Message/Effect-edge obligations remain separate, including equal public
projections. Sequence, branch and join wiring adds no separate recording
causal rows or synthetic observations; enabledness and control retain those
predecessor obligations. FR-990 owns publication order after assessment.

**Duplicate business effects.** For each instance, effect node, thread
path and occurrence ordinal, repeatedly choose a causally minimal
remaining effect observation, breaking ties by the least FSpec FR-287
business-effect identity. Project causal reachability through other observations onto
the occurrence. A cycle upstream of all its effects cannot suppress the
duplicate rows. The first selection supplies the first witness. Each
subsequent distinct key adds one `duplicate-effect` obligation and one
FR-894 fact paired with that same first witness. Both carry indices into
the supplied recording array, including when a retained prefix has a
compact local array. Refuse retention if a required index has no mapping.
Each structured business-effect reference, even a singleton, requires a
nonempty authority, kind `business-effect` and nonempty identity bytes.
Scalar fixture keys retain their nonempty text. Equal replay counts once.
Reuse of one key with conflicting binding facts
is an identity contradiction under FSpec FR-737, refused before assessment.

**Causal order and misorder.** The recording's causal order is the
transitive closure of each role's local order joined with the message
correlations (FSpec FR-737), and nothing else: the position of an
observation in the `observations` array never orders it, and a receive
listed before its send in the array, with no other relation between them,
is conforming. A pair of observations that lies on a cycle of that relation
is misordered: when the target of a communication or edge precedes its
source through local order and some other correlation, while the
correlation itself orders the source first, the pair's causal-order
obligation is `violated` with cause `misordered`, naming both observations.
No native prefix covers a cycle (Covering prefix), so the item is declined
`incomplete-input` with every obligation row kept, and publishes no
`trace_position` or counterexample. A cycle is the only way two
observations can be out of causal order, because a relation with no cycle
always has an order consistent with it.

**Pending, never passed.** An obligation whose deciding observation is not
in the recording is `pending` while the closure record is not `closed`, and
`violated` with cause `missing` once it is `closed`. A recording that stops
early therefore leaves its undecided obligations `pending`. An obligation is
never `satisfied` by the absence of a violation, so a channel premise stays
`pending` while the closure record is not `closed`, unless a violation has
shown.

A requirement obligation whose `requires temporal` clause is inactive over
the recording, every activation guard false so the clause creates no
obligation (FSpec FR-093-AC-5, AC-6), SHALL be `satisfied` on a `closed`
recording and `pending` on an open one, and an item that settles `proved`
on a `closed` recording stays `proved` with it. This is not satisfaction
by the absence of a violation: for an inactive clause the `closed` closure
record is the deciding evidence, because it asserts that the recording is
complete, so no further observation can make a guard true and no
activation can occur. An open recording has no such evidence, since a later
observation could still activate the clause, so the obligation stays
`pending` there.

**Compensation registration.** Each admitted compensation registration is one
`compensation` obligation, identified internally by its exact registration
key and admitted compensation definition. Its public `node` is the forward
effect node and its `instance` is the protocol instance. Replaying the same
complete registration identity creates no second entry; a second admitted
definition for one effect creates a separate entry. Reusing a registration
key with different binding facts is an FR-737 identity contradiction and
refuses the recording before any verdict. The registration key and the
registry's `created` flag are not published.

**Definition-qualified raw identity.** Compensation-attempt evidence, when
present, SHALL be exactly `{definition}`, using the actual original checked
compensation declaration identity already carried by activate/recovery. It is
required when more than one checked definition applies to the observation's
actual checked forward effect, even if the opaque registration labels differ.
Omission is permitted only when the original checked owner proves exactly one
applicable definition; an explicit invalid definition never falls back to it.
Activate and recovery keep their required existing evidence shapes.

For all three kinds, FSL SHALL admit evidence shape, exact structural definition
resolution in the actual selected source/package protocol and applicability to
the actual checked forward effect before any verdict, retained assessment/rows,
safe projection or native prefix factory. Missing required evidence or definition
refuses `invalid_runtime_input`/`missing-member` at its actual observation member;
malformed structural identities retain the original shared key-reader typed
error and available category-member locus: `Shape` names the definition root;
`Package`, `Path` and `Ordinal` name its corresponding existing member; `Key`
preserves its available `EmptyPackage`, `EmptyPath` or `OrdinalOutOfRange`
member attribution. The reader carries no nested failing array index, so this
rule promises none and requires no rescan, second parser/walker or dependency
change. Allocation/admission failures retain their original typed owner.
Foreign, unknown or same-protocol wrong-effect definitions refuse
`invalid_runtime_input`/`invalid-value` at `/observations/<i>/evidence/definition`;
extra evidence fields retain closed-shape `invalid-value` at the actual member.
These ordinary raw refusals retain no assessment/rows. This deliberately moves
foreign/effect-inapplicable activate/recovery definitions to ordinary admission,
rather than preserving the former post-raw retained-row boundary.

The raw grouping scope SHALL include the original workflow key, actual admitted
checked definition, opaque registration label and actual registration/effect
generation. A compensation attempt retains its supplied attempt key inside that
same scope; `retry_of` resolves only inside that definition-qualified registration
lifetime. The one actual business-effect observation applies to all checked
definitions for its effect without duplication or per-definition relabeling.
Attempts and recoveries join only their admitted definition and registration
scope, never a same-effect definition/label cross-product. Equal complete
qualified keys and equal admitted facts replay once with the first original
representative; different facts retain the existing first-differing-member
contradiction, including outcome precedence. The same labels under another actual
definition are distinct subjects, not replay or a contradiction. A native ordinal,
last activation, label convention, offered transition or rendered name supplies
neither declaration qualification nor an actual generation.

After raw qualification, a wrong genuine native template, registration, thread,
generation, checkpoint, trigger, record or capture SHALL remain the exact
post-raw lifecycle-evidence refusal with the same actual admitted assessment and
funded safe rows, not a reassignment to another definition. Original resource,
allocation, unavailable-owner, poison and cancellation failures retain their
actual typed owner and phase. Direct raw calls retain ordinary original checked
admission without acquiring native proof authority; genuine-package resolution
uses its actual held declaration/template owners, never source reconstruction.

The entry's `witness` contains the registering effect observation, followed
by that registration's compensation-attempt and recovery observations in
observation order, followed by its selected commit observation when one was
observed. It carries this evidence for every verdict. Replaying the same
complete registration identity adds neither an entry nor a witness index.
Each compensation-attempt observation SHALL supply its original FR-236
`outcome`: `successful`, `failed`, `timed-out` or `pending`. Missing labels
refuse `invalid_runtime_input`/`missing-member`; another spelling refuses
`invalid_runtime_input`/`invalid-value`, naming the observation before verdicts.
The first admitted effect remains first and the selected commit remains last
even when their array indices precede or follow the middle segment differently;
only the distinct attempt and recovery representatives in that middle segment
are merged by numeric observation index. This presentation order SHALL NOT add
causal edges to the independent `local_order` and correlation relation.

For an entry with no violation shown, absence of its registration,
forward-effect, compensation-effect or selected-commit input is `pending`
while the closure record is not `closed`; `awaiting` names the missing inputs
in that order. A closed entry has no `awaiting`: absence means the observation
did not occur, so the ordinary closed rule decides the entry. In particular,
a closed recording with a forward effect and no activating failure, commit or
compensation is an untriggered registration and is `satisfied`; the same
history while open is `pending`. Missing recovery state remains its separate
FR-057-AC-4 case and does not add an `awaiting` value.

A compensation entry publishes ordering and retry violations, when present,
in this order and without repeats: `registration-after-commit`,
`compensation-before-forward-effect`, `compensation-after-commit`,
`retry-bound-exceeded`. The first three make its cause `misordered`; when only
`retry-bound-exceeded` is present its cause is `unexpected`. An over-bound
attempt is not a duplicate effect. A commit other than the compensation's
selected commit, or `commit never`, adds no after-commit violation. A
compensation limit reached during assessment settles the item `incomplete`
with `limit-reached`; the refused observation adds or changes no entry.

**Result.** The item settles with the FR-360 labels:

- `proved`, basis `closed-scope`, when every obligation is `satisfied`;
- `refuted` when any obligation is `violated`. An observation-decided
  counterexample is the shortest prefix of the recording in causal order that
  contains the deciding observation, the first violating one, and every
  witness of the decisive obligation, and in which that obligation is
  `violated`. Its FSpec FR-351 record's `trace_position` is the deciding
  observation's actual array index within the retained counterexample
  recording. A closed-absence
  decision follows the rule below;
- `inconclusive`, cause `open-history`, otherwise.

**Covering prefix.** A covering prefix is the native prefix supplied as
`lifecycle` and admitted by the original source or package system (FSpec
FR-737 "Closed scope and causal coverage" and "Lifecycle prefix and final
horizon", FR-059 "Recovery authority"). Every step is enabled from its
predecessor state. Its bindings map every relevant admitted observation to a
step of matching kind, node, role instance and record, in an order consistent
with local order and correlations. A step with no observation is a structural
settling or control step with no lifecycle, capture or summary-authority
change. The horizon is `N`, the original observation count, and `L`, the prefix
length. Without a covering prefix the item is declined `incomplete-input` and
keeps its exact obligation rows; the labels above apply only to an item with
one. Observations are never omitted or reordered to obtain one. A prefix of
fewer than `N` observations has no authority.

The record lists every obligation's verdict, with FR-893's outcome facts
and FR-894's duplicate kinds. Every causal-order verdict, `satisfied` or
`violated`, names its two observations as `witness` `[receiving, sending]`.

**Recording index scopes.** When the counterexample retains a compact causal
prefix, its published position and the FR-351 `trace_position` SHALL name the
deciding observation's index in that prefix's `observations` array, not its causal
rank. The original recording assessment's position, obligation witnesses and
compensation-attempt indices SHALL remain in the original assessed recording's
array scope. The producer SHALL retain the actual ordered kept-original-index
association privately and explicitly translate the counterexample position and
every observation-index reference carried by the projected recording into the
compact array scope. This includes retained local-order, correlation and lifecycle
bindings and any existing observation-indexed selection/workflow binding supplied
with public replay; their checked identities and native transition identities
remain unchanged. Original-context validation SHALL verify that translation
against the actual original assessment and admitted prefix.
The public raw replay reader SHALL assess the supplied compact recording in its
own array scope; neither
supplied metadata nor a claimed original position confers the private original
association. No new wire index, sparse array, full-recording fallback, default
position or implicit renumbering supplies it. Closed-absence decisions keep their
absent position under the rule below.

**Closed-absence counterexamples.** When a refutation is decided by missing
evidence under that obligation's existing closed-recording rule and has no
deciding observation, the producer SHALL retain the actual deciding obligation,
its `missing` cause, empty witness and actual closing evidence. Missing Finish
requires the declared Finish and complete closure scope; a missing window-clock
reading follows the window rule, which requires a closed recording and does
not acquire the Finish rule's complete-scope prerequisite. An open counterpart
remains pending. Native lifecycle coverage is independent of these verdicts:
complete coverage of a live instance's observed event prefix need not include
Finish and does not turn a missing Finish into an input error.

The separating witness SHALL omit `trace_position` for exactly this decision
with no observation position. Its deciding element is the canonical identity
of the actual checked obligated node, including the declared Finish for its
absence or the actual await/compensation subject for a missing clock reading.
The producer SHALL retain that checked association before publication sorting,
including for aggregate obligation rows; a rendered row, protocol definition,
recording label or another observation supplies no substitute node or position.
If that actual binding is unavailable, the producer SHALL retain the typed
unavailable boundary rather than publish a substitute witness. Its value path
copies the caller's assessed root with empty `steps`; inapplicable quantifier,
collection index and comparison components remain absent.

The counterexample SHALL retain the closed causal scope that establishes that
absence, including its actual closure and premises. For a batch absence that
scope is the final observation prefix, not a default whole-wrapper replacement
for an unavailable position. Observation-decided counterexamples retain their
actual shorter prefix when applicable. The existing recording fields may be
re-encoded from admitted typed values with exact semantic identities and original
observation-index associations; input whitespace, escape and numeric token
spellings are not retention requirements. Original-byte duplicate, header and
identity admission still precedes retention. No sparse observation array, new
index wire, closure observation, index zero or prefix-length sentinel is added.
Replay SHALL check the actual decisive checked subject, absence prerequisites,
closed causal scope and optional position, rather than accept `refuted` plus
an absent position alone.

**Enabledness predecessors.** Each rule below is one requirement.

1. A `sequence` SHALL supply every earlier step of that sequence as a
   predecessor, whatever the step's role or kind (message, `event`,
   `attempt`, `effect`, `commit`), including the steps of earlier nested
   `sequence` siblings. A `recommend` step of another role that this rule
   supplies, an earlier sibling or a step of an earlier nested `sequence`
   sibling, is not a predecessor when no correlated message from that role
   to the step's role is observed in the step's instance. A `recommend` step
   changes no state and sends no message (FSpec FR-822), so no recording can
   order it against another role's steps. Lifecycle matching still requires
   its occurrence (FSpec FR-737-AC-17). A `recommend` step that a `choice`,
   `parallel` or `repeat` supplies under the rules below stays a predecessor.
2. An earlier `choice` SHALL supply the case actually taken, as its `case`
   observation and the steps of its body, and no untaken case.
3. A `choice` with no observed case SHALL leave the verdict undecided, as an
   unobserved predecessor does.
4. An earlier `parallel` under `join all` SHALL supply the steps of every
   branch.
5. An earlier `parallel` under any other join SHALL supply the steps of the
   branches whose steps were all observed causally before the step, when
   the join is reached by those branches (rules 19 to 23); a branch that finishes
   after the join, as `outstanding continue` allows (ADR-027 ST-7), is not a
   predecessor. Until the join is reached, the steps of every branch are
   predecessors.
6. The assessment SHALL treat the steps of one `parallel` branch as unordered
   against those of a sibling branch.
7. Within a `repeat`, a step of one iteration SHALL have as predecessors the
   steps before the `repeat` and the earlier steps of the same iteration, the
   n-th occurrence of a step answering to the n-th occurrence of its
   predecessor.
8. An earlier iteration's steps SHALL neither be required by nor satisfy a
   step of a later iteration.
9. A `choice` in an iteration SHALL supply the case taken in that iteration.
10. A step after a `repeat` SHALL have as predecessors the steps before the
    `repeat` and every step of the last iteration begun causally before the
    step, taking for each `choice` in it the case taken in that iteration.
11. A `repeat` run zero times SHALL supply no predecessor.
12. An iteration begun concurrently with the step, or after it, SHALL NOT be
    a predecessor of the step; it is judged on its own steps.
13. A step after a `repeat` SHALL have as predecessors the steps of the
    `exhausted` path when that path ran.
14. An `exhausted` step SHALL have as predecessors the steps of the last
    iteration; the `exhausted` path is an alternative exit that runs once
    after the last iteration, not part of an iteration (ADR-027 FO-1).
15. The assessment SHALL treat `await` siblings as unordered, so none is a
    predecessor of another.
16. A predecessor never observed SHALL leave the verdict `pending` while the
    closure record is not `closed` and make it `violated`, cause
    `unexpected`, once it is `closed`.
17. A predecessor observed but not ordered before the step SHALL make the
    verdict `violated`, cause `unexpected`, at once: with prefixes in causal
    order no later observation can order the two.
18. A predecessor the step itself causally precedes SHALL make the verdict
    `violated`, cause `unexpected`, at once.
19. Under `join all`, the assessment SHALL take the join as reached when every
    branch has finished causally before the step.
20. Under `join any`, the assessment SHALL take the join as reached when one
    branch has finished causally before the step.
21. Under `join quorum(n)`, the assessment SHALL take the join as reached when
    `n` branches have finished causally before the step.
22. Under `join predicate(f)`, the assessment SHALL take the join as reached
    when `f`, applied to the completion of the joined branches finished
    causally before the step, in their sorted label order, is true (FR-218
    "Predicate joins").
23. The assessment SHALL NOT count a branch the step runs in as finished.
24. The assessment SHALL refuse a protocol whose predicate join names more
    than 10 labels, as `stage_limit_exceeded`/`work-budget-exceeded` with the
    fact `predicate-join-label-bound`, naming the join and the bound, before
    it evaluates any predicate.
25. The package route SHALL assess a protocol that holds a `parallel`,
    including a predicate join, using its admitted controls and checked
    function body, with the same verdicts and evidence as the source route.
    It SHALL preserve rules 19–24, including the ten-label bound, and
    FR-206-AC-11's predicate evaluation semantics without requiring source.
26. A step of a branch of a `parallel` under `outstanding cancel` SHALL make
    the verdict `violated`, cause `unexpected`, when an observation of a step
    after the `parallel`, which needs its join, or of `finish`, in the same
    protocol instance, causally precedes it: the join step cancels the
    running branches and a cancelled thread takes no further step (ADR-027
    ST-7).
27. A step after the `parallel` that lies in the body of a `repeat` the
    `parallel` runs in SHALL count toward rule 26 only when it runs in the
    same iteration of that `repeat` as the cancelled step, for each such
    `repeat`.
28. The assessment SHALL take the iteration of a step in the body of a
    `repeat` only from a step that runs exactly once in every iteration: a
    step on the body's main sequence, not under a `case`, a `parallel`
    branch or another `repeat`, that lies at or before the step in program
    order. The iteration is the number of observations of such a step
    causally at or before the step. A such step of another role is causally
    before the step in every recording that satisfies the step's
    enabledness, so it never makes the count read low.
29. The iteration of a step SHALL be not determined when no such step lies at
    or before it in program order, when such a step was not observed at or
    before it, or when such steps give different counts.
30. Observations of steps in a `case`, a `parallel` branch or an inner
    `repeat` SHALL NOT count toward an iteration.
31. The assessment SHALL NOT count a step toward rule 26 when either
    iteration is not determined: a missed violation, never a false one.
32. A step of a branch of a `parallel` SHALL NOT be made `violated` for the
    cancel when no such observation precedes it, though the join's policy
    holds, because the join step may fire at any later point (ADR-027 CI-3).
33. A step of a branch of a `parallel` under `outstanding continue` SHALL NOT
    be made `violated` for the cancel.
34. For every `repeat` the checked-package recording reader admits, the
    package route SHALL apply the same lifecycle binding, iteration and
    closure rules as the source route. A conflicting delivery binding
    retains the later binding's refusal and the actual closure evidence.


**Incremental assessment.** An assessment session takes the recording's
observations one at a time and, after each, gives the assessment of the
prefix of the observations taken so far (FSpec FR-059-AC-4). Prefixes are
formed in the recording's causal order, the topological order of each role's
local order joined with the message correlations, ties broken by array
position; an observation's position in the `observations` array never orders
it. A prefix keeps the local order and correlations among its own
observations and has closure `open`, since further observations may arrive;
only the last prefix carries the recording's own closure record. A prefix
holds the activated population of the protocol instances it has begun, so
every prefix of an admitted recording is itself admissible. The last
prefix's assessment equals the batch assessment. An obligation `violated` in
one prefix is `violated` in every later prefix: a verdict changes only from
`pending` to a decision, or from `satisfied` to `violated`, never from
`violated`. If a prefix is nevertheless refused, the whole item is refused
`invalid_runtime_input`, with the cause of the refusal and the `prefix`
index in its detail. FR-896's `assessment` member selects the session on an
item.

**Stream assessment.** The same rule bodies serve an open-ended stream of
observations (FR-644 "Protocol obligations"). A *stream* gives the observations
one at a time in arrival order and keeps the recording of what it has admitted.
After every admitted observation the session assesses that recording with
closure `open`, and it reaches the recording's own closure only through an
explicit closure record.

- *Links point backwards.* Each role's local order is the arrival order of that
  role's observations. A receive names its send with `correlates: k`, `k` the
  stream index of an observation already admitted. A record whose `correlates`
  names an observation not yet admitted, or itself, is refused for that record
  only, `invalid-value` at `/correlates`, and leaves the state unchanged; the
  producer resends it after the send. A receive without `correlates` is an
  uncorrelated receive, reported as a finding exactly as the finite assessment
  reports it. The admitted set is therefore always causally closed, every
  intermediate recording is a causal prefix of the final one, and the
  monotonicity of "Incremental assessment" holds: `violated` is final,
  `satisfied` may become `violated`, nothing returns to `pending`. A causal
  cycle (FR-895-AC-2) cannot be formed by a stream.
- *Per-record refusal.* A record the admission checks refuse is refused alone and
  the stream continues, because the state before the record is already an
  admissible recording. "A refused prefix refuses the whole item" stays the
  rule for a finite incremental item.
- *Equivalent evidence.* A stream S and a finite recording R are equivalent when
  (1) S's admitted observations, in admission order, are a causal topological
  order of R's observations, (2) they have the same local orders, correlations,
  closure record and lifecycle, (3) rows are compared after mapping S's
  admission indices to R's array indices, and (4) every role's `local_order` in
  R lists all of that role's observations as one total order: a recording whose
  local order for some role is partial has no stream equivalent, because a
  stream makes each role's arrival order total.
- *Settled rows.* A row is settled when its verdict is `violated`, and every row
  is settled once a `closed` closure is admitted. Otherwise a row is provisional.
  A duplicate effect's stream identity is its second witness, the duplicate
  observation's admission index. That observation remains a duplicate as
  the stream grows. When a newly arrived independent effect becomes first,
  emit the revised evidence for each affected duplicate. Replace the prior
  row for that index and keep the verdict settled. Typed subscribers also
  receive replacements when only the FR-990 publication rank changes, so
  sorting their retained rows yields batch order. FR-644 emits command
  events only for changes visible in the serialized row.
- *Retention.* `monitor.retained_positions` bounds the admitted observations
  (FR-643's consequence): the record that would exceed it is neither retained nor
  refused, the session settles `incomplete` with the limit record `{limit: "node
  count", value, setting: "monitor.retained_positions"}`, and later records change
  nothing. Each observation record is bounded by `observation.input_bytes`; an
  oversized record is refused for that record alone with `stage_limit_exceeded`
  naming that setting.
- *Cancellation.* A fired `Cancel` ends the session with the cancelled cause and
  the admitted state unchanged; no row is made up. A cancel observed inside a
  requirement clause's evaluation ends an assessment the same way, finite or
  stream.
- *Certification.* A stream decision publishes the certification finite recorded
  conformance publishes: the stream settles through the finite recording
  item over the recording of its admitted evidence, whose native lifecycle
  qualification alone can prove, so a `proved` result is `Uncertified` and
  nothing reports `Certified`. There is no stream checker.
- *Cost.* Each step re-runs the whole-document rule bodies over every retained
  observation, so a stream of n observations costs at least O(n²); the bounds
  above are the only limits.
Prefix rows name observations by their original-array indices, as the original
assessment's witnesses do under "Recording index scopes". An intermediate
prefix has no covering prefix, so it is declined `incomplete-input` with its
rows; only the last prefix can carry authority.

### Decision: a recording is evidence, so a deviation is a finding, not an input error

A recorded run of a deployed system is evidence about that system. When the
system received a message before it was sent, or sent a message the
protocol does not allow, that is what the user needs to learn. Declining the
input would hide it. FSL therefore refuses a recording only when it cannot
be read against this protocol at all: an undeclared role, an unknown node,
or a contradictory key. Everything else becomes a verdict on a named
obligation. One verdict per obligation, rather than one per recording, tells
the user which promise was broken. `pending` keeps an open recording from
looking like success, which FSpec FR-059-AC-3 requires.

## Behavior

### Native recording-prefix ownership admission

1. When the original selected recording operation retains an authentic initial `ProtocolState` or a matched successor's `ProtocolState` and `ProtocolTransition` for lifecycle assessment, FSL SHALL admit that projection's owned logical footprint against the operation's **original cumulative native-join `Storage` allowance**, before transferring those objects into the retained prefix. Ownership inspection SHALL spend that same original native-join `Work` allowance before its inspections. The operation SHALL retain the original ReferenceBudget, identity limits, cancellation handle, configured limits and already admitted spend. This subsection grants no reset, implicit resume, refund, replacement ledger, new setting or fresh engine execution.

2. The logical footprint SHALL count one unit for each retained top-level state/transition row, each owned container, each initialized sequence/set element or map entry, each separately owned Box and each retained shared handle. Independently owned child containers and payload buffers add their own units. An inline scalar/record field is covered by its containing row/element; optional inline fields and scalar machine words add no container charge. Every owned text or binary buffer SHALL additionally count its byte length. An empty owned container/buffer counts its container unit; spare capacity and allocator overhead add no logical units. Static strings and borrowed fields add no storage. A tuple map entry counts once as the entry, with its separately owned key/value payloads counted by their own ownership rules; do not count its inline key/value fields again.

3. An owned mathematical Integer component SHALL contribute one scalar payload unit plus `ceil(magnitude_bits / 8)` logical bytes, including inline integers, with zero's existing bit length of one. Rational components are numerator and denominator; Decimal components are the stored representation coefficient and the separately stored normalized coefficient; Quantity contributes its magnitude components and owned compound-unit term container/entries/exponents. This is the existing native logical-magnitude convention, not a claim that a copy or decimal conversion occurred. Native representation caches, host limb padding and capacity add no units. No lazy numeric image SHALL be materialized to inspect this footprint. Original scalar representation/magnitude policy still applies wherever its existing owner requires it.

4. A moved Text SHALL count its original payload buffer, source-literal spelling when present, and only an actually separately owned normalized retained buffer. `retained_storage() == None` contributes no second payload. A moved Reference SHALL count its owned universe Box, its structural NodeKey handle, its owned effective-identity chain container/entries/text and its object-id text. NodeKey descendants remain shared and SHALL NOT be traversed. A direct enum member counts its NodeKey handle and owned case text. ClockReference counts its universe Box/NodeKey handle and owned place text. A direct owned ValueType, if actually present in retained material, uses the same shallow ownership rule for its owned scalar bounds, enum/effective-identity/unit payloads; its Arc-backed nested type is one handle.

5. Each immutable shared handle SHALL count once at each retained occurrence and SHALL terminate ownership inspection at that handle. This applies to Exact Option/Composite/Union/Collection/Map payloads, Population handles, nested Arc ValueTypes, structural NodeKey storage, model population/object Arc graphs, `Enc::Shared` and the model key memo. The rule is independent of strong count, pointer equality, payload equality and depth. A sole surviving Arc remains a shared representation for this logical tariff. No descendant traversal, graph-wide dedup table, `Arc::make_mut`, clone or materialization SHALL be introduced to calculate the charge. Actual copy-on-write performed later remains charged by its original owner before copying.

6. A state row SHALL include all its directly owned material, including its ModelSimState's population-map keys/Arc handles, extents, provenance/anchor/effect data, protocol instances, captures, environments, thread paths, pending accesses/reads, roles, loops, queues/entry byte buffers, pending sends, registrations/attempt facts/compensating threads, initial findings and memory component. A transition row SHALL include all its directly owned fields, including optional binder record, removed queue data, send record, carried memory text, actor, visibility/access/race data, children, flow and message/delivery/effect identities. Canonical identity projection alone SHALL NOT stand in for ownership inspection: nonidentity reporting fields also own storage. Owned Enc/JSON tree containers and strings are included; shared Enc payloads terminate inspection as in rule 5.

7. Transfer policy SHALL be by retained ownership occurrence, not allocation occurrence. First transfer from engine initial/expansion output to a prefix checkpoint incurs the complete shallow logical row footprint even when Rust moves it without allocating. Earlier engine evaluation/copy/physical-allocation charges do not discharge this projection-retention charge. Once admitted, moving **that same retained row** between the prefix's own containers or borrowing it for coverage/read-back adds no second row-footprint charge. Each new container/entry/handle introduced by such a move still incurs its own charge. A genuinely copied row or a second retained checkpoint row incurs a complete row charge, even if content/key matches another; shared descendants remain handles. Genuine equal observation replay that adds no native checkpoint adds no state/transition row. No value equality, allocation address or host-dependent pointer identity selects a discount. No later drop refunds spend.

8. The prefix SHALL admit its position/transition containers and initialized entries, full-key buffers, separately created Arc allocations/handles, matcher buffers, original reader/writer arenas and ownership-inspection task storage **before** their allocation, initialized append or retention. A buffer's first ownership counts one container; subsequent appends count newly retained bytes/elements, including appends within spare capacity, without rebilling its already admitted prefix. Reallocation preserves prior logical ownership; its actual full-capacity native reservation retains the original physical-allocation policy and failure. No universal capacity-to-logical-storage conversion is introduced here. A key moved from its already admitted output buffer into its admitted Arc wrapper is the same buffer and adds no second byte charge. Each separately owned key copy does. Existing key/result callbacks retain their original caller units and purposes; temporary scratch never becomes emitted-result work merely to fund it.

9. Before inspecting a retained struct/enum or a child container entry, the ownership visitor SHALL admit one Work unit for that visit. Before reading a dynamic buffer's borrowed length or a scalar/identity component's borrowed ownership metadata, it SHALL admit one Work unit for that metadata visit. Repeated physical inspections spend again; already charged inspection is not repeated solely for a second estimator. Reading a borrowed length does not scan/copy its bytes and SHALL NOT be reported as byte-copy work. Any actual string comparison/scan, identity writer or numeric operation retains its original work schedule in addition to this visitor's inspections. Traversal order is declared field order and the container's existing iterator/index order. The visitor SHALL poll the original Cancel at admission boundaries and before advancing each owned-entry loop. It SHALL check the next logical charge before the corresponding ownership transfer; a denied inspection performs no inspection and a denied retention publishes no retained prefix.

10. The selected Sc component SHALL contribute **zero dynamic ownership units**: ScComponent is empty and its inline marker is covered by its state row. Its owner SHALL inspect no serialization to establish that constant. The full canonical protocol key still retains Sc's unchanged encoded member. Another memory mode SHALL remain explicitly unsupported for this prefix until its actual selected owner supplies a funded shallow ownership hook; the factory SHALL NOT substitute Sc or call `MemoryModel::retained_component_bytes`'s allocating default as an inspection shortcut.

11. The first original unpaid charge, poison, cancellation, checked counter/size overflow or native allocation refusal SHALL stop the projection with its existing typed owner cause, original configured bound/attempt/locus and admitted prefix. A later Cancel SHALL NOT overwrite an already latched admission or physical failure. No failed prefix or partial ownership scan confers lifecycle authority. Native `Storage` logical units SHALL NOT replace, offset or reset FR-255's separate `analysis.retained_bytes` length/fixed-entry formula, engine/model/evaluation limits, semantic result accounting or physical reservation policy. The prior incomplete-input/raw-row behavior remains the lifecycle-publication boundary, not a fabricated complete prefix after a resource stop.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-895-AC-1 | A closed recording of the FR-636 order fixture (`Placed`, `Got`, `Ship`, `finish`) in which every obligation holds settles `proved`, and every obligation's verdict is `satisfied`. | Test (TC-2530) |
| FR-895-AC-2 | Over the order fixture extended with a channel `Tell` from `Seller` to `Buyer` (`Seller` sends `Note` after `Got`, `Buyer` receives it as `Heard` before `Placed`), a closed recording whose observations are `Got` (0), `Note` (1), `Heard` (2) and `Placed` (3), with local order `Seller: [0, 1]`, `Buyer: [2, 3]` and correlations `3 → 0` and `1 → 2`, puts `Placed` and `Got` on a causal cycle: the causal-order obligation of `Placed`/`Got` is `violated`, cause `misordered`, naming observations 3 and 0 as `witness` `[0, 3]` (receiving, then sending). No native prefix covers a causal cycle (Covering prefix), so the item is declined `incomplete-input` with every obligation row kept, and publishes no `trace_position` or counterexample. | Test (TC-2530) |
| FR-895-AC-3 | The AC-1 recording cut after `Got`, with closure `open`, leaves the `choice` control and closure obligations `pending` and settles `inconclusive`, `open-history`, never `proved`. The same cut with closure `closed` makes them `violated`, cause `missing`. | Test (TC-2530) |
| FR-895-AC-4 | A recording that names a role `Courier` the protocol does not declare is refused `invalid_runtime_input`/`missing-name` naming `Courier` and the observation's index, before any verdict. | Test (TC-2531) |
| FR-895-AC-5 | Over the AC-2 protocol, a recording in which `Seller` sends `Note` on `Tell` before any `Got` is observed, a point where the protocol enables no send of `Seller`, gives that observation's enabledness obligation `violated`, cause `unexpected`. No native prefix covers that send (Covering prefix), so the item is declined `incomplete-input` with the row kept. | Test (TC-2531) |
| FR-895-AC-6 | A compensation `within [0, 120]` on clock `c`, whose recorded first attempt has a reading of 130 on `c`, gives the window obligation `violated`. With the reading absent and closure `open`, the obligation is `pending`. Batch and incremental assessment of each recording give equal verdicts. | Test (TC-2531) |
| FR-895-AC-7 | The closed AC-1 recording with `Got` listed before `Placed` in its `observations` array, its local orders and correlations unchanged (the `Placed` to `Got` correlation being the only relation between the two), has no causal cycle: every obligation is `satisfied`, the item settles `proved`, and the verdicts equal those of the AC-1 recording. | Test (TC-2815) |
| FR-895-AC-8 | The AC-1 protocol with a `requires temporal` clause activated `on each` under a guard that is false at every observation of AC-1's recording (an `eventually` over an order total above any the recording holds), gives the clause's requirement obligation `satisfied` and the item `proved` when the closure is `closed`; the same recording with closure `open` gives that obligation `pending` and the item `inconclusive`, `open-history`, never `proved`. | Test (TC-2530) |
| FR-895-AC-9 | Over the AC-2 protocol, the closed recording `Placed`, `Got`, `Note`, `Heard`, the `yes` case and `finish`, with `Seller`'s local order `Got`, `Note`, `yes`, `finish`, `Buyer`'s `Placed`, `Heard` and correlations `Placed` to `Got` and `Note` to `Heard`, has every step's predecessors observed before it: `Note`'s enabledness obligation is `satisfied` and the item settles `proved`. | Test (TC-2531) |
| FR-895-AC-10 | The AC-9 recording with `Seller`'s local order changed to `Note`, `Got`, `yes`, `finish`, so `Got` is observed but comes after `Note`, gives `Note`'s enabledness obligation `violated`, cause `unexpected`, and the item declined `incomplete-input`, never `proved`; listing `Got` earlier in the `observations` array changes nothing. | Test (TC-2531) |
| FR-895-AC-11 | The raw incremental assessment of the AC-9 recording gives `inconclusive` for each of its first five prefixes and `proved` for the last, which equals the batch assessment. The raw incremental assessment of the AC-10 recording gives `inconclusive` for the first prefix and `refuted` for the rest, `Note`'s enabledness `violated`, cause `unexpected`, from the second prefix on (`Placed` is observed and not ordered before `Note`), and the last prefix equals the batch assessment. In an `incremental` item, a prefix shorter than the recording has no covering lifecycle, so it is published declined `incomplete-input` with the same obligation rows, and the last prefix is the item's own assessment (Covering prefix). | Test (TC-2531) |
| FR-895-AC-12 | Over the order fixture with a `Tell` channel, `Dropped` sent in case `no`, `Told` sent in case `yes` and `Note` sent after the `choice`, the closed recording `Placed`, `Got`, the `yes` case, `Told`, `Note`, with `Dropped` never observed, gives `Note`'s enabledness obligation `satisfied`: only the case taken supplies predecessors. | Test (TC-2531) |
| FR-895-AC-13 | The AC-12 recording without `Told` gives `Note`'s enabledness obligation `violated`, cause `unexpected`. | Test (TC-2531) |
| FR-895-AC-14 | Over the order fixture with, before `Placed`, a `parallel` of events `L` and `R` of `Buyer` under `join all`, the closed recording `L`, `R`, `Placed` in `Buyer`'s order gives `Placed`'s enabledness obligation `satisfied`. | Test (TC-2531) |
| FR-895-AC-15 | The AC-14 recording without `R` gives `Placed`'s enabledness obligation `violated`, cause `unexpected`; a closed recording holding `R` alone gives `R`'s enabledness obligation `satisfied`, since sibling branches are unordered. | Test (TC-2531) |
| FR-895-AC-16 | Over the order fixture with `Placed`, `Got` and the `choice` in a `repeat` of at most two iterations, the closed recording `Placed`, `Got`, `Placed`, `Got` with correlations of each `Placed` to the following `Got` gives the second `Got`'s enabledness obligation `satisfied`. | Test (TC-2531) |
| FR-895-AC-17 | The AC-16 recording without the second `Placed` gives the second `Got`'s enabledness obligation `violated`, cause `unexpected`, although the first iteration's `Placed` precedes it. | Test (TC-2531) |
| FR-895-AC-18 | Over a protocol whose `run` sequence holds the event `Start`, two `await`s `W1` and `W2` after it and the event `End`, the closed recording `Start`, `W2`'s matched event, `End`, with `W1`'s matched event never observed, gives `W2`'s matched event and `End` enabledness `satisfied`: `await` siblings are unordered and supply no predecessors. | Test (TC-2531) |
| FR-895-AC-19 | The AC-18 recording without `Start` gives `W2`'s matched event and `End` enabledness `violated`, cause `unexpected`. | Test (TC-2531) |
| FR-895-AC-20 | Over the AC-16 protocol with an event `After` of `Seller` after the `repeat`, the closed recording `After` alone (zero iterations), and the closed recording `Placed`, `Got`, `Placed`, `Got`, `After` with each `Placed` correlated to its `Got`, give `After`'s enabledness obligation `satisfied`. | Test (TC-2531) |
| FR-895-AC-21 | The closed recording `Placed`, `Got`, `yes`, `yes`, `After`, whose last iteration lacks its `Placed` and `Got`, gives `After`'s enabledness obligation `violated`, cause `unexpected`, although the first iteration's `Got` precedes it; the same recording with closure `open` gives `pending`. | Test (TC-2531) |
| FR-895-AC-22 | Over the AC-20 protocol, the closed recording `Placed`, `Got`, `yes`, `Placed`, `Got`, `no`, `After`, with each `Placed` correlated to its `Got`, gives `After`'s enabledness obligation `satisfied`: each iteration's predecessors use the case that iteration took. The same recording with the second `Got` missing gives it `violated`, cause `unexpected`. | Test (TC-2531) |
| FR-895-AC-23 | Over the AC-20 protocol with an event `Shipped` in the `yes` case, the closed recording of two `yes` iterations each holding `Shipped`, then `After`, gives `After` `satisfied`; with the last `Shipped` missing it is `violated`, cause `unexpected`; with `yes` in the first iteration and `no` in the last, `After` is `satisfied` without the first iteration's `Shipped` being a predecessor. | Test (TC-2531) |
| FR-895-AC-24 | Over the AC-20 protocol whose `exhausted` path holds an event `X`, the closed recording of two iterations, `X` and `After` gives `X` and `After` `satisfied`; the recording whose last iteration lacks its `Got`, then `X`, gives `X` `violated`, cause `unexpected`. | Test (TC-2531) |
| FR-895-AC-25 | Over a `parallel` of events `L` and `R` under `join any`, followed by `Placed`, the closed recording `L`, `Placed` gives `Placed`'s enabledness obligation `satisfied`; the recording `Placed`, `L` gives it `violated`, cause `unexpected`, as a predecessor the step precedes. | Test (TC-2531) |
| FR-895-AC-26 | The closed AC-20 protocol recording listed in the array order `Placed`, `Got`, `yes`, `After`, `Placed`, `Got`, `yes`, whose `After` is causally last (its role's local order puts it after the second iteration), assessed incrementally has no `After` enabledness obligation in the first six prefixes, which are in causal order, and `satisfied` in the seventh; no obligation of any kind changes from `violated`, and none from `satisfied` to `pending`, between consecutive prefixes; a channel premise stays `pending` in every prefix whose closure is `open` unless a violation has shown. | Test (TC-2531) |
| FR-895-AC-27 | The AC-26 recording with a third `Placed` by `Buyer` after the second, unordered with `After`, closure `open`, assessed incrementally has no `After` enabledness obligation in the first six prefixes and `satisfied` in the seventh and the eighth: the iteration begun concurrently with `After` does not reopen it, and no obligation changes from `violated` or from `satisfied` to `pending` between consecutive prefixes. | Test (TC-2531) |
| FR-895-AC-28 | Over the AC-25 `join any … outstanding continue` protocol, the recording `L`, `Placed`, `R` gives `Placed`'s enabledness obligation `satisfied` in batch and in every incremental prefix from the second, with no obligation changing from `violated` or from `satisfied` to `pending`; `R`, `L`, `Placed` gives `satisfied` from the third prefix; under `join all` the recording `L`, `Placed`, `R` gives `Placed` `violated`, cause `unexpected`. | Test (TC-2531) |
| FR-895-AC-29 | Over the AC-25 protocol with `outstanding cancel`, the recording `L`, `Placed`, `R` gives `R`'s enabledness obligation `violated`, cause `unexpected`, in batch and in the third incremental prefix (absent in the first two), and `L` and `Placed` `satisfied`; with `outstanding continue` the same recording gives `R` `satisfied`. | Test (TC-2531) |
| FR-895-AC-30 | Over a `parallel` of `L` and `R` followed by `Placed` under `join predicate(both) [left, right] outstanding continue`, with `both` the function `left and right`, the recording `L`, `R`, `Placed` gives `Placed` `satisfied` (prefixes: absent, absent, `satisfied`); `L`, `Placed`, `R` gives `Placed` `violated`, cause `unexpected` (prefixes: absent, `pending`, `violated`). | Test (TC-2531) |
| FR-895-AC-31 | With the predicate of AC-30 replaced by `left_only`, the function `left`, and `outstanding cancel`, the recording `L`, `Placed`, `R` gives `Placed` `satisfied` and `R` `violated`, cause `unexpected` (prefixes of `R`: absent, absent, `violated`); with `outstanding continue` it gives `R` `satisfied`; the recording `R`, `Placed` gives `Placed` `pending` while open and `violated`, cause `unexpected`, once closed. | Test (TC-2531) |
| FR-895-AC-32 | Under `join any [left, right] outstanding cancel` and under `join predicate(left_only) outstanding cancel`, the recording `L`, `R` (the policy holds, no step after the `parallel` observed) gives `R` `satisfied`; `L`, `R`, `Placed` gives `R` and `Placed` `satisfied`; `L`, `Placed`, `R` gives `R` `violated`, cause `unexpected`; an `R` by another role than `Placed`'s, unordered with `Placed`, is `satisfied`. | Test (TC-2531) |
| FR-895-AC-33 | With an inner `parallel` `join any [left, right] outstanding cancel` followed by `M` in branch `a` of an outer `parallel`, and `N` in branch `b`, the recording `L`, `M`, `R` gives `R` `violated`, cause `unexpected`; `L`, `R`, `M` gives it `satisfied`; `L`, `N`, `R` gives it `satisfied`. | Test (TC-2531) |
| FR-895-AC-34 | A predicate join over 10 labels is assessed; over 11 labels and over 64 labels, in a library assessment, in a batch item and in an incremental item, the assessment is refused `stage_limit_exceeded`/`work-budget-exceeded` (a batch or incremental item settles `declined`), with the fact `predicate-join-label-bound` and the text naming the join `Flow::Main::Many`, the label count and "at most 10". | Test (TC-2531) |
| FR-895-AC-35 | Under `join predicate(contradiction)` with the function `left and not left`, the recording `L`, `Placed` gives `Placed` `pending` in every open prefix and `violated`, cause `unexpected`, once closed. | Test (TC-2531) |
| FR-895-AC-36 | A protocol with a predicate join analysed from a package read from its bytes produces the same obligation verdicts and evidence as the source route for AC-30/31/32/34/35, including losing cancelled branches, contradictory predicates and the ten-label bound; its predicate executes the admitted checked function under FR-206-AC-11 without a source fallback. | Test (TC-2531) |
| FR-895-AC-37 | Over a `repeat` whose body begins with a step `P` and a `parallel` `join any [left, right] outstanding cancel` of `L` and `R`, followed by `Placed`, `Got` and the `Decide` choice, the closed-order recording `P`, `L`, `R`, `Placed`, `Got`, `yes`, `P`, `L`, `R`, `Placed`, `Got`, `yes` gives every `L` and `R` enabledness obligation `satisfied` in batch and in every incremental prefix, with no obligation changing from `violated` or from `satisfied` to `pending` and the last prefix equal to batch; the same recording with the second `R` after the second `Placed` gives that `R` `violated`, cause `unexpected`, and the other `L` and `R` `satisfied`. | Test (TC-2531) |
| FR-895-AC-38 | Over a `parallel` `join any [left, right] outstanding cancel` whose branch `left` holds a `repeat` of `L`, followed by `Placed`, the recording `L`, `L`, `Placed` gives both `L` `satisfied` and `L`, `Placed`, `L` gives the second `L` `violated`, cause `unexpected`. | Test (TC-2531) |
| FR-895-AC-39 | Over an outer `repeat` whose body holds a step `P`, an inner `repeat` of a `parallel` `join any [left, right] outstanding cancel` of `L` and `R`, then `Placed`, `Got` and the `Decide` choice, the recording `P`, `L`, `R`, `L`, `R`, `Placed`, `Got`, `yes`, twice, gives every `L` and `R` enabledness obligation `satisfied` in batch and in every incremental prefix (no obligation leaving `violated` or going from `satisfied` to `pending`, the last prefix equal to batch); with the second outer iteration `P`, `L`, `R`, `L`, `Placed`, `R` the last `R` is `violated`, cause `unexpected`, and the other seven `L` and `R` `satisfied`; with no `P` before the inner `repeat` the same two-iteration recording leaves every `L` and `R` `satisfied`, the outer iteration of an inner step being not determined. | Test (TC-2531) |
| FR-895-AC-40 | Over the AC-37 protocol, the recording `P`, `L`, `Placed`, `Got`, `yes`, `P`, `L`, `R`, `Placed`, `Got`, `yes` (the first `R` skipped) gives the second iteration's `R` `satisfied` in batch and in every incremental prefix, as under `outstanding continue`. | Test (TC-2531) |
| FR-895-AC-41 | Over a `repeat` whose body holds `P`, an inner `repeat` of the cancelling `parallel`, another inner `repeat` of a step `X`, then `Placed`, `Got` and the `Decide` choice, the recording `P`, `L`, `R`, `X`, `Placed`, `Got`, `yes` twice gives every `L` and `R` `satisfied` in batch and in every incremental prefix, as under `outstanding continue`. | Test (TC-2531) |
| FR-895-AC-42 | Over a `repeat` whose body holds a `choice` of cases `a` and `b`, each with a step, then an inner `repeat` of the cancelling `parallel` of `L` and `R`, then `Placed`, `Got` and the `Decide` choice, and no step `P`, the recording `a`, `A`, `L`, `R`, `Placed`, `Got`, `yes`, `b`, `B`, `L`, `R`, `Placed`, `Got`, `yes` gives the second iteration's `L` and `R` `satisfied` in batch, as under `outstanding continue`. With the same protocol and a recording of `L` with no observed case, the open recording leaves `L`'s enabledness `pending`, the closed recording makes it `violated`, cause `unexpected`, and each final prefix equals its batch assessment. | Test (TC-2531) |
| FR-895-AC-43 | Over the AC-37 protocol with a second step `Q` after `P` that runs once in every iteration, the recording `P`, `Q`, `L`, `Placed`, `R` gives `R` `violated`, cause `unexpected`, while `P`, `L`, `Placed`, `R` (`Q` never observed, so the counts differ) leaves `R` not `violated`: the iteration is not determined. | Test (TC-2531) |
| FR-895-AC-44 | Over a `repeat` whose body holds `Ping` of `Seller`, `Pong` the receive of it by `Buyer`, and the AC-37 `parallel`, the recording `Ping`, `Pong`, `L`, `R`, `Placed`, `Got`, `yes` twice gives every `L` and `R` `satisfied` in batch and in every incremental prefix; with a step `S` of `Seller` in the body that is unordered with `Buyer`'s steps, `R` is `violated` under `outstanding cancel` and under `outstanding continue` alike. In a repeat body whose `Ping` of `Seller` precedes an `outstanding cancel` parallel with `Pong` and `L` in its left branch and `R` in its right branch, the recording `Ping1`, `Pong1`, `L1`, `Placed1`, `Got1`, `yes1`, `R2` with no `Ping2` gives `R2` `violated`; this depends on using the prior `Ping` as a cross-role iteration counter. | Test (TC-2531) |
| FR-895-AC-45 | For a `repeat` with `max` 2 whose body holds `P` then an inner `repeat` with `max` 1 of `L`, the closed recording `P`, `L`, `P`, `L` counts the inner repeat separately in each enclosing iteration: every outer and inner repeat-control obligation is `satisfied` in batch; in every incremental prefix none is `violated`, no verdict advances from `satisfied` to `violated`, and the final prefix equals batch. A prefix before descendant evidence may leave its repeat-control obligation `pending`. With no `P` to determine the enclosing iterations, the recording `L`, `L` leaves the inner repeat-control obligation not `violated` in batch and in every incremental prefix; the final prefix equals batch. With `P`, `L`, `L` in one enclosing iteration, the inner repeat-control obligation is `violated`, cause `duplicated`, in batch and from the second `L` onward; earlier prefixes may leave it `pending`, and the final prefix equals batch. | Test (TC-2531) |
| FR-895-AC-46 | For a `Flow` repeat with maximum two, the open prefix containing one send and its receive leaves closure pending and returns `inconclusive` on both routes. Bind a second delivery of the same message to the same receive transition and close with the execution premise for `Flow::Done` without observing finish. Both routes refuse with `invalid_runtime_input`/`invalid-value` at `/lifecycle/bindings/2/transition`, exit 20, retaining the `violated` closure obligation with cause `missing` and the separate `pending` constraint at `Flow::Done`. | Test (TC-2531) |
| FR-895-AC-47 | A recording with one compensation registration publishes one `compensation` entry whose `witness` orders its effect, attempts and recoveries by observation index, then its selected commit when observed; replaying the same complete registration identity adds no entry or witness index, while a second admitted definition adds a second entry and contradictory key reuse refuses before verdicts. | Test |
| FR-895-AC-48 | An untriggered forward effect is `pending` with `awaiting` while closure is open and `satisfied` without `awaiting` when closed. Missing registration, forward-effect, compensation-effect or selected-commit inputs on an open entry produce the corresponding ordered `awaiting` values; a closed entry has none. Missing recovery state remains pending or violated by FR-057-AC-4 and carries no `awaiting`. | Test |
| FR-895-AC-49 | The three compensation ordering violations are reported in fixed order without repeats; any of them makes cause `misordered`. A commit other than the selected commit, or `commit never`, produces no after-commit violation. | Test |
| FR-895-AC-50 | An attempt beyond the authored retry maximum publishes `retry-bound-exceeded` with cause `unexpected`, not `duplicated`; replaying an in-bound attempt key adds no violation, and an exact-bound registration is not violated. Batch and settled incremental assessment agree. | Test |
| FR-895-AC-51 | Effect 0, failed attempt 1, successful recovery 2, successful retry 3, equal replay of attempt 1 at 4, equal replay of recovery 2 at 5 and selected commit 6 publish compensation witness `[0,1,2,3,6]`. Permuting the array to original positions `[6,2,3,0,1,4,5]` and remapping local order publishes `[3,1,2,4,0]` with unchanged causal verdict; effect remains first and selected commit last. | Test |
| FR-895-AC-52 | An observed await or compensation attempt with no reading of its declared window clock publishes window witness `[]`, pending while open and violated/missing when closed. An evaluated in-range or out-of-range reading publishes that observation's index. An absent await observation also publishes `[]`; it never acquires another observation's index. | Test |
| FR-895-AC-53 | A compensation-attempt observation without `outcome` refuses `invalid_runtime_input`/`missing-member` at that observation; `recovered`, `Successful` and the empty string refuse `invalid_runtime_input`/`invalid-value`. The four exact FR-236 labels are admitted and retained without substitution. | Test |
| FR-895-AC-54 | An authentic initial state and successor transferred without cloning incur their complete shallow owned state/transition footprints before retention. An extra directly owned map entry, thread-path string, capture scalar or transition reporting buffer increases the charge by the rule above even when no allocation occurs at transfer. Moving an already admitted row within its prefix adds only newly introduced container/entry/handle charges; a second copied/equal-key checkpoint row incurs another row footprint. | Test |
| FR-895-AC-55 | Replacing a shared Exact collection with a much deeper/larger shared collection, or retaining the same population/node/memo payload behind an equal number of handles, leaves ownership-visitor Work and Storage unchanged below those handles; adding another retained handle increases the handle charge. No deep retained estimator, clone, serialization or lazy numeric image is invoked. Direct owned strings/bytes, compound units, Reference effective chains, Text's separately owned normalization buffer and original-vs-alias Text cases retain their declared distinct footprints. | Test |
| FR-895-AC-56 | A successful original source prefix and equivalent admitted-package prefix preserve native transitions/full keys and lifecycle/coverage results under ample resources. Fresh exact combined native Work/Storage limits succeed; one short in either resource denies before the corresponding visit/retention. Two prefixes that fit individually exceed a shared original allowance when their combined charge does; no fresh or replenished budget is used. | Test |
| FR-895-AC-57 | Preconsumed original native allowance remains consumed. A preexisting first unpaid/poisoned state performs no new work/allocation; later calls retain its original resource, amount, configured bound and non-owning locus without implicit resume. Requested/Deadline cancellation before entry or during a later owned-entry visit preserves the same original cause and returns no authoritative prefix. Checked logical/capacity overflow and injected allocator failure retain their distinct existing failures and original requested amount; later cancellation does not replace an earlier failure. | Test |
| FR-895-AC-58 | Container/entry/key/chunk/Arc/scratch admission occurs before each relevant reserve or initialized append, including appends within spare capacity. Moving a funded key buffer into its Arc wrapper does not rebill its bytes; a second copied key does. Reallocation retains its existing full physical request without refund or logical prefix rebilling. Increasing spare capacity alone changes no logical retained footprint. An ownership-walk task-stack denial occurs before its growth; no post-charge estimator is used. | Test |
| FR-895-AC-59 | Sc supplies constant zero dynamic component ownership without invoking its serializer for the footprint, while retaining its original full-key bytes. A memory owner without a funded ownership hook returns the original typed unsupported capability boundary and never executes as Sc. Existing FR-255 retained-byte, engine/model/evaluation and result-admission controls preserve their own units, effective limits, stops and cumulative scopes. | Test |
| FR-895-AC-60 | Original source and genuine-package recordings with actual complete native coverage of an origin event prefix, no registrations, a declared but unobserved Finish and a closed complete closure scope retain the raw refuted closure obligation with `missing`, witness `[]`, the actual checked Finish node and no separating-witness trace position. The corresponding open recording stays pending. A closed missing window-clock reading retains its actual await/compensation subject and absent position under the window rule without importing the Finish complete-scope prerequisite; an actual evaluated reading retains its actual index. Counterexample and replay preserve the exact deciding checked association, actual closed causal scope and original index associations. An observed violation retains its actual causal prefix; no zero, prefix length, other observation, full-wrapper fallback or invented node supplies missing evidence. Semantic re-encoding preserves admitted facts while original raw duplicate/header/identity defects still refuse. | Test |
| FR-895-AC-61 | Source and genuine-package observation-decided refutations with original array `[A,B,P,D]`, actual causal order `[2,3,0,1]` and deciding observation D at original index 3 retain the causal prefix with kept-original indices `[2,3]` as compact `[P,D]`: published counterexample and FR-351 position are 1, while original assessment/witness/attempt references to D remain 3. Permuting the same facts to `[D,A,P,B]` and remapping original relationships to causal order `[2,0,1,3]` retains kept indices `[0,2]` as compact `[D,P]` with local order `[1,0]`: original and compact D positions are 0 while its causal rank is 1. Public raw replay reproduces at the compact array position and rejects an incorrect original index or causal rank; original-context reading verifies the actual private kept association and rejects foreign mappings. All projected local-order, correlation, lifecycle and supplied selection/workflow observation references share the compact scope; original result rows stay in original scope and actual checked/native transition identities are unchanged. | Test |
| FR-895-AC-62 | Source and genuine-package recordings with two actual checked compensation definitions A/B for one business effect, shared opaque registration label and shared attempt label produce exactly two definition-qualified registration rows, each with its own supplied attempt outcome and recovery, without cross-product or merged identity. Equal replay under one qualified key adds no row/attempt/witness and keeps the first original representative; outcome mutation under that key refuses at the later /outcome, while the same labels under another valid definition remain distinct. retry_of stays inside its qualified lifetime. Interleaving A/B observations preserves definition-local outcomes, effect-first/original-index-middle/commit-last witnesses and original decision order without extra native physical steps; reused non-live native ordinals do not merge business-effect generations. Actual covered Recovered/Unrecovered statuses yield PartiallyRecovered, while a third actual Activated registration with a live thread supplies Pending precedence only after full native coverage, never from missing evidence. | Test |
| FR-895-AC-63 | Source and genuine-package attempt observations with multiple applicable checked definitions require closed evidence `{definition}` even when registration labels differ; genuine unique-definition omission and explicit matching definition produce identical raw rows, with no explicit-invalid fallback. On compensation-attempt, activate and recovery, foreign/unknown/wrong-effect definition and missing/shape failures refuse ordinary recording admission at the exact evidence/definition or failing member before any rows or native factory; old activation/recovery foreign-definition controls now assert no retained rows. Pair those with a raw-admitted A observation bound to a genuine B native transition: the exact post-raw refusal retains the actual A assessment/rows rather than reassigning them. Existing checkpoint, trigger, record and capture native mismatches retain their post-raw boundary; actual budget, allocation, unavailable-owner, poison and cancellation sources retain their own phase and typed cause. | Test |
| FR-895-AC-64 | Over a stream of a recording R in `causal_prefix_order` (the topological order of local orders joined with correlations, ties by array position), the rows after each admission equal the `assess_selected_prefixes` entry, index-mapped. After the closure and lifecycle records, the assessment and the terminal record equal the batch assessment of R and its finite recorded-conformance terminal, including `Uncertified` on `proved`; no route reports `Certified`. For any other causal order, FR-895-AC-65 checks only the final equality. | Test |
| FR-895-AC-65 | R's observations arrive in a causal order other than R's array order. A receive whose `correlates` names a send not yet admitted is refused for that record, `invalid-value` at `/correlates`, state unchanged; it is admitted after the send. The final assessment equals batch R. | Test |
| FR-895-AC-66 | A satisfied row that later becomes violated is emitted with `settled` `false`, then `true`. No row leaves `violated`. With `z`, `a` then independent `m`, the settled duplicate at 1 replaces its witness `[0,1]` with `[2,1]`. A second settled row at 0 has witness `[2,0]`. Together they match batch assessment. With `a`, `z` then independent `m`, the typed row at 1 retains witness `[0,1]` and moves from duplicate rank 0 to 1. The new row at 2 has rank 0. Sorting the retained rows gives batch order. After a `closed` closure every row is settled and an observation record is refused. | Test |
| FR-895-AC-67 | The FR-895-AC-8 `requires temporal NeverRefused` fixture, plus one violated clause, gives equal rows on the source and the package route (`satisfied` closed, `pending` open, `violated`), and the rows' `node` text is equal. The package route no longer refuses a protocol with `requires`. | Test |
| FR-895-AC-68 | A `Cancel` fired before a step, or observed by the requirement evaluator's meter, ends with the cancelled cause, no new row and the admitted state unchanged. Finite assessment under a cancelled `Cancel` returns the same cause. | Test |
| FR-895-AC-69 | With `monitor.retained_positions` = 2, a third observation is not retained and not refused. The session settles `incomplete` with the limit record `{limit: "node count", value: 2, setting: "monitor.retained_positions"}`. Its summary keeps the rows of the two admitted observations. A later record changes no row and emits no event. An observation record over `observation.input_bytes` is refused for that record only, with `stage_limit_exceeded` naming that setting, and the state is unchanged. | Test |
| FR-895-AC-70 | Over a protocol whose `sequence` runs an observe-only role's `recommend Advise` before another role's `attempt Apply`, with no message between the two roles, an origin recording [`Advise`, `Apply`] with each in its own role's local order and no correlation gives `Apply`'s enabledness obligation `satisfied`. Compared with `Apply` alone over the protocol without `Advise`, assessed over that protocol's own genuine prefix, observation indices mapped, its only extra rows are `Advise`'s own satisfied enabledness row and satisfied step constraint row, and it has equal lifecycle authority, raw global result, closure and other rows. The exception covers only such a rule-1 predecessor: an omitted same-role `event` before `Apply`, with `Advise` present, leaves `Apply` `pending` in an open history and `violated`, cause `unexpected`, in a closed one, and so does an omitted cross-role non-recommend predecessor; a cross-role non-recommend predecessor observed but not causally ordered before `Apply` gives `violated`, cause `unexpected`. When the `recommend` step's role also performs `Apply`, the `recommend` step stays a predecessor: `Apply` before it in that role's local order gives `violated`, cause `unexpected`, and omitting it gives `pending` in an open history and `violated` in a closed one. A `recommend` step that a `parallel` branch under `join all` or a taken `choice` case supplies stays a predecessor: omitting it leaves `Apply` `pending` in an open history. In an `on each` recording, a correlated message between the two roles in another instance leaves `Apply`'s row unchanged, and one in `Apply`'s own instance keeps the `recommend` step a predecessor. | Test |
| FR-895-AC-71 | For one occurrence with `z` causally before `a` and independent `m`, every array permutation yields violated `duplicate-effect` rows with cause `duplicated` for `(m,z)` then `(m,a)`, with original array indices in that order on each row and fact. Unordered keys choose the least identity. Three causally ordered keys pair the last two with the first. Equal replay adds no row. Different keys on one occurrence add a row even with the same attempt. One key with unequal facts refuses before rows. A retained prefix in order `[2,1]` of array `[m,a,z]` retains witness `[2,1]`. | Test |
| FR-895-AC-72 | With two `Ack` samples both having `ok = true`, both routes under infinite-trace report the `always holds(a.ok)` obligation as pending while open and violated with cause `missing` when closed. The same prefix satisfies `eventually holds(a.ok)` and violates `always holds(not a.ok)` with cause `unexpected`. Under fixed-sample and event-position false extension, `always[0,2] holds(a.ok)` violates with cause `unexpected` because there is no sample at position 2. | Test |
| FR-895-AC-73 | On both routes a recording supplying only finite samples for a timestamped-event or timed requirement refuses with `invalid_runtime_input`/`invalid-value` before any requirement verdict. | Test |

## Dependencies

- [FR-636](FR-636-request-protocol-analysis-items-and-replay-supplied-protocol-traces.md):
  the protocol items; `finite-replay` stays separate.
- [FR-893](FR-893-reach-and-report-every-compensation-outcome.md) and
  [FR-894](FR-894-keep-message-delivery-and-business-effect-identities-apart.md):
  outcome facts and identities.
- [FR-283](FR-283-monitor-a-supplied-trace-offline.md): temporal clauses
  over a supplied trace.
- [FR-896](FR-896-decide-a-global-conformance-claim-over-the-protocol-system-or-a-recording.md):
  the item that selects replay mode.
- FSpec FR-059, FR-247 and FR-737.

- [FR-255](FR-255-name-the-setting-that-raises-a-reached-limit.md):
  the separate retained exploration allowance and original engine limits.
- [FR-531](FR-531-evaluate-from-a-checked-package-read-from-its-bytes-alone.md):
  original-budget materialization and borrowed ownership boundaries.
- [Contract IR FR-358](ix://agent-ix/filament-contract-ir/FR-358):
  the cumulative native logical Work and Storage allowance.
