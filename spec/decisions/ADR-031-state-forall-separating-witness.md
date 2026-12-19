---
id: ADR-031
title: "Separating witness for a state forall on native-run-result/2"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-017
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-070
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-072
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-107
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-109
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-122
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-014
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-041
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-243
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-351
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-352
    type: depends_on
---
# ADR-031: Separating witness for a state forall on native-run-result/2

## Context

A state clause (FR-107) is evaluated at S6a over one admitted observation: the
current snapshot for an invariant, the pre-call snapshot and arguments for a
precondition, the invocation for a postcondition (FR-106). A `forall(x in c:
p)` in that clause stops at the first element whose body is false, and an
`exists` at the first element whose body is true (FSpec FR-041-AC-4). The S6a
evaluator in `fsl-eval` already stops there. It returns only the Boolean.

FSpec FR-351 defines the separating witness record: deciding element, index,
value path and trace position. One record shape serves every family, and a
family adds no shape of its own (ADR-012 §13, Q210-4). FSpec FR-352 defines
the closed `native-run-result/2` clause-run document with `format`,
`disposition`, `usage`, optional `package_id`, `basis`, and the FSpec FR-351
record when the basis is `decisive-witness` or
`decisive-counterexample`. ADR-013 O-25 and O-27 place the record on the
replay result and on `native-run-result/2`. FR-070-AC-5 reserves a typed
extension point on the counterexample envelope for the state `forall` payload.

What is open is when a state clause has a separating witness, what each
component holds for a state `forall`, how replay checks it, and where it sits
on the result.

Today `fsl-replay` has a `SeparatingWitnessRecord` whose `deciding_element` is
a Boolean stand-in and whose `index` is always present. The predicate and
state-clause replays fill it with the result Boolean, index 0 and an empty
path. FR-122's `StateClauseCounterexample` names the clause and its
observation.

"FSpec FR-nnn" names a filament-specification requirement; a bare FR id is an FSL
requirement. Item ids `SW-` and `R-` are local to this record. Other artifacts
cite them as `ADR-031 SW-3`.

## Decision

### 1. When a clause has a separating witness

| ID | Rule |
| --- | --- |
| SW-1 | **Decisive occurrence.** A quantifier occurrence that stops before its last element is a decisive occurrence: a `forall` at the first element whose body is false, an `exists` at the first element whose body is true (FSpec FR-041-AC-4). It has a binder value, a position in the domain and a source binding. A quantifier that visits every element (`forall` true, `exists` false, or an empty domain) has no decisive occurrence. |
| SW-2 | **Decision path.** From the clause's claim root, the decision path follows the operand whose value its parent returned: the inner node of a group; the body of a `let`; the selected branch of an `if`; the operand of `not`, with the polarity flipped; the operand of `and` or `or` on which evaluation stopped (the first false operand of a false `and`, the first true operand of a true `or`, otherwise the right operand); for `implies`, the antecedent with the polarity flipped when it is false, otherwise the consequent. The path ends at the first node of any other kind. When that node is a decisive occurrence, it is the clause's decisive occurrence. When that node is an authored comparison (`=`, `!=`, `<`, `<=`, `>`, `>=`), it is the clause's deciding comparison: its two operand values decide its result over the closed admitted observation, so it separates the clause's truth from its negation as a decisive occurrence does. A connective the checker synthesized, such as the composition of a Float ordering, records no decision and ends the path with `closed-scope`; its origin is the `ConnectiveOrigin` of the checked node, never inferred from locations. The walk visits each node of the claim at most once, so its length is bounded by the claim's own size. |
| SW-3 | **Settlement basis.** A clause whose path ends at a decisive occurrence or a deciding comparison settles with basis `decisive-counterexample` when its truth is false and `decisive-witness` when its truth is true (FSpec FR-243). The elements after the stop are never read, and the retained element fixes the truth whatever they hold; that unread remainder is the open part of the decision scope. For a deciding comparison the decision scope is closed by the observation, and the operand values fix the truth. A clause whose path ends anywhere else (a call, a member read, a literal, a quantifier that visited every element, or a synthesized connective) settles `closed-scope` and carries no record. This is the basis of one clause evaluated over one admitted observation. A model-check verdict settles its own basis by FR-127's map (ADR-018): a reproduced `Violated` trace is `decisive-counterexample` whatever basis the clause evaluation at its last state has. |
| SW-4 | **One record, the root-most occurrence.** The record names the decisive occurrence SW-2 reaches, which is the root-most one on the path. When the body was itself decided by an inner quantifier, that inner decision is re-established by the separation check (SW-13), not recorded. A clause therefore carries one record or none, as FSpec FR-351 requires. Because no quantifier above it on the path stopped early, the decisive occurrence's domain is evaluated in no binder of an enclosing quantifier, only in the clause's roots and `let` bindings. |

The common case, `forall(item in self.items: item < self.n)` false at the
third item, settles `violation`, truth false, basis
`decisive-counterexample`, with a record naming the third item. The guarded
form `p implies forall(...)` reaches the same record when `p` holds. `not
forall(...)` true and `exists(...)` true settle `success` with basis
`decisive-witness`. `forall(...) = q` ends its path at the root `=`, so it settles decisively with a comparison record naming that `=` and its two operand values, not the `forall` below it; `p implies self.a = self.b` with `p` true and the operands unequal settles `violation` with a comparison record naming the `=`. `forall(...)` true carries no record.

### 2. The payload

| ID | Rule |
| --- | --- |
| SW-5 | **Components.** The record is the FSpec FR-351 record with the deciding-quantifier component FSpec adds (R-4). **Deciding quantifier**: the occurrence key (O-07) of the decisive quantifier node, which holds that node's identity and tells apart two occurrences of one node. **Deciding element**: the kernel `Value` bound to the quantifier's binder at the stop; it compares under ADR-013 O-13 semantic equality. **Index**: the element's zero-based position in the domain, in the domain's own order (FSpec FR-041 keeps order observable); always present for this family. **Value path**: the FSpec FR-207 runtime value path of the deciding element's location; its subjects, steps and wire spelling are FSpec's (R-2; FSpec FR-207-AC-9 to AC-11). **Trace position**: absent, because a state clause reads one observation and keeps no trace. **Amended by ADR-036 PA-24:** the deciding quantifier is absent for a family with no quantifier occurrence (a protocol analysis), and the deciding element is either the kernel value above or, for a protocol analysis, the canonical string of a protocol element's checked node id, which is the RFC 8785 canonical text of its `CheckedNodeId` V2 wire object (`filament_canonical::to_vec` of the id). A state-clause record is unchanged. **Comparison record:** when the path ends at a deciding comparison (SW-2), the record carries FSpec FR-351's comparison components instead of the quantifier ones: **deciding comparison**, the comparison's occurrence key (O-07); **operands**, its two operand values as kernel `Value`s, left then right, comparing under O-13; **decision path**, the occurrence keys of the nodes SW-2 visited, root first and the comparison last; **deciding element**, the comparison's Boolean result; **value path**, rooted at the clause's `self` binding in the admitted observation with empty steps; deciding quantifier, index and trace position absent. |
| SW-6 | **Computed domains.** When the domain is computed by `filter` or `map`, or built inside the claim, the value path and index are the ones FSpec's value-path vocabulary gives that element (R-2; FSpec FR-207-AC-9 to AC-11). The deciding element stays the value the body was evaluated on, which for `map` is the mapped value. |
| SW-7 | **Rust shape.** `fsl-replay`'s `SeparatingWitnessRecord` becomes the FSpec FR-351 record: `quantifier` the decisive quantifier's occurrence key, `deciding_element` a kernel `Value`, `index: Option<u64>` (absent for a family that assigns no position), `value_path` a typed segment sequence per SW-5, and `trace_position: Option<TracePosition>`. A result with no decisive occurrence carries no record, so the predicate and state-clause replays stop building the result-Boolean record at index 0. `WitnessArmResult::settle` takes the record as its own `Option`, independent of whether the replay completed a value. **Amended by ADR-036 PA-24:** `quantifier` is `Option<OccurrenceKey>`, absent for a family with no quantifier occurrence; `deciding_element` is a `DecidingElement`, a sum of the kernel `Value` and a protocol element (the canonical string); and the cause codec accepts an absent `index` and an absent `quantifier` for the protocol element, and still refuses a kernel-value record without them. The `native-run-result/2` clause-run reader stays state-clause only; it extends to the protocol record with its producer. A state-clause record round-trips unchanged. The record also carries `deciding_comparison: Option<OccurrenceKey>`, `operands: Option<[Value; 2]>` and `decision_path: Option<Vec<OccurrenceKey>>`, all three present exactly for a comparison record (SW-5) and then with `quantifier` and `index` absent; the cause codec and the `native-run-result/2` reader accept that record and refuse one with only some of the three, with both a quantifier and a comparison, or with operands other than two. The S6a evaluator also reports each authored comparison it completes outside every quantifier, `filter` and `map` body, with its occurrence key and two operand values, beside the outcome (SW-9). |
| SW-8 | **Family payload.** FR-122's `StateClauseCounterexample` carries `witness: Option<SeparatingWitnessRecord>`, present exactly when the clause's basis is decisive (SW-3). It travels as `WitnessEnvelope<StateClauseCounterexample>` with no change to the envelope (FR-070-AC-5). The envelope's `occurrence_key` stays the clause's `claim` occurrence. The record names the decisive quantifier by its occurrence key (SW-5); that occurrence is also a function of the package, the observation and SW-2, so replay re-derives it and compares (SW-12). SW-8 is a producer obligation; a producer outside FSL meets it through FR-269's public derivation entry. **Amended (absent comparison record):** replay tolerates a payload that omits a comparison record and settles on the re-derived one (SW-12, FR-269); the obligation otherwise stands. |
| SW-9 | **Producer.** The S6a evaluator reports each early stop to its caller beside the outcome, never inside a `Value`: the quantifier occurrence, the index, the binder value and the source binding. The FR-109 clause run applies SW-2 to those reports and builds the record. FR-122's replay calls the same function, so producer and replay derive the record one way. The same derivation is public as `fsl_replay::derive_state_clause_witness` (FR-269), which runs FR-122's replay up to the clause evaluation and returns the record, no record for a `closed-scope` basis, or a typed refusal, so a producer outside FSL builds the record by this one function and carries the bytes replay re-derives. |

### 3. Place on native-run-result/2

| ID | Rule |
| --- | --- |
| SW-10 | **Clause-run document.** `native-run-result/2` is the library serialization, on the spine check route (`fsl_replay::spine::run_clause`), of an FR-109 clause run report. Its closed top-level member set is `format`, `disposition`, `usage`, `package_id` when compilation completed, `basis`, and `witness` when the basis is decisive (FSpec FR-352). `basis` is the FSpec FR-243 settlement basis label: `decisive-counterexample`, `decisive-witness` or `closed-scope` by SW-3 for an evaluated `success` or `violation`, and `unavailable` for every other disposition. `witness` is the SW-5 record, present exactly when the basis is decisive. A refusal, an undefined result, an exhausted or cancelled run and an unsupported capability carry basis `unavailable`, no `witness` and no substitute (FSpec FR-351-AC-3, AC-4). The document encodes through ADR-013 §2's RFC 8785 encoder; FSpec FR-352 owns its exact wire spelling. FR-267 owns the CLI `run` command-error envelope as the other closed `/2` variant. |
| SW-11 | **Atomic version gate.** The change that lands FR-100's clause runner (FR-312's reader plus `run_clause`) also retires native `run` (FR-026 to FR-032) and `native-run-result/1`, and lands the `/2` writer and reader. No build produces both result versions; `run` emits `/2` only and `WireFormat` names no `/1` (ADR-013 OQ-1). The `/2` reader refuses a record missing a required component, carrying a foreign shape, or defaulting an absent component (FSpec FR-351-AC-5), and refuses `/1` under FR-014's unsupported-version rule (FSpec FR-352-AC-2). |

### 4. Replay and the separation check

| ID | Rule |
| --- | --- |
| SW-12 | **Re-derivation.** FR-122's replay evaluates the clause once over the observation it admits from the byte provision, as it does today, derives its own record by SW-2 and SW-9, and compares it with the payload's record componentwise (FSpec FR-351 identity, the deciding quantifier included; the deciding element under O-13). Equal verdicts and equal records settle the arm's agreement: `reproduced-with-evaluated-witness` on the `Witness` arm, `reproduced-without-witness` on the `Input` arm. A record that differs, or is present on one side only, settles `inconclusive` with a new typed `DisagreementCause::Witness` carrying both records. **Amended (absent comparison record):** a payload with no record whose re-derived record is a comparison record is not a disagreement: replay runs SW-13's comparison check on the re-derived record and, when it passes, settles the agreement holding that record (FR-269). This adds no trust: the record is re-derived from the same payload's observation, passes the separation check, and the settled result carries it, so FSpec FR-351 holds at the settlement; replay only stops enforcing SW-8 on the payload for this case. If the separation check fails there, the cause holds `given` absent. An absent payload record against a re-derived quantifier record still settles `inconclusive`; limiting the tolerance to comparison records is a deliberate scope limit, not a soundness distinction, since SW-2 fixes a quantifier record just as fully. |
| SW-13 | **Separation check.** Replay then checks the record on its own terms, without trusting the search that found it. It resolves the record's deciding quantifier in the recompiled package, requires it to be a `forall` or `exists` occurrence of the clause's claim, evaluates its domain expression in the admitted observation, reads the element at `index`, requires its source location to be the value path and its value to equal the deciding element, and evaluates the quantifier's body once with the binder bound to that element, in the clause's roots and the `let` bindings on the path. The body must return false for a `forall` and true for an `exists`. Any failed step settles `inconclusive` with `DisagreementCause::Witness` naming the step; a domain or body evaluation that ends `undefined` fails its step and refutes the witness with cause `UndefinedEvaluation { where, cause }`, and one that is refused fails its step with its refusal record. A finite owner-specific discrete visit bound, deadline or direct cancellation stops replay with the common typed incomplete cause. This shows that the element alone separates the clause from the other truth value. For a comparison record the check instead resolves the deciding comparison in the recompiled package, requires it to be an authored comparison of the clause's claim and `decision_path` to be the nodes SW-2 visits to reach it over the admitted observation, evaluates each operand expression once in the clause's roots and the `let` bindings on the path, requires each value to equal the recorded operand under O-13, and applies the comparison to them, which must return the deciding element; that result, with the path's polarity, must be the clause's truth. Its failures settle as above. This shows that the operand values alone separate the clause from the other truth value. |
| SW-14 | **Bounds.** The record's encoded size counts against the envelope's configured reader bound (FR-070-AC-7). The separation check uses the replay engine's finite discrete visit bound, finite deadline and direct cancellation handle. The value path is as long as the observation's own nesting. |

### 5. Verdicts the record backs

| Clause result | Category, exit | Basis | Record | Replay settlement on agreement |
| --- | --- | --- | --- | --- |
| `forall` refuted at an element (SW-2 path, polarity unflipped) | `violation`, 10 | `decisive-counterexample` | present | `reproduced-with-evaluated-witness` (`Witness` arm) or `reproduced-without-witness` (`Input` arm) |
| `exists` satisfied, or `not forall` true | `success`, 0 | `decisive-witness` | present | as above |
| Path ends at an authored comparison (SW-2), false or true | `violation`, 10, or `success`, 0 | `decisive-counterexample` or `decisive-witness` | present, comparison record | as above, after SW-13's comparison check |
| Truth decided at a call, member read or literal, by a synthesized connective, or every element visited | `success` or `violation` | `closed-scope` | absent | verdict parity only |
| Refused, undefined, incomplete, unsupported | the FR-109 category | `unavailable` | absent | FR-072 as today |

On the proof side, a refuted clause maps to `TerminalValue::Refuted`, O-16
`violation`, with no change to O-16 or O-24.

## Rulings

Owner rulings, 2026-10-01, recorded on the owning ticket.

| ID | Question | Ruling |
| --- | --- | --- |
| R-1 | What is the release boundary for FR-100's clause runner, native `run`, and the result version? | The clause runner (FR-312's reader plus `run_clause`), `/2` writer and reader, and retirement of native `run` and `/1` land as one change, without a compatibility path (SW-11). Until that gate, FR-026 to FR-032 stand. |
| R-2 | FSpec FR-351 names the value path but not its segment vocabulary or wire spelling, nor a root for an element with no stored location. | FSpec gets a value-path segment vocabulary: SW-5's segment kinds, the filter and map source bindings of SW-6, and the building-expression root for an element built inside the claim. FSL cites it and restates none of it (SW-5, SW-6). |
| R-3 | Which settlement-basis label does `/2` carry? | `/2` carries the FSpec FR-243 label on every clause-run result (SW-10). |
| R-4 | `/2` would not say which quantifier decided the clause. | The record names the deciding quantifier by its node key: the quantifier's occurrence key, which holds its node identity (SW-5). |

## Consequences

- A failing state `forall` names the element that refutes it, where it sits in
  the observation and why it refutes, and that statement is checked by replay
  rather than trusted.
- The record is produced by the reference evaluator with no solver and no
  routing, so it needs no backend.
- `SeparatingWitnessRecord` gains the kernel `Value` and an optional index;
  every current construction site of the placeholder record changes.
- The same channel serves `exists` with no extra rule, because SW-1 to SW-3 are
  stated over both quantifiers.

## Alternatives Considered

- **Record the innermost decisive occurrence.** Rejected. Its value path would
  have to pass through the outer binder's element, and the outer element is
  already enough to separate the clause; the separation check re-establishes
  the inner decision.
- **One record per decisive quantifier on the path.** Rejected. FSpec FR-351
  allows exactly one record or none.
- **A separate `StateForallWitness` family payload.** Rejected. A state
  `forall` refutation is a state-clause counterexample; a second payload type
  would duplicate FR-122's clause and observation members.
- **The record as a member of the common envelope.** Rejected. FR-070-AC-5
  keeps family content in the family payload.
- **A record for every false clause, with the clause's Boolean as the deciding
  element.** Rejected. It names no element, so it separates nothing, and FSpec
  FSpec FR-352 ties the record to a decisive basis.

## References

- Owning ticket: Linear QSL-389. Implementation: Linear QSL-45.
- FSpec half: FSpec FR-351 and FSpec FR-352 (filament-specification#114); the
  value-path segment vocabulary (FR-207 AC-9 to AC-11), the `/2` basis label
  and witness members (FSpec FR-352 AC-6 and AC-7) and the deciding quantifier
  component (FSpec FR-351-AC-7), R-2 to R-4: Linear STD-144. FSpec FR-352-AC-2 refuses
  unsupported identifiers.
- Requirements: FR-265 (derivation), FR-266 (the clause run's witness and
  basis), FR-267 (`native-run-result/2`), FR-268 (replay and the separation
  check), FR-269 (`DisagreementCause::Witness`).
- Replay consumer: agent-ix/filament-contract-codegen#50.
- Witness shapes this record is consistent with: ADR-018 CX-2 and ADR-022
  GX-1 (both drafts), which carry their own family payloads in
  `WitnessEnvelope` the same way SW-8 does.
