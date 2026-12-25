---
id: FR-355
title: "Check the Filament fences of spec artifacts against the objects they declare"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-036
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-004
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-030
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-056
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-104
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-275
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-276
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-277
    type: depends_on
---
# FR-355: Check the Filament fences of spec artifacts against the objects they declare

## Description

FSL SHALL provide the Check-stage library operation `check_fences` (ADR-029
LC-1, OP-1), one of the lifecycle operations of FR-275 with its call shape,
its limits (FR-277) and its cancellation (FR-276). The driver's `check`
verb calls it when its arguments name a spec artifact inventory and its
module manifests (ADR-029 CB-5). Given a spec artifact
inventory and the module manifests that type it, it checks the expression
in every `filament` fence of every artifact using its admitted declaration
and clause role, and reports each refusal at the artifact's path
and the line and column inside the fence where it arises.

The operation reuses three existing paths: FR-056's bundle entry point
builds the domain package from the same inventory, quire-rs extraction
locates the fences and gives each body's source map (FR-030), and the
carried-clause checker types each body in its owner's context (FR-366).
FR-104 supplies the clause typing rules. The semantics of a domain clause
are shared with FSpec FR-470.

## Inputs

- `inventory`: the artifact paths and bytes, each with its FR-001 source
  identity, as FR-056's bundle entry point takes them.
- `manifests`: the module manifests that type the artifacts, selected by
  module identity.
- `alias`: the caller's model selection alias (FR-056). A domain clause
  resolves its own namespace independently of this alias (FSpec FR-470).
- The command layer exposes the same inventory operation to a library
  caller with a root, at least one module root, at least one relative
  artifact path, and the alias. The entry is available when Filament
  extraction is enabled and the caller needs no request file.
- `limits`: FR-056's `ModelNormalizationLimitsV1` and the S1 to S3 stage
  limits, each caller-configurable with its published default (ADR-029
  LC-4).
- `cancel`: the operation's `Cancel` handle (ADR-029 LC-3).

## Outputs

`Result<Staged<FenceReport>, StageFailure<FenceCheckCause>>` (ADR-029
LC-2). A `FenceReport` holds one `FenceResult` per `filament` fence, in
inventory order and then document order. Each `FenceResult` carries the
artifact path, the clause id of the heading that owns the fence, the fence's
first body line, and its diagnostics: empty when the body checks, otherwise
the refusals FR-104's check returns, each located by its artifact path, line
and column. `StageFailure` carries a refusal of the inventory as a whole:
FR-056's intake refusals, an extraction that is not available, a reached
limit, and `StageFailure::Cancelled` when the run is cancelled.

## Behavior

- `check_fences` SHALL build the domain package from `inventory` and
  `manifests` through FR-056's bundle entry point, and SHALL take each
  artifact's declaration from that package by the artifact's id.
- `check_fences` SHALL locate every fence through quire-rs extraction over
  each artifact's original bytes, with no second Markdown parser, and SHALL
  verify each body's source map with `SourceMap::verify` before it
  translates any offset (FR-004, FR-030).
- For each fence whose language is `filament`, `check_fences` SHALL check the
  body using the admitted clause's owner and role through S1 to S3
  (FR-103, FR-104, FR-366). A contract clause is checked under each
  operation entry that references it. A guard is checked as a Boolean
  expression of its state machine and does not become an effective
  invariant. The owner's namespace, when present, supplies the self alias
  under FSpec FR-470. The checker SHALL report each refusal with its location
  translated through the body's source map into the artifact's path, line
  and column.
- A body that does not parse, a name that does not resolve against the
  admitted owner's fields or the package's declarations, and a body
  whose type checking refuses SHALL each give at least one diagnostic in
  that fence's `FenceResult`.
- One fence's refusal SHALL NOT stop the check of the other fences; every
  `filament` fence of the inventory SHALL get a `FenceResult`.
- When an artifact holds a `filament` fence and the package admits no
  declaration owning its clause, `check_fences` SHALL report the fence with
  `missing_declaration`/`missing-name` naming the artifact's id.
- A semantic clause fence in another admitted language SHALL get no `FenceResult`.
  An invalid language under `Invariants` SHALL refuse the whole inventory through
  Quire extraction, including when it is the only clause fence; it SHALL NOT become
  an unchecked language or a successful empty selection. Quire owns semantic
  clause scoping; a nonsemantic Notes fence is not a clause declaration.
- Generated fallback extraction identities SHALL end in `#filament`, and generated
  synthetic checking unit identities SHALL end in `#filament-N` for the existing
  one-based fence index. Caller-supplied identities and clause-id identities,
  original source spans and the Quire tool's provenance SHALL remain unchanged.
- When `cancel` is set, `check_fences` SHALL stop within one charge and
  return `StageFailure::Cancelled` with no `FenceReport` (FR-276).
- `check_fences` SHALL read no path, environment variable, clock or search
  location beyond its inputs, and SHALL give the same result for the same
  input.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-355-AC-1 | An entity artifact `account` whose Properties table declares `account_id: Integer 1..1` (identity), `verified: Boolean 1..1`, `suspended: Boolean 1..1`, and `first_order: Integer 1..1` and `suspended_at: Integer 1..1`, each with presence `optional`, with the clauses `present(self.first_order) implies self.verified` and `self.suspended = present(self.suspended_at)`, gives a `FenceReport` of two `FenceResult`s, each with no diagnostic. | Test (TC-901) |
| FR-355-AC-2 | The AC-1 artifact with four more clauses, `present(self.verified)`, `self.account_id`, `self.nickname` and `self.suspended and`, gives six `FenceResult`s: the first two have no diagnostic; `present(self.verified)` has `ill_typed`/`type-mismatch`, since `verified` is not optional; `self.account_id` has `ill_typed`/`non-boolean-root`, since an `Integer` stands where the clause needs a `Boolean` (FR-104-AC-3); `self.nickname` has `ill_typed`/`type-mismatch` for an absent direct field; `self.suspended and` has `invalid_syntax`/`unexpected-token` at the end of the expression. Each refusal names the artifact's path and the line inside its fence where the error is. | Test (TC-901) |
| FR-355-AC-3 | The AC-1 inventory with a namespace `Accounts` listing `account` and an enumeration `tier` declaring `Standard` and `Gold` checks the clause `self.verified implies Accounts::tier::Gold = Accounts::tier::Gold` under the caller alias `Shop`. A clause that declares a sequence of `Accounts::tier` and filters its values also checks. The object invariant `deref(self).verified` checks under the rules for its admitted owner. AC-1's two `FenceResult`s remain without diagnostics. | Test (TC-901) |
| FR-355-AC-4 | A fence body written on its second line, after an indented first line, reports its refusal at the artifact line and column of the offending token, computed through the fence's source map, for an artifact with CRLF line endings and for the same artifact with LF line endings. | Test (TC-901) |
| FR-355-AC-5 | An artifact whose only fence is labelled `text` under nonsemantic `Notes` gives no `FenceResult`; an artifact with a `filament` fence whose frontmatter names an object type no supplied manifest declares gives one `FenceResult` with `missing_declaration`/`missing-name` naming the artifact's id. | Test (TC-901) |
| FR-355-AC-6 | The AC-2 inventory checked twice gives equal reports; checked with a cancelled `Cancel` it returns `StageFailure::Cancelled` and no report. | Test (TC-901) |
| FR-355-AC-7 | An inventory refused by FR-056, an unavailable fence extraction, and a reached check limit each return the corresponding typed whole-inventory `StageFailure`, with no `FenceReport` or partial `FenceResult`s. | Test (TC-901) |
| FR-355-AC-8 | For every extracted `filament` fence body, the operation calls `SourceMap::verify` before translating any offset from that body; if verification does not succeed, no offset from that body is translated. | Test (TC-901) |
| FR-355-AC-9 | `check_fences` and its callees read no filesystem path, process environment, clock, or search location beyond the operation's explicit inputs. | Inspection |
| FR-355-AC-10 | An inventory with an invalid clause tag (`quire`, `fsl`, `Filament`, `QUIRE`, empty, unknown or malformed namespaced) under `Invariants`, alone or beside a valid `filament` fence, returns a typed whole-inventory refusal and no `FenceReport`. Accepted Filament fences keep the original clause id, source identity and mapped span; generated synthetic identities use `#filament-N`, never `#quire-N`. Nonsemantic Notes fences and valid carried-language clauses do not become Filament results. | Test |
| FR-355-AC-11 | An inventory with an object, a record value type and a state machine checks each owner's authored invariant. Aliases `Shop` and `External` yield equal results and original fence loci. A namespace title, an importer alias or a namespace that does not list the owner refuses `missing-name` at the authored qualifier. | Test |
| FR-355-AC-12 | The command library entry and the argv adapter return equal serialized outcomes and exit codes for the same explicit root, module roots, artifact paths and alias. The library entry retains the typed outcome, including when inventory intake refuses. An empty artifact or module-root selection refuses the command request before the library reads any files. The inventory refuses an alias that is not exactly one native model identifier. | Test (TC-901) |
| FR-355-AC-13 | A `native-run/1` request whose `program` names a record, `extraction` and `clauses` of one `filament` clause and an `inventory` `{root, alias, module_roots, artifacts}` lowers the bundle as `check --fences` lowers it and runs the clause as the invariant of the record's object type over the request's `clause` selection: a snapshot object that satisfies it gives `success` exit 0, one that breaks it `violation` exit 10. A bundle whose lowering is blocked refuses `invalid-request` naming `program.inventory` and the blocking diagnostic's code, location and message. | Test |
| FR-355-AC-14 | `check --fences ... --output <file>` writes the checked package of a successful check, with each record's id by artifact path; a run whose `program.inventory` names `{alias, package: <file>}` reads that package instead of lowering the bundle again, with the same outcomes. | Test |
| FR-355-AC-15 | A run of a clause a state machine record authors compiles it as an invariant of the record's machine, as an entity record's clause compiles on its object type; selecting the machine's invariant takes a `context` selection with an invocation. | Test |
| FR-355-AC-16 | A run of a state machine record's clause with a `context` selection over an invocation and its pre and post snapshots evaluates the machine's invariant on the chosen side: success when it holds, violation when it does not, refusal for a clause the machine does not declare. | Test |
| FR-355-AC-17 | A run of a clause of a state machine record reads the machine's transitions as data: the function `<machine>_transitions()` returns a closed set of rows `{fromState, toState, trigger, guard?}` taken from the lowered machine, so a rule checks a move against the table without the table being copied into the snapshot. A bundle that declares its own type named `<machine>_transition` keeps that type and gets no generated row type or `<machine>_transitions()` function for the machine: a clause that does not read the table still runs, and one that calls the function meets an undeclared function (`missing_declaration`), not a type error. | Test |
| FR-355-AC-18 | A snapshot fact of a fence clause's object type is written in the native value forms of FR-106: a String as `{"kind": "string", "text": "<text>"}`, a UUID as `{"kind": "uuid", "text": "<canonical UUID>"}` and a Timestamp as `{"kind": "timestamp", "nanoseconds": "<signed count>"}`, in a population object's `fields` and in a state machine context's `fields` alike. A run of a clause that reads such a fact over those forms settles by its truth (success or violation); the forms `{"string": ...}`, `{"uuid": ...}` and `{"timestamp": ...}` are not value forms and refuse `wrong-value-kind`. A clause the run refutes over such facts reports them in its separating witness in the same forms (`{"kind": "uuid", "text": ...}`, `{"kind": "timestamp", "nanoseconds": ...}`), and the run completes with a violation rather than failing to encode the witness. | Test |
| FR-355-AC-19 | A record whose `id` is not one FSL identifier (a hyphenated `SM-ORDER-LIFECYCLE`) is declared under an identifier: the lowered type's display name when that is an identifier, else the `id` with each character an identifier cannot hold replaced by `_`; a display name another declaration of the package already holds is not taken, and when the replaced `id` is held too the bundle is refused, naming both records; every identity that carries the `id` carries the new name (`ix://<package>/Order`, the `variant/` identity of each enumeration value, and each `relationship/` identity that names the type as owner or target), `check --fences --output` writes it, and a run by inventory or by package file addresses the record's clause as an invariant of that type. | Test |

## Dependencies

- [FR-056](FR-056-admit-domain-package-model-declarations.md): the bundle
  entry point that builds the domain package from the artifacts.
- [FR-030](FR-030-consume-quire-extraction.md): quire-rs extraction and the
  fence body's source map.
- [FR-004](FR-004-verify-source-maps.md): source-map verification.
- [FR-104](FR-104-check-state-clauses.md): the state-invariant check each
  body goes through.
- ADR-029 LC-1 to LC-4: the Check stage, request and outcome shape,
  cancellation and limits.

## References

- Linear QSL-62.
