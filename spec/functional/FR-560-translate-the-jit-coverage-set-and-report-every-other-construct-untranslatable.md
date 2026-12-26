---
id: FR-560
title: "Translate the JIT coverage set and report every other construct as Untranslatable"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-030
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-294
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-295
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-093
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-035
    type: references
  - target: "ix://agent-ix/filament-specification/FR-306"
    type: depends_on
---
# FR-560: Translate the JIT coverage set and report every other construct as Untranslatable

## Description

The JIT backend (`fsl-jit`, ADR-029 EB-1) SHALL publish the constructs it
translates as one typed value, `fsl_jit::coverage() -> &'static BackendCoverage`,
translate every selected entry whose constructs all lie in that coverage, and
list every other selected entry as unsupported with FR-294's
`Untranslatable` cause.

`BackendCoverage` is a seam type in `fsl-eval`'s `execution` module, beside
FR-294's types, so the parity runner (FR-563) reads a coverage without
depending on `fsl-jit`. It holds three sets: the expression forms, by their ADR-012 form
names; the value types; and the operations, each a Value-family operator over
named operand types. A construct "lies in the coverage" when its form, the
value type of every operand and result it has, and its operation are each
listed.

Preparation SHALL lower each reachable function or selected state clause
once into typed blocks with explicit control flow, kernel operations,
result representation and call kind. The Cranelift emitter SHALL consume
that plan. Lowering SHALL use a work list and charge each checked node
it lowers to the prepare step bound.

### The coverage floor

The coverage SHALL list at least:

- **Forms.** The ADR-012 `Value` family parsing forms `literal`, `name`,
  `operator`, `let`, `if`, `call`, `record` and `collection`. `name` is the
  read of a parameter or of a `let` binding, the checked syntax's `Name`
  variant. A function declaration is
  an entry, not a translated form. The form set also SHALL list forall,
  exists, present, deref, field, self, reaches and case. Seq is listed in the
  operation set for its admitted collection types.
- **Value types.** `Boolean`; `Integer`, both bounded (`Int[lo, hi]`) and
  unbounded; `Rational`; `Decimal` under the selected profile; `Text`; and
  records and collections whose members are of these types. A union type
  is not a record: the coverage lists it only if the JIT translates the
  union's construction and `case` (the `SumCase` family). The coverage
  SHALL include unions over the floor member types. A representation of coverage value types that groups several
  checked type kinds under one name (a `Record` entry that also covers a
  union as a composite) lists a union only when the JIT translates it.
- **Operations.** Every `Value`-family operator over the listed value types,
  including `present`, `forall`, `exists` and `seq`, except query `only`.
  `only` remains outside the JIT coverage because its cardinality failure
  needs the evaluator's typed, source-specific undefined payload; until the
  JIT can preserve that payload, `prepare` reports `only` as unsupported.
  The floor also includes
  `deref`, object `field`, `self`, field-edge `reaches` and union `case`, with their
  checked reference, optional, object and union operand and result types.
  `reaches` here is FR-107's traversal along a checked model field edge.
  FR-365's relationship-extent `ReachesEnd` operation is distinct and stays
  outside this floor until its own translation is admitted; a backend that
  lists the `reaches` form but not that operation reports it unsupported.
  Record field reads remain included. Iteration and early-stop order SHALL
  equal the interpreter, including empty quantifier domains, absent optional
  values, unreachable objects and cycles in reaches.

The JIT may list more. Every construct it lists is held to the interpreter by
the parity gate (FR-563), and an entry whose constructs all lie in the
coverage is never listed unsupported.

### Clause entries and the records beside the evaluation

A clause entry SHALL reproduce the interpreter's complete clause evaluation:
its Evaluation, quantifier stop reports, authored comparison reports, trail
and receiver path. The seam's `evaluate` remains the Evaluation projection;
`PreparedEntries::evaluate_clause` SHALL expose the existing ClauseEvaluation
with the same clause, admitted-observation, bounds and cancellation inputs. It
SHALL NOT re-evaluate a clause to recover detail records.
The existing FR-265 derivation consumes those reports unchanged, including
occurrence identities, deciding-element order and receiver provenance.
This supersedes the phase-1 exemption from reproducing the records beside
Evaluation; it does not add a new unsupported cause.

### The cause of an untranslatable entry

For an entry with a construct outside the coverage, `prepare` lists the entry
with `UnsupportedEntry { backend: Jit, cause: Untranslatable { construct,
location } }` (FR-294), naming the first such construct in clause-node order
and its source `Location`:

| The first construct outside the coverage is | `construct` |
| --- | --- |
| a form the coverage does not list, of any family | `ExpressionForm(name)`, `name` its ADR-012 form name |
| a construct of a listed form with an operand, result or binding whose value type the coverage does not list | `ValueType(t)`, `t` that value type |
| a listed form and types, but an operation the coverage does not list | `Operation(k)`, `k` the operation's node key |
| a `call` to a function the JIT lists unsupported | `Operation(k)`, `k` the node key of the `call` |

The node key `k` of a checked operation is the `NodeKey` of the FR-322 node
that FR-093 lowers the operation to, which `check` exposes on the checked
operation (FR-093 "One node per checked expression"); the `Location` is the
operation's own site.

The phase-2 floor includes the formerly excluded forms with these ADR-012
names: `forall`, `exists`, `present`, `deref`, `field`, `reaches`, `self`
and `case`, and the Value-family `seq` operation. These names SHALL be
reported as supported, rather than retained as an unconditional exclusion
list. Constructs genuinely outside the published floor retain the cause
precedence above. Protocol or temporal constructs not admitted by this floor
remain unsupported on the selected backend; execute never falls back.

An entry the JIT cannot prepare because the operating system refuses
executable memory (a `PROT_EXEC` `mmap` or `mprotect` denied, as on a
hardened Linux) is listed unsupported with
`UnsupportedCause::EnvironmentRefused(ExecutableMemoryRefused)` (FR-294), for
every selected entry, and `prepare` returns `Ok`. This cause belongs to FSL's
seam type `UnsupportedCause`; it is not a result cause of FSpec's FR-331
provider envelope, whose `unsupported` causes are a closed set that holds no
executable-memory member. FSL reports it only as an `UnsupportedEntry`
(FR-294) and exit 21 (FR-285), and emits no FR-331 cause for it. The refusal is not a
`PrepareFailure::Fault`, and a `call` on such an entry returns
`CallFailure::Unsupported` with that entry (FR-294), which the driver
reports as unsupported, exit 21 (FR-285).

The callee in the last row is listed with its own cause. When a form is
unlisted, its row wins over the value-type row for the same construct; when
the form is listed and a type is not, the value-type row wins over the
operation row.

## Inputs

A checked package and the selected entries (FR-294).

## Outputs

`BackendCoverage`; the prepared entries and `PreparedEntries::unsupported`.

## Behavior

- The JIT shall return its coverage from `fsl_jit::coverage()`, holding at
  least the coverage floor.
- When every construct of a selected entry lies in the coverage, the JIT's
  `prepare` shall translate the entry without listing it unsupported.
- When a selected entry has a construct outside the coverage, the JIT's
  `prepare` shall list the entry unsupported with the `Untranslatable` cause
  the table gives for the first such construct in clause-node order.
- When a selected entry is listed unsupported, the JIT's `prepare` shall
  prepare the other selected entries.
- The JIT SHALL translate each extended floor construct with the
  interpreter's order and exact semantics.
- The JIT SHALL reproduce FR-265's clause detail records beside Evaluation
  and expose them without a second evaluation through evaluate_clause.
- When the operating system refuses the JIT executable memory, the JIT's
  `prepare` shall return `Ok` with every selected entry listed unsupported
  with `EnvironmentRefused(ExecutableMemoryRefused)`, and shall not return
  `PrepareFailure::Fault`.
- When a translated entry calls a function the JIT lists unsupported, the
  JIT's `prepare` shall list the calling entry unsupported with
  `Operation(k)`, `k` the node key of the `call`.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-560-AC-1 | `fsl_jit::coverage()` lists the floor forms, the floor value types (`Boolean`, bounded and unbounded `Integer`, `Rational`, `Decimal`, `Text`, and records and collections of them) and every `Value`-family operator over them except query `only`; preparing an entry containing `only` reports it as an unsupported operation. | Test (TC-1380, TC-1381) |
| FR-560-AC-2 | The JIT prepared over each of the 10,000 units the FR-295 parity program generator yields at the default seed, every function selected, lists unsupported only entries whose first outside construct is one the table names, and lists no entry whose constructs all lie in the coverage; prepared over `add(a: Integer, b: Integer): Integer { a + b }`, `half(a: Rational[-9, 9; 1, 9], h: Rational[1, 1; 2, 2]): Rational[-9, 9; 1, 18] { a * h }` and `name(t: Text[0, 8; nfc]): Text[0, 8; nfc] { t }`, it lists none of the three unsupported. | Test (TC-1380) |
| FR-560-AC-3 | For a form and a value type that `coverage()` does not list (the test takes the `SumCase` form `case` and the type `Timestamp` when unlisted, and otherwise the first unlisted ADR-012 form and K2 value type), an entry whose first outside construct is that form is listed with `ExpressionForm(<its name>)`, one whose first outside construct is a parameter of that type with `ValueType(<that type>)`, each with that construct's `Location`; an entry that calls the first entry is listed with `Operation(k)`, `k` the node key of the `call`, while the first entry keeps its own cause; and the other selected entries are prepared. | Test (TC-1381) |
| FR-560-AC-4 | Over a property-generated set of entries built from the listed forms and types, the JIT lists none unsupported, and over the same entries with one construct replaced by an unlisted form, each is listed with that form's `ExpressionForm` cause. | Test (TC-1381) |
| FR-560-AC-5 | Over one admitted entry each for forall, exists, present, deref, an object field read, field-edge reaches, self, case and seq using floor types, prepare lists none unsupported and each run equals the interpreter including empty domains, a quantifier early stop, absent reference, cyclic field-edge reaches and both case branches. FR-365 relationship-extent `ReachesEnd` is a distinct unlisted operation and remains unsupported. FR-563 records neither difference nor coverage-gap for the listed entries. | Test (TC-1381) |
| FR-560-AC-6 | With a test executable-memory provider that denies every request (standing in for a `PROT_EXEC` refusal), `prepare` over three selected entries returns `Ok`, `unsupported` lists all three with `UnsupportedCause::EnvironmentRefused(ExecutableMemoryRefused)`, `PrepareFailure` is not returned, `call` on each returns `CallFailure::Unsupported` with that entry, and the exit code of the resulting outcome is 21; with the provider allowing the request, the same entries are translated. | Test (TC-1381) |
| FR-560-AC-7 | A selected state clause using self and quantifiers returns the same complete ClauseEvaluation as the interpreter through evaluate_clause. FR-265's derivation yields the same settlement basis and witness over its AllBelow, SomeAtLeast, GuardedAll and authored-comparison fixtures, including occurrence keys, stop index, deciding value, comparison operands, trail and receiver path; evaluate is the Evaluation projection of that one evaluation. A deliberately changed detail record fails the clause parity comparison. | Test |
| FR-560-AC-8 | An entry whose parameter is a union over floor types, with and without case, is translated; coverage lists that union and the form name. A union containing an unlisted member type retains ValueType with the first offending construct's Location. Name reads in add(a: Integer, b: Integer): Integer remain translated. | Test |
| FR-560-AC-9 | Preparation visits checked expression nodes without growing the caller stack with expression depth. On a 512 KiB caller stack an admitted function at expression depths 10,000 and 100,000 translates and matches the interpreter, or preparation returns a typed caller limit. Expression depth itself is not an unsupported construct. | Test |

## Dependencies

- ADR-029 EB-1, EB-4 rule 6, EB-7: the JIT backend and its unsupported
  entries.
- ADR-012: the family form names.
- [FR-294](FR-294-run-every-execution-backend-behind-one-seam.md): `UnsupportedEntry`, `UntranslatableConstruct` and clause-node order.
- [FR-093](FR-093-lower-checked-value-expressions-to-fr-322-terms.md): the node key of a checked operation.
- [FR-295](FR-295-return-interpreter-outcomes-from-jit-and-aot.md): the parity program generator.
- [FR-563](FR-563-run-the-parity-gate-and-fail-on-any-difference-from-the-interpreter.md): the gate that fails on a coverage gap.
- FSpec FR-306: an entry a backend cannot translate settles unsupported for
  that entry only.

## References

- QSL-393 (V1-A06a): checked-only AOT and JIT.
- [ADR-035](../decisions/ADR-035-jit-code-generator-selection-criteria.md): the code generator, which this coverage does not depend on.
