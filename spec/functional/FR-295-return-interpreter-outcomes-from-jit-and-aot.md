---
id: FR-295
title: "Preserve completed semantics across the JIT and AOT backends"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-030
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-294
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-277
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-563
    type: references
  - target: "ix://agent-ix/filament-specification/FR-306"
    type: depends_on
  - target: "ix://agent-ix/filament-specification/FR-331"
    type: depends_on
---
# FR-295: Preserve completed semantics across the JIT and AOT backends

## Description

A JIT or AOT run SHALL preserve the interpreter's completed semantics for
the same package, entry, arguments, environment and applicable value and
search limits (ADR-029 EB-4):

1. **Determinism.** The result depends only on those inputs. Generated code
   reads no clock, random source, environment or thread state, and visits
   collections in the interpreter's canonical order.
2. **Exact arithmetic.** Every value operation has `filament-exact` semantics:
   integers and rationals are exact, and decimal and IEEE operations follow
   the selected profile exactly. Generated code takes a machine-width fast
   path only where a checked bound shows the exact result fits, and calls the
   kernel for every other operation.
3. **Outcomes.** Completed semantic values match the interpreter. Value-limit
   and search-limit outcomes identify the same setting, bound, needed amount
   or count, and route position. Deadline and cancellation outcomes may differ
   between backends and machines and are never verdicts.
4. **Limits.** Caller value and search limits bound a run, checked explicitly
   (FR-277). Runtime frames are bounded by `evaluation.live_occurrences` and
   retained storage by the owning byte limits (NFR-130); depth itself is not
   a limit. Recursive groups use bounded frame admission. Preparing generated
   code is bounded by `prepare.code_bytes`; prepare work is bounded by its
   own discrete translation count, not kernel charges.
6. **Failures.** An internal error of the backend is `Fault` (exit 30) and
   never a verdict. An entry the backend cannot translate settles
   unsupported for that entry, listed by `unsupported` with FR-294's
   `UnsupportedEntry` and cause `Untranslatable { construct, location }`
   naming the first construct it cannot translate. A host refusal of a
   resource every entry needs lists every selected entry with FR-294's
   `EnvironmentRefused` cause.
7. **No effects.** Generated code performs no I/O and calls only the kernel
   and the semantic-value runtime.

The outcome carries no member naming the backend that ran.

Each non-interpreter backend runs the conformance corpus and generated
programs against the interpreter, and any difference fails the gate (ADR-029
EB-5, FSpec FR-306-AC-1). The conformance corpus is the set of run vectors
FR-563 selects as parity cases (the `runtime`/`run` vectors it reads in place
through FR-350), each with its one decoded argument assignment.

### The parity program generator

The gate's generated programs come from one seeded generator. Given a 64-bit
seed and a count, it yields that many native source units, each with its
argument tuples, and the same seed and count yield byte-equal units and
tuples. The gate's default seed is `0x51534C2D4A495431` (the ASCII bytes
`FSL-JIT1` read as a big-endian `u64`); the caller may supply another.

- **Forms.** A unit is built from ADR-012's `Value` family parsing forms:
  literals, operators, `let`, `if`, calls, records, collections and function
  declarations, quantifiers, presence, model access, union case and seq.
  Units also contain checked state-clause entries with their admitted
  observation fixtures; clause detail records are compared as well as the
  Evaluation projection (FR-560).
- **Types.** Parameters and results range over `Boolean`, bounded `Int`,
  bounded `Rational`, bounded `Decimal` and bounded `Text`, and records,
  collections, optional values and unions over them; generated model clauses carry the corresponding admitted object and reference types.
- **Size.** A unit holds 1 to 8 `pure` functions, each with 0 to 4
  parameters and a body of 1 to 256 expression nodes. The seeded schedule
  includes bodies
  above 64 nodes, self-recursive and mutually recursive groups with bounded
  terminating arguments, and non-tail recursive calls. Recursive depth is
  bounded by the generated arguments and caller resources, not by a backend
  fixed-depth cap.
- **Entry schedule.** At the default count of 10000, at least 100 admitted
  units each contain self recursion, mutual recursion, non-tail recursion,
  a body above 64 nodes, forall, exists and a clause entry. The generator
  supplies admitted observations for clauses and bounded call arguments for
  recursive functions. These categories may overlap. The parity runner
  SHALL compare generated clauses through evaluate_clause, including the
  FR-265 records, twice on each non-interpreter backend, using its existing
  difference and nondeterministic findings for any mismatch. Existing corpus
  selection and unbuildable-case rules of FR-563 remain unchanged.
- **Admission.** Only units that `check` admits count toward the requested
  count; the generator draws again for a unit `check` refuses, and the gate
  reports how many it discarded. The gate bounds those refused draws and
  fails when they pass the bound (FR-563 `generator-exhausted`).
- **Arguments.** Each function gets 4 argument tuples within its declared
  parameter types, among them each bounded `Int` parameter's two range ends
  and, where a body divides by a parameter, a zero divisor.
- **Report.** A difference names the seed, the unit's index, the unit's
  source bytes, the entry, the arguments or admitted clause observations and
  both outcomes, including clause detail records where applicable; running the
  generator with that seed and taking that index reproduces the unit.

FSL owns the AOT backend, the crate `fsl-aot` (ADR-029 EB-6), which builds
and runs the generated artifact and meets every rule above. FSL's
code-generation boundary for AOT is the v2 package (ADR-029 EB-6). CG
generates from S5 IR, negotiated per item before emission. An item not
settled `supported` emits nothing (FSpec FR-331-AC-2). The generated artifact
is FR-331 `artifacts` bytes with a source map keyed by occurrence key. A
runtime monitor is another `generate` target behind the same boundary.

## Inputs

A checked package, an entry, arguments, an environment, value and search
limits, storage limits and `PrepareLimits`.

## Outputs

`Evaluation<Value>` or `CallFailure`, as the interpreter's; `PrepareFailure`
from `prepare`.

## Behavior

- Completed values shall have equal language semantics across the
  interpreter, JIT and AOT.
- When a value or search limit is reached, each backend shall return a stop
  naming the same setting, bound, needed amount or count, and route position
  for the same operation and inputs.
- Deadline and cancellation stops shall preserve their cause but may occur
  at different operations across backends or machines. They are not verdicts.
- A JIT or AOT run shall not fail by exhausting the native stack at any
  nesting depth.
- When a `PrepareLimits` bound is reached, `prepare` shall return a `Limit`
  failure naming the bound.
- If a backend reaches an internal error, then it shall return `Fault`.
- The outcome shall hold no member naming the backend that ran.
- The parity gate shall compare completed semantics and value-limit and
  search-limit outcomes across each backend and the interpreter. It shall not
  compare deadline/cancellation stops, diagnostic steps, or internal work.
- The parity gate shall take its generated programs from the parity program
  generator, at the gate's default seed unless the caller supplies another.
- The parity program generator shall yield byte-equal source units and
  argument tuples for the same seed and count.
- The parity program generator shall count only units that `check` admits.
- If the parity gate finds a difference, then it shall report the seed, the
  unit's index, its source bytes, the entry, the arguments and both
  outcomes.
- When a backend lists a generated entry as unsupported, the parity
  gate shall list the entry with its cause in its report and compare every
  other entry.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-295-AC-1 | Over the conformance corpus (FR-563's run vectors, each as one case with its one argument tuple) and the 10,000 programs the parity program generator yields at the gate's default seed, each completed result has equal language semantics across backends; a deliberately wrong backend that rounds one decimal operation fails the gate, naming the program and both values. | Test (TC-779) |
| FR-295-AC-2 | The first 1,000 generated programs include cases whose results exceed a named value limit; on each backend the same input and limit produces the same setting, bound, needed amount and source location. | Test (TC-780) |
| FR-295-AC-3 | Search cases that reach state, transition, candidate and iteration bounds produce the same setting, bound, needed count and route position across the interpreter and each supporting backend. Generated-code storage that exceeds `prepare.code_bytes` is refused before the bytes are retained. | Test (TC-780) |
| FR-295-AC-4 | A backend made to hit an injected internal error returns `Fault`, exit 30, and no value. Completed result documents for the same call have equal semantic values; diagnostic-only steps and stop positions for deadline/cancellation are not compared. | Test (TC-780) |
| FR-295-AC-5 | The gate's default seed is `0x51534C2D4A495431`. Two generator runs at the default seed and count 10,000 yield byte-equal source units and argument tuples, and a run at another seed yields a different first unit. Every unit the run yields is admitted by `check`, holds 1 to 8 functions of 0 to 4 parameters with bodies of 1 to 256 expression nodes, and meets the Entry schedule, including recursive groups and admitted clause fixtures. Over the 10,000 units, each of the original eight Value forms and each of the five scalar types occurs in at least 100 units, every bounded `Int` parameter's tuples include both range ends, and the interpreter's outcomes include at least one `Completed` and one `Undefined`. A gate run with FR-295-AC-1's rounding backend names the seed, the unit's index, its source bytes, the entry, the arguments and both outcomes, and regenerating at that seed and index yields byte-equal source. | Test (TC-779) |
| FR-295-AC-6 | A test backend that cannot translate one expression form, run through the gate at the default seed, lists each generated entry using that form as unsupported with `UnsupportedEntry { backend, cause: Untranslatable { construct: ExpressionForm(<the form's name>), location } }`, `location` the form's first use in the entry; the gate report lists each such entry with its `UnsupportedEntry`, and compares completed semantics and deterministic value/search-limit stops for every other supported entry; the same backend with FR-295-AC-1's rounding fault added fails the gate. | Test (TC-779) |
| FR-295-AC-7 | Two default-seed runs reproduce identical extended units and admitted clause fixtures and meet every Entry schedule count. Selected generated clauses compare completed semantics and deterministic value/search-limit stops. Deadline and cancellation stops, diagnostic step counts, and internal implementation work are excluded from backend parity. | Test (TC-780) |

## Dependencies

- ADR-029 EB-4 to EB-7: equivalence, parity, the AOT boundary and the JIT.
- [FR-294](FR-294-run-every-execution-backend-behind-one-seam.md): the seam.
- [FR-277](FR-277-bound-every-lifecycle-operation-by-caller-limits.md): caller limits.
- FSpec FR-306: AOT and JIT parity, as the FSpec half in References aligns it; FSpec FR-331-AC-2:
  an unsupported item emits nothing.

## Overlap

FSL owns the AOT backend, the crate `fsl-aot` (ADR-029 EB-6); the driver and CG own lowering and generation with the AOT target. The JIT's
code generator is Cranelift (ADR-035); these rules bind any generator.

## References

- QSL-393 (V1-A06a): checked-only AOT and JIT.
- QSL-390 (ARCH-50): owner ruling 3, recorded on the ticket.
- RES-56 and ADR-035: the JIT code generator (Cranelift), which these rules do not depend on.
- FSpec FR-306 (STD-141): the FSpec half.
