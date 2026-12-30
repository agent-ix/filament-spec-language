---
id: FR-710
title: "Author a domain package in an FSL model unit"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-002
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-056
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-569
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-154
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-208
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-152
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-610
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-027
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-810
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-866
    type: depends_on
  - target: ix://agent-ix/filament-core-data/FR-095
    type: references
---
# FR-710: Author a domain package in an FSL model unit

## Description

When an author writes a model unit, the compiler SHALL compile it to one
domain package document in the form FSpec FR-154 admits (an FCD semantic IR
2.0.0 domain package, serialized with RFC 8785), with every node, member,
`origin`, multiplicity and `constructs` entry that admission requires.

When a package input supplies a model unit under a domain package identity,
the compiler SHALL admit the compiled document in place of a supplied
document.

A model unit is the language's own route to a domain model. It declares
everything a domain package holds: object types with fields, identity,
supertypes, relationships, operations, frames and contract clauses; value,
record, tuple, variant, option and map types; event types, state machines,
processes, persistence interfaces and namespaces; populations; dimensions and
units; and the systems Interface, Part, Port, Connection and Allocation
constructs (FR-208). A newcomer writes a model in the same notation as the
rules over it, in a few lines, and never writes or generates the JSON
document by hand. The document stays the one interchange form: model intake
(FR-056, FSpec FR-154) admits the compiled document exactly as it admits a
document lifted from spec artifacts, and nothing downstream knows which
route produced it.

## Inputs

- A model unit: UTF-8 source in the grammar below, its source identity and
  the authored locator from which its origin path is projected.
- Optionally, the identity a package input supplies it under.

## Outputs

- One domain package document whose `package` is the unit's `domain`
  identity, and whose bytes are the RFC 8785 serialization of that document.
- Or located refusals at the model unit's source spans and no document.

## Behavior

### Grammar

A model unit is written in the shared-grammar notation; `header`, `field`,
`type-ref`, `parameter`, `block`, `frame-clause`, `population-member`,
`record-decl`, `enum-decl`, `tuple-decl`, `union-decl`, `alias-decl`,
`dimension-decl` and `unit-decl` are the existing productions. The model-unit words
`domain`, `extends`, `identity`, `redefines`, `relationship`, `ordered`, `unique`,
`event`, `transition` and `symmetric` are reserved spellings. The contextual
model-unit words are `abstract`, `allocate`, `connection`, `consumes`, `emits`, `inout`,
`interface`, `inverse`, `machine`, `members`, `namespace`, `object`, `occurs`,
`open`, `operation`, `out`, `part`, `persists`, `population`, `port`, `process`,
`states`, `step`, `store`, `subsets` and `term`. Each is a keyword only where
its declaration or clause begins, and an ordinary identifier everywhere else,
including inside model-unit bodies.

The name of a field, relationship or operation of an object, event, machine,
process, store or interface is a `member-name`: any identifier spelling, a
reserved word of the shared grammar included (`role`, `release`, `send`,
`clock`), since no reserved syntax can stand there and a use of the name
follows `.` or `::`. Every other declared name, a record field and an enum
case included, is an `ident`.

The `domain` string is the package identity the compiled document declares and
SHALL have the semantic IR `packageIdentity` segment form: at least two
`/`-separated segments, each a lowercase letter or digit followed by lowercase
letters, digits, `.`, `_` or `-`. The package identity is preserved in full in
the package and construct module identities. Any other string refuses
`invalid_model_binding`/`malformed-declaration` at the string. FCD admission
uses the public `agent-ix-semantic-ir` validator; its package identity contract
must accept this segment form for a hierarchical model unit to be admitted.
Comments and white space before the header do not change what the source is.

Clause text in a model unit resolves names as FSpec FR-470 states for a
domain package's own clauses. A case of an `enum` or `union` is therefore
written `N::E::case`, where `N` is a `namespace` of the unit whose `members`
list the declaring type. `E::case`, `case` alone and any spelling through the
domain string or an importer's model alias do not resolve, and a unit with no
namespace listing the type cannot name a case in that type's clauses.

```ebnf
model-unit       = header, 'domain', string, ';', { domain-decl }, EOF ;
domain-decl      = domain-object | record-decl | enum-decl | tuple-decl
                 | union-decl | alias-decl | map-decl | dimension-decl
                 | unit-decl | event-decl | machine-decl | process-decl
                 | store-decl | namespace-decl | population-decl
                 | interface-decl | part-decl | port-decl
                 | connection-decl | allocation-decl ;
domain-object    = [ 'abstract' ], 'object', ident,
                   [ 'extends', ident, { ',', ident } ],
                   [ 'identity', '(', ident, { ',', ident }, ')' ],
                   '{', { object-body }, '}' ;
object-body      = domain-field | relationship | domain-operation
                 | invariant ;
domain-field     = member-name, ':', type-ref, [ '?' ], [ multiplicity ],
                   [ 'subsets', ident ], [ 'redefines', ident, '::', member-name ],
                   ';' ;
multiplicity     = '[', uint, ',', ( uint | '*' ), ']',
                   [ 'ordered' ], [ 'unique' ] ;
relationship     = 'relationship', member-name, ':', ident, multiplicity,
                   [ 'inverse', ident, multiplicity ], ';' ;
domain-operation = 'operation', member-name,
                   '(', [ parameter, { ',', parameter } ], ')',
                   [ ':', type-ref ],
                   [ 'redefines', ident, '::', member-name ],
                   { frame-clause },
                   ( ';' | '{', { contract }, '}' ) ;
contract         = ( 'pre' | 'post' ), ident, block, ';' ;
invariant        = 'invariant', ident, block, ';' ;
map-decl         = 'map', ident, '=', 'Map', '<', type-ref, ',', type-ref,
                   '>', '[', uint, ',', ( uint | '*' ), ']', ';' ;
event-decl       = 'event', ident, '{', { domain-field | invariant },
                   'occurs', ident, ';', '}' ;
machine-decl     = 'machine', ident, [ 'extends', ident, { ',', ident } ],
                   '{', { domain-field | domain-operation | invariant },
                   'states', '(', ident, { ',', ident }, ')', ';',
                   { transition }, '}' ;
transition       = 'transition', ident, '->', ident, 'on', ident,
                   [ 'when', block ], [ 'emits', ident, { ',', ident } ], ';' ;
process-decl     = 'process', ident, [ 'extends', ident, { ',', ident } ],
                   '{', { domain-field | domain-operation | invariant },
                   { step }, '}' ;
step             = 'step', ident, ':', ident,
                   [ 'consumes', ident, { ',', ident } ],
                   [ 'emits', ident, { ',', ident } ], ';' ;
store-decl       = 'store', ident, 'persists', ident, { ',', ident },
                   '{', { domain-operation }, '}' ;
namespace-decl   = 'namespace', ident, '{',
                   [ 'members', ident, { ',', ident }, ';' ],
                   { 'term', ident, '=', string, ';' }, '}' ;
population-decl  = [ 'open' ], [ 'symmetric' ], 'population', ident, ':',
                   ident, { ',', ident }, ';' ;
interface-decl   = 'interface', ident, '{',
                   { domain-field | domain-operation }, '}' ;
part-decl        = 'part', ident, ':', ident, multiplicity, 'in', ident, ';' ;
port-decl        = 'port', ident, ':', ident, multiplicity,
                   ( 'in' | 'out' | 'inout' ), 'on', ident, ';' ;
connection-decl  = 'connection', ident, ident, '.', ident,
                   ( '->' | '<->' ), ident, '.', ident, ';' ;
allocation-decl  = 'allocate', ident, 'from', ident, [ '::', ident ],
                   'to', ident, ';' ;
```

S1 SHALL parse a model unit through the same entry point as any FSL source,
recognizing it by the `domain` declaration that follows its header, and SHALL
admit its concrete syntax tree under the same limits, rendering and
diagnostic rules (FR-001). A complete-V1 unit and a model unit never share a
source: `domain` after a `profile` or `model` declaration is
`invalid_syntax`/`unexpected-token` at `domain`.

A model unit names only its own declarations and native types: a type name
in a model unit is one segment. Clause bodies (`block`) are FSL expressions
over `self`, the operation's parameters, `result` and `pre(...)`, exactly as
a state clause on the declaring type reads them (FR-104).

### Collection-valued fields

For a supported field consumed through the shared `read_object` lowering route
(object, record, event, machine, process or interface), whose outer type reference
is `Sequence<T>`, `Set<T>`, `Bag<T>` or `OrderedSet<T>`, the compiler SHALL use
the single shared type
lowering contract: lower `T` as the field's element `value_type` and lower the
collection's inclusive bounds and kind to the field's admitted
`Multiplicity` ([FSpec FR-154](https://github.com/agent-ix/filament-specification/blob/main/spec/functional/type-model/FR-154-admit-domain-package-model.md);
[FSpec FR-322, “Model-owned members,” step 4](https://github.com/agent-ix/filament-specification/blob/main/spec/objects/interfaces/FR-322-checked-package-artifact.md#model-owned-members)). The collection constructor does not
become a separate field value-type node. Its `ordered` and `unique` flags
SHALL be, respectively: Sequence `(true, false)`, Set `(false, true)`, Bag
`(false, false)` and OrderedSet `(true, true)`. The collection bounds and
kind define the member multiplicity. When the collection type has no explicit
bounds, the member multiplicity defaults to lower `0` and no upper bound.
Field presence `?` remains a separate property; without `?`, the field
remains required. This contract has one
lowering route for all four constructors. It SHALL retain a nested
non-collection element type (for example, Option) through the existing
type-reference representation. This contract covers one outer collection
wrapper over its element type; it does not require a representation for
nested collection wrappers or their cardinalities. The element type may be a
bounded inline integer such as `Int[0,9]`, which SHALL lower by the same
generated scalar alias and inclusive constraints as a field-level `Int[0,9]`.
An operation result of `Option<T>` SHALL consume the complete type-reference
syntax and lower to an admitted generated Option value type whose `inner`
resolves to `T`. Its identity SHALL be one package artifact-id segment in a
dedicated hyphenated operation-result namespace, with the owner and operation
encoded by their UTF-8 byte lengths and names, such as
`ix://<domain>/operation-option-result-4-Ring-7-dequeue`. This identity
mapping SHALL be injective over owner/operation pairs and disjoint from
authored FSL type identifiers, whose grammar does not admit hyphens, and from
field-option identities of the form `Option_<owner>_<field>`.

When the resulting field multiplicity is `[1,1]`, the model-owned member
meaning SHALL be the element type `T` regardless of the collection's
`ordered` or `unique` flags, as FSpec FR-322 “Model-owned members” step 4
requires. The field still retains the authored `[1,1]` multiplicity and its
collection flags. The `typeRef` names `T`; the collection wrapper is not
emitted as a separate value-type node.

The refusal for a separate field-multiplicity suffix after a collection
wrapper SHALL be checked on every supported declaration route that consumes
fields through the shared reader and whose grammar permits that independent
suffix: object, event, machine and process. It SHALL not be bypassed by
declaration form or by an optional-presence marker. Record and interface fields
use ordinary `Field` grammar without a separate `DomainMultiplicity` suffix;
collection lowering still applies to them. Interface postprocessing SHALL
retain collection-constructor `ordered` and `unique` flags, including Set's
`unique=true` and OrderedSet's `ordered=true, unique=true`, while preserving
the existing `unique=false` behavior for non-collection interface fields.
Store declarations have no fields.

The field grammar permits a collection type reference, an optional
field-presence marker, and a separate field multiplicity suffix. A collection
constructor's implicit unbounded cardinality (lower `0`, no upper) is a
meaning even when the type reference has no explicit bounds; an explicit
type-reference bound is another meaning. Because an FR-154 field has only one
`Multiplicity`, any separate field multiplicity suffix on a collection field
SHALL refuse `invalid_model_binding`/`unpreserved-model-meaning` at that
suffix, whether or not the type reference also has explicit bounds. It SHALL
emit no package document and SHALL NOT silently replace the collection
meaning.

For example, `slots: Sequence<Option<Boolean>>[2,2];` SHALL compile as a field
whose `typeRef` resolves to the admitted Option type, whose `inner` resolves
to native Boolean, and whose field multiplicity is lower `2`, upper `2`,
ordered `true`, unique `false`. The field is required. The field and generated
type nodes retain the model unit's source identity and source spans.

An invariant declared on a model-unit type is a type-level invariant under
FR-366. A run request selects it with a `value_invariants` entry inside
`items.selections`, not by a unit state-clause name. When a named clause selection names that invariant
and the consuming unit declares no state clause of the same name, the
compiler SHALL preserve FR-109's `missing_declaration`/`missing-name` refusal
at `select`. Its message SHALL explain that only unit state clauses are
selected by name and explain the type-invariant selection placement: put
`{"value_invariants":{"snapshot":"current"}}` in `items.selections`.

This guidance applies only to ordinary `Clause` and `ClauseWithPath`
selections. A missing function or temporal selection, or a report projected
without its selection, SHALL retain its existing missing-name record
without this state-clause guidance.

### Compilation

The compiler SHALL map each declaration to the document node FSpec FR-154
admits for it, under the FR-208 meaning in this table, and SHALL write one
`constructs` entry for each kind it uses and none for a kind it does not use:

| Declaration | FR-208 meaning |
| --- | --- |
| `object` (with `relationship` members, a relationship of the document) | `filament.meaning.model.object-type/v1` |
| `type` alias of a native type | `filament.meaning.model.value-type/v1` |
| `record` | `filament.meaning.model.record-value-type/v1` |
| `tuple` | `filament.meaning.model.tuple-value-type/v1` |
| `enum`, `union` | `filament.meaning.model.variant-type/v1` |
| `event` | `filament.meaning.model.event-type/v1` |
| `machine` | `filament.meaning.model.state-machine/v1` |
| `process` | `filament.meaning.model.process/v1` |
| `store` | `filament.meaning.model.persistence-interface/v1` |
| `namespace` | `filament.meaning.model.namespace/v1` |
| `population` | `filament.meaning.model.population/v1` |
| `interface` | `filament.meaning.systems.interface/v1` |
| `part`, `port`, `connection`, `allocate` | `filament.meaning.systems.part/v1`, `port/v1`, `connection/v1`, `allocation/v1` |

`Option<T>` field types and `map` declarations become the document's option
and map value types, and `dimension` and `unit` its dimension and unit nodes.
Each declaration's IR node identity is `ix://<domain identity>/<name>`, each
member's `<owner identity>/<member name>`, and each relationship's
`ix://<domain identity>/relationship/<Owner>-<name>-<Target>`. Every type,
field, operation, parameter and enum case carries an `origin` naming the model
unit's source identity and the span of its declaration. Every field carries
an explicit multiplicity: `[1, 1]` when none is written, the presence
`optional` when `?` is written, and the written bounds and flags otherwise.
Every `pre`, `post` and `invariant` carries the clause language that FR-056
admits for an FSL clause and the block's expression text. A population
without `open` has extent `closed`. The document's `contractVersion` is
`2.0.0` and its `package` is the `domain` string.

The compiled bytes SHALL be a function of the model unit's source bytes,
source identity and projected origin path. Equal values of these three
inputs SHALL give equal compiled bytes. A locator enters those bytes only
through its projected origin path; it never supplies or changes source
identity (FR-001).

A request's model-unit file operand SHALL resolve under FR-026's local-file
rules, including parent-relative operands. The compiler SHALL retain the
offered source authority, identity and authored display path. A generated IR
origin's path SHALL satisfy the IR wire-path contract; that interchange path
is not a restriction on the file operand or a replacement for the retained
authored display path. The compiler SHALL project the locator without
filesystem access or working-directory resolution, in this order:

1. Convert backslashes to forward slashes, then normalize lexically under
   the host's `std::path::Path` component semantics: drop `.` components and
   resolve each normal-name/`..` pair. Preserve a root or prefix and every
   unresolved leading `..`; write separators as forward slashes.
2. If that result satisfies the IR relative wire-path contract, use it.
   An already normalized valid relative path is unchanged.
3. Otherwise use the original locator's final filename under the host's
   `std::path::Path::file_name` semantics, if it satisfies that wire-path
   contract; otherwise use `model-unit.fsl`.

Thus `models/shop.fsl` and `sub/../models/shop.fsl` project to the same
origin path and, with fixed source bytes and identity, equal compiled bytes.
Different projected paths change only the generated origin and source-span
path members. This projection adds no file-permission boundary: the request
layer still decides whether an absolute or parent-relative operand is read.

For an inline bounded Integer field type, the compiler SHALL generate the
existing [FSpec FR-154](ix://agent-ix/filament-specification/FR-154)
integer scalar-and-constraints value type and make the field's `typeRef`
name it, using [FCD FR-095](ix://agent-ix/filament-core-data/FR-095)'s
constrained-field identity `ix://<domain identity>/<Owner><Field>`, where
`Owner` is the declaring type name verbatim and `Field` is the field's slug
with its first character upper-cased. The generated definition and its
bounds SHALL retain the model's source identity and the inline type's span
from its type name through its closing `]`. A collision with an authored or
another generated type identity SHALL refuse under the existing
`ambiguous_declaration`/`ambiguous-name` rule, at that inline type span,
with no document written.

An inline bounded Integer operation parameter or result SHALL use the same
scalar-and-constraints representation and source-span rules. Its generated
type identity is `ix://<domain>/<Owner><U(operation)>Parameter<U(parameter)>`
for a parameter and `ix://<domain>/<Owner><U(operation)>Result` for a result.
`Owner` is the declaring type name and `U` is the capitalized slug used by
FCD FR-095's constrained-field identity convention. These generated types
participate in the same declaration collision check as bounded field types;
the compiler SHALL NOT widen a bounded parameter or result to native Integer.

### Systems declarations and endpoint qualifiers

When compiling a `connection C p.outlet -> q.inlet;` or its `<->` form,
the compiler SHALL resolve `p` and `q` as Parts and `outlet` and `inlet` as
Ports of this model unit, checking that each Port's declared owning Part is
the Part written before its dot. The qualifier is an ownership assertion;
it does not create a nested declaration identity. The compiled connection's
ends name the Ports' own `ix://<domain>/<port name>` identities. `->` writes
`source-to-target`, and `<->` writes `bidirectional`; each end has
multiplicity `[1, 1]`, unordered and unique.

If a qualifier or Port name is absent, then the compiler SHALL refuse
`missing_declaration`/`missing-name` at that name. If a qualifier names a
declaration other than a Part, or an end names a declaration other than a
Port, then the compiler SHALL refuse `invalid_model_binding`/`wrong-export`
at that name, retaining required and actual kinds. If a Port belongs to a
different Part than the written qualifier, then the compiler SHALL refuse
`invalid_model_binding`/`malformed-declaration` at the qualifier, retaining
the Port and the written and declared owning Part keys, with no document.

The model-unit compiler SHALL preserve the Part's owner, declared type and
multiplicity, and the Port's owner, direction, interface type and
multiplicity, for the unchanged classification and connection admission
rules of [FR-086](FR-086-bind-systems-model-references.md). A consuming unit
selects the compiled model with `model M = "<domain>";` and names its Ports
and Connections as `M::outlet` and `M::C`, under
[FR-103](FR-103-admit-model-operations-and-frames-on-the-spine.md) and
[FR-897](FR-897-carry-a-protocol-channel-over-a-systems-connection.md).
This adds no systems declarations to a consuming unit's grammar and no
specialization or effective-identity rule.

### Refusals

The compiler SHALL check the model unit before it writes a document, and SHALL
refuse at the model unit's span, never at a document pointer:

- a model unit that does not parse: the `invalid_syntax` diagnostic at the
  offending token, as for any FSL source;
- a name that names no declaration of the unit (a supertype, field type,
  relationship target, frame entry, population member, transition state,
  trigger or emitted event, step event, `persists` entry, namespace member,
  part, port or allocation end): `missing_declaration`/`missing-name` at the
  name;
- two declarations, or two members of one declaration, sharing a name:
  `ambiguous_declaration`/`ambiguous-name` at the second;
- a `domain` identity that is reserved under FSpec FR-154 (`filament/native`,
  `filament/unit` or beneath them): `invalid_model_binding`/
  `malformed-declaration` at the string;
- a declaration FSpec FR-154 would refuse for its meaning (for example an
  operation on a `record`, a `supertypes` entry of another meaning, a map
  whose `keys` is not a scalar key type): the code and cause FR-154 gives for
  that node, at the declaration's span.

A document the compiler writes SHALL be admitted by FR-154 with no refusal;
an FR-154 refusal of a compiled document is a compiler defect, not a refusal
the author sees.

### Package input

A package input MAY supply, under a domain package identity, a model unit in
place of a document. The compiler SHALL compile it under this requirement,
and SHALL then admit the compiled document by FR-056 and FSpec FR-154 exactly
as a supplied document, so a model unit whose `domain` string differs from the
selection's identity is refused `invalid_model_binding`/`wrong-model-selection`
as FR-154 refuses a document whose identity differs. The command-line
`compile` and `run` requests and the library API accept the model unit the
same way, and the library API also returns the compiled document bytes so an
author can publish the document itself.

### Decision: the command surface names a model unit as one more model format

Every request that reads a domain model already does so through one member,
`models` (FR-027, FR-100, FR-312, FR-850, FR-1014), whose entries are
`{format, source}` with `format` a closed reader selection, and `fsl check`
already takes `--model <identity>=<file>` (FR-866). A model unit is admitted
through those same two inputs rather than through a new verb or member, so
every command that takes a model (compile, run, analyze, monitor, export and
check) takes a model unit with no change to its other members, and an
example or a newcomer authors the model in FSL source and never writes or
generates the JSON document. Publishing the document itself reuses the
compile request: a compile request whose program is a model unit writes the
compiled document as its artifact, as a native program's compile writes its
checked package (FR-810).

### Library API

- `fsl_model_intake::compile_model_unit(parsed: &fsl_forms::cst::FormsSource,
  limits: fsl_semantics::model::accounting::ModelNormalizationLimits) ->
  Result<fsl_model_intake::CompiledModelUnit, Vec<fsl_foundation::diagnostic::Diagnostic>>`
  SHALL compile one admitted model unit under this requirement.
  `CompiledModelUnit` exposes `identity()`, the `domain` string, and
  `bytes()`, the RFC 8785 document bytes; the refusals are the located
  diagnostics of "Refusals" above, at the model unit's source.
- `package_input` SHALL accept, among its byte inputs, the bytes of a model
  unit, recognized as S1 recognizes one (an FSL header followed by
  `domain`), compile it with the source labels authority `filament` and
  identity its `domain` string, and insert the compiled document under that
  identity, so a model unit and its compiled document collide as two
  documents of one identity do.
- `package_input_from_sources(sources: impl IntoIterator<Item = &Source>)`
  SHALL do the same for sources that carry their own FR-001 labels, which then
  name every `origin` and every diagnostic; the command uses it.

### Request `models` entry

- A `models` entry with `format` `native-model-unit/1` SHALL carry a source
  selection exactly as a program does (`file` and the FR-001 labels), counted
  toward `dependent_bytes` and the selected-file ceiling as a model document
  is. The command SHALL parse it as an FSL source, compile it under this
  requirement and admit the compiled document by FR-056 under its `domain`
  identity, exactly as a `semantic-ir/2.0.0` entry's document is admitted, in
  every request that reads `models`.
- A `native-model-unit/1` entry whose source is not a model unit (no
  `domain` after its header) SHALL refuse `invalid-request`, exit 20, naming
  member `models`, the entry's index and its format, before any compile
  stage. A `semantic-ir/2.0.0` entry whose bytes are a model unit is refused
  as any document that does not parse is (FR-056): the format selects the
  reader and the bytes never override it.
- A model unit's refusal SHALL refuse the request at stage `I1` with the
  diagnostic at the model unit's own span, its source the entry's labels, and
  no artifact; it is never re-located to a document pointer.

### `fsl check` and `check_outcome`

- A `--model <identity>=<file>` operand (FR-866), and a `CheckInputs`
  model selection, whose file is a model unit SHALL be compiled under this
  requirement with the source labels authority `filament` and identity the
  path as given, and admitted under `<identity>` as a document file is, with
  FR-866's refusals unchanged. The file is a model unit when it is FSL source
  whose header is followed by `domain`, and a domain package document
  otherwise.
- `fsl check` over a model unit itself SHALL compile it and admit the
  compiled document by FSpec FR-154, and SHALL return the `check` outcome with
  category success and `last_stage` `I1`, or this requirement's refusals.

### Compile request over a model unit

- A `native-compile/1` request whose `program` source is a model unit SHALL
  compile it and return the compiled document, format `semantic-ir/2.0.0`,
  with no wrapper or extra newline, as the outcome's package bytes;
  `artifacts` stays `[]` (FR-286, FR-810); its
  `output` member and the driver's `--output` write those bytes (FR-810).
- Such a request carrying `models`, `libraries`, `clocks`, `handoff`,
  `refinement_internals` or `integer_division` SHALL refuse
  `invalid-request`, exit 20, naming the member, before any file the member
  selects is read: a model unit names only its own declarations.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-710-AC-1 | The model unit `domain "example/shop"; object Order identity (id) { id: Int[0, 999]; total: Int[0, 100]; operation pay(): Boolean modifies self.total; } population orders: Order;` parses, compiles to a document that FSpec FR-154 admits with no refusal, with one object type `ix://example/shop/Order` (fields `id`, `total` with multiplicity `[1, 1]` and an `origin` each), one operation `pay` with its frame, one closed population `orders` and exactly the `constructs` entries for the `object_type`, `value_type` and `population` kinds. The fields' `typeRef`s name generated integer value-type definitions `ix://example/shop/OrderId` and `ix://example/shop/OrderTotal`, respectively, preserving inclusive domains `[0,999]` and `[0,100]`; those definitions and their bounds retain the model source identity and their respective inline type origins. Their used `value_type` kind has meaning `filament.meaning.model.value-type/v1`; these generated definitions preserve the authored inline types without adding authored declarations. A unit with `model M = "example/shop";` supplied that model unit checks `invariant I using P on M::Order at current { self.total >= 0 }`. Compiling the model unit twice gives equal bytes. | Test (TC-1942) |
| FR-710-AC-2 | A model unit with `object Node { relationship next: Node [0, 1]; }` and `population nodes: Node;` compiles to a document whose `Node` declares the relationship `ix://example/graph/relationship/Node-next-Node` with its ends and multiplicity, FR-154 admits it, and `reaches(a, b, next)` checks and evaluates over a snapshot of `nodes`. | Test (TC-1942) |
| FR-710-AC-3 | One model unit holding one declaration of every form in the grammar (object with relationship, contract clauses and invariant; alias, record, tuple, enum, union, option field and map; event; machine with states and a transition; process with a step; store; namespace; open and closed populations; dimension and unit; interface, part, port, connection and allocation) compiles to a document that FR-154 admits, with one node of each FR-208 meaning in the compilation table. | Test (TC-1942) |
| FR-710-AC-4 | Each refuses with no document, at the model unit's span: `domain` with no string `invalid_syntax`/`unexpected-token` at `;`; `domain` after a `profile` declaration `invalid_syntax`/`unexpected-token` at `domain`; `relationship next: Ghost [0, 1];` `missing_declaration`/`missing-name` at `Ghost`; two objects `Order` `ambiguous_declaration`/`ambiguous-name` at the second; one object whose two operations both declare the precondition `Start` refuses `ambiguous_declaration`/`ambiguous-name` at the second `Start`; `domain "filament/native/x";` `invalid_model_binding`/`malformed-declaration` at the string; an operation on a `record` with FR-154's `unsupported_construct`/`declaration-form` at the operation. | Test (TC-1943) |
| FR-710-AC-5 | A package input that supplies the AC-1 model unit under `example/shop` for `model M = "example/shop";` admits it as FR-154 admits the compiled document, and the checked package equals the one built from the compiled document supplied as bytes; supplied under `example/other` for `model M = "example/other";` it refuses `invalid_model_binding`/`wrong-model-selection`. | Test (TC-1943) |
| FR-710-AC-6 | `compile_model_unit` over the AC-1 model unit returns identity `example/shop` and bytes equal to the document AC-1 compiles; `package_input_from_sources` over that source labelled (`agent-ix`, `test:shop-model`) admits the document under `example/shop` with every `origin` naming that source, and over the model unit beside its own compiled document refuses `invalid_package`/`conflicting-definition` naming `example/shop`. | Test (TC-2998) |
| FR-710-AC-7 | A `native-compile/1` request over a program with `model M = "example/shop";` and `invariant I using P on M::Order at current { self.total >= 0 }` whose `models` holds `{"format": "native-model-unit/1", "source": {"file": "shop.fsl", ...}}` naming the AC-1 model unit compiles with exit 0 to package bytes equal to the same request whose `models` entry is the compiled document in format `semantic-ir/2.0.0`, and a `native-run/1` request over the same members runs equally; the entry naming a model unit whose `relationship next: Ghost [0, 1];` is unresolved refuses at stage `I1` with `missing_declaration`/`missing-name` at `Ghost` in `shop.fsl`, no package bytes; the entry naming the program source itself (no `domain`) refuses `invalid-request` naming `models`, index 0 and `native-model-unit/1`, exit 20; and a `semantic-ir/2.0.0` entry naming `shop.fsl` refuses `invalid_model_binding`/`malformed-declaration`. | Test (TC-2998) |
| FR-710-AC-8 | `check_outcome` over AC-7's program with the model selection `("example/shop", shop.fsl)` returns category success at `last_stage` S4, equal in category, diagnostics and stage to the same check with the compiled document file; with the selection `("example/other", shop.fsl)` over a program selecting `example/other` it refuses `invalid_model_binding`/`wrong-model-selection`; `check_outcome` over `shop.fsl` itself returns category success at `last_stage` `I1`, and over the AC-4 unit with `Ghost` the `missing_declaration`/`missing-name` refusal at `Ghost`. | Test (TC-2998) |
| FR-710-AC-9 | A `native-compile/1` request whose `program` is the AC-1 model unit returns the bytes `compile_model_unit` gives as the outcome's package bytes, `artifacts` staying `[]`, and with `output` `{"package": "shop.semantic-ir.json"}` writes exactly those bytes to that file; the same request carrying `models` `[]`, a `libraries` entry, or `clocks`, each refuses `invalid-request` naming that member, exit 20, with no package bytes and no file written. | Test (TC-2998) |
| FR-710-AC-10 | A model unit uses each contextual word of the Grammar section as an identifier: as a record field, a parameter and an expression operand, and inside model-unit bodies beside the declaration or clause it names (an event field `occurs` next to its `occurs` clause, a machine field `states`, a process field `step` next to a `step` declaration, an `object store`, a `machine process`, ports named `out` and `inout`); it parses admitted and renders back to the same bytes. | Test (TC-1942) |
| FR-710-AC-11 | TC-3013's source model compiles and its selected model records retain Parts `SysPump` and `SysTank`, their owner `Sys`, declared types and multiplicity, Ports `PumpOut` and `TankIn` with their owning Parts, directions, interface `Flow` and multiplicity, and Connection `Pipe` whose ends are those two Port keys, with source-to-target direction and `[1, 1]` unordered unique end multiplicities. Replacing `->` with `<->` and both Port directions with `inout` produces a bidirectional Connection admitted by FR-086. | Test |
| FR-710-AC-12 | In TC-3013's source model, replacing `SysPump.PumpOut` by `Missing.PumpOut` or `SysPump.Missing` refuses `missing_declaration`/`missing-name` at `Missing`; `Sys.PumpOut` refuses `invalid_model_binding`/`wrong-export` at `Sys` requiring Part; `SysPump.Flow` refuses the same at `Flow` requiring Port; and `SysTank.PumpOut` refuses `invalid_model_binding`/`malformed-declaration` at `SysTank`, retaining `PumpOut`, written owner `SysTank` and declared owner `SysPump`. The equivalent mutations of the target end refuse at that end. Each refusal is located in the model source and produces no document. | Test |
| FR-710-AC-13 | A model unit declaring `abstract object Shape { }`, `object Circle extends Shape { }` and `population shapes: Shape;` compiles to a document whose `Shape` type carries `abstract` `true` and whose `Circle` type carries no `abstract` member. A `native-run/1` clause request over a snapshot of `shapes` with an object of type `ix://<domain>/Shape` refuses `invalid_runtime_input`/`abstract-instance` (exit `20`); the same snapshot with an object of type `Circle` admits (exit `0`). | Test |
| FR-710-AC-14 | A `native-run/1` request selecting the AC-1 model unit with file `sub/../shop.fsl`, where `sub` exists and the file resolves inside the request directory, returns the same successful call result as `shop.fsl` and the compiled `semantic-ir/2.0.0` document. Invoking that request from different process working directories gives equal results. Fixed source bytes and labels at the same-file locators `models/shop.fsl` and `sub/../models/shop.fsl` give equal compiled bytes with origin path `models/shop.fsl`, retaining both offered display paths. With those bytes and labels at `other/shop.fsl`, only the origin and source-span path members differ. `models/./shop.fsl` and a backslash spelling normalize to `models/shop.fsl`; `../x.fsl` and an absolute local operand take the filename fallback, preserving root/leading-parent status until that step, and are read exactly as the request layer permits. Every case retains the offered authority, identity, exact source bytes and raw authored display path. | Test |
| FR-710-AC-15 | A model unit declaring `object Order { total: Integer; operation set(n: Int[0,9]) modifies self.total; operation get(): Int[0,9]; } population orders: Order;` compiles to an admitted document whose parameter and result name generated integer definitions `ix://<domain>/OrderSetParameterN` and `ix://<domain>/OrderGetResult`, each retaining inclusive bounds `[0,9]`, the offered source identity and the inline `Int[0,9]` span, including on each constraint. Repeated compilation gives equal bytes. Through `native-run/1`, a unit precondition on `set` with argument `4` succeeds; argument `10` refuses at admission with `invalid_runtime_input`/`invalid-value` under FR-106 check 10. The compiled `semantic-ir/2.0.0` route gives equal results. An authored declaration colliding with either generated identity refuses `ambiguous_declaration`/`ambiguous-name` at the inline type span, with no document. | Test |
| FR-710-AC-16 | A model unit declaring `object Order { total: Integer; invariant Bounded { self.total >= 0 }; } population orders: Order;` is supplied to a unit that declares no state clause `Bounded`. Through `native-run/1`, a named clause selection `Bounded` refuses at `select`, exit `20`, with `missing_declaration`/`missing-name` and a message explaining that only unit state clauses are selected by name and directing callers to put `{"value_invariants":{"snapshot":"current"}}` in `items.selections`. That selection over the same model and snapshot reports `ix://<domain>/Order/Bounded` and the object's runtime path: `success`, exit `0`, for `total` `1`, and `violation`, exit `10`, for `total` `-1`. | Test |
| FR-710-AC-17 | A hierarchical `domain "example/qsl-5114/hanoi";` is accepted and preserves its full identity. `domain "shop";`, `domain "Acme/shop";`, `domain "acme//shop";` and `domain "acme/shop/";` each refuse `invalid_model_binding`/`malformed-declaration` at the string, with no document; `check` over the model unit itself gives the same refusal. | Test (TC-1942) |
| FR-710-AC-18 | A model unit that opens with a line comment or blank lines before `language` is a model unit: supplied as `native-model-unit/1` it compiles, and its document equals that of the unit without the comment up to the source spans. | Test (TC-1942) |
| FR-710-AC-19 | With `enum E { A, B }`, `object O { e: E; operation f() modifies self.e { pre p { self.e = N::E::A }; } }` and `namespace N { members O; }`, the unit is admitted and the clause checks. With `self.e = E::A` in that unit, and in the unit with no `namespace`, the clause refuses `missing_declaration`/`missing-name` at the first segment, and the message gives the spelling `N::E::A`. | Test (TC-1942) |
| FR-710-AC-20 | A model unit declaring a field `role` and operations `release`, `send` and `clock` is admitted, and a consuming unit reads `self.role` and names `M::Order::release` in a state clause. | Test (TC-1942) |
| FR-710-AC-21 | The W01 Ring model field `slots: Sequence<Option<Boolean>>[2,2];` compiles to a document admitted by FSpec FR-154. Its field `typeRef` resolves to the Option type whose `inner` is `ix://filament/native/Boolean`; no Sequence value-type node is emitted. Its multiplicity is `{lower: 2, upper: 2, ordered: true, unique: false}`, with required presence. `unboundedMembers: Bag<Boolean>;` has native Boolean `typeRef`, typed multiplicity `{lower: 0, upper: None, ordered: false, unique: false}` and required presence; its admitted JSON omits `upper`. Field and generated type origins retain source identity and source spans, and repeated compilation gives equal bytes. | Test (TC-1942) |
| FR-710-AC-22 | Each model field `items: Sequence<Boolean>[2,2]? [0,3];` and `items: Sequence<Boolean>? [0,3];` refuses `invalid_model_binding`/`unpreserved-model-meaning` at its separate `[0,3]` field-multiplicity suffix. The first refuses because the explicit collection bound and field multiplicity are independent; the second refuses because the collection's implicit unbounded cardinality and field multiplicity are independent. Each compilation emits no package document. | Test (TC-1942) |
| FR-710-AC-23 | In one admitted model, `members: Set<Boolean>[3,4];`, `entries: Bag<Boolean>[1,5];` and `orderedMembers: OrderedSet<Boolean>[0,6];` resolve to native Boolean `typeRef` and multiplicities `{lower: 3, upper: 4, ordered: false, unique: true}`, `{lower: 1, upper: 5, ordered: false, unique: false}` and `{lower: 0, upper: 6, ordered: true, unique: true}`. `optionalMembers: Set<Boolean>[0,2]?;` has optional presence independently of multiplicity. `singleton: Sequence<Boolean>[1,1];` resolves to native Boolean and retains `{lower: 1, upper: 1, ordered: true, unique: false}`; FSpec FR-322 gives it Boolean member meaning regardless of those flags. No collection constructor becomes a value-type node. | Test (TC-1942) |
| FR-710-AC-24 | In an admitted W01-shaped model, `slots: Sequence<Int[0,9]>[2,2];` has a generated bounded integer element definition with inclusive constraints `[0,9]` and collection multiplicity `{lower: 2, upper: 2, ordered: true, unique: false}`; `operation dequeue(): Option<Boolean>;` has an admitted generated Option result type whose `inner` is native Boolean and whose display name is exactly `Option<Boolean>`, and the admitted `dequeue` operation's `returns.typeRef` names that same Option type. Its identity is `ix://<domain>/operation-option-result-4-Ring-7-dequeue`; the operation-result identity mapping is injective over owner/operation pairs and disjoint from authored FSL type identifiers and field-option aliases. A record and interface collection field lower through the shared element-type and multiplicity contract. Interface collection fields retain constructor flags: Set is unordered/unique and OrderedSet is ordered/unique, while a non-collection interface field retains `unique=false`. Collection separate-suffix refusals apply to object, event, machine and process, whose grammar permits an independent suffix; event and process fixtures with a collection field followed by optional marker and independent `[0,3]` suffix refuse `invalid_model_binding`/`unpreserved-model-meaning` at the second suffix and emit no document. | Test (TC-1942) |
| FR-710-AC-25 | `domain "example/qsl-5114/hanoi";` compiles deterministically to a package document whose package identity is exactly `example/qsl-5114/hanoi`, whose construct kind modules retain that complete identity, and whose type and population identities retain the same full prefix. It does not truncate, reassign or rewrite the identity's segments. | Test (TC-1942) |

## Dependencies

- [FR-056](FR-056-admit-domain-package-model-declarations.md): model
  intake of the compiled document.
- [FR-569](FR-569-declare-object-types-populations-and-operations-in-fsl-source.md):
  the `object` notation a model unit shares with a unit's source objects.
- [FR-104](FR-104-check-state-clauses.md): how clause bodies read `self`,
  parameters and `result`.
- FSpec FR-154, FR-208 and FR-152: the domain package document, its meanings
  and the systems constructs.
