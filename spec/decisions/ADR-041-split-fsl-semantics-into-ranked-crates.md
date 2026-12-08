---
id: ADR-041
title: "Split fsl-semantics into value, model, library and check crates behind one facade"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-039
    type: depends_on
---
# ADR-041: Split fsl-semantics into value, model, library and check crates behind one facade

## Status

Proposed, 2026-12-08. Turns the module order of ADR-011 section 6.1 layer 3
(`semantic_value < model < library < check core < family checker modules`)
into crate boundaries. Uses the method of ADR-039: ranks, crossing counts, a
ratchet and one facade. Changes no verdict, code, cause, canonical byte or
work accounting.

## Context

`fsl-semantics` is one crate. ADR-011 orders its modules, but only a module
lint could hold that order, and none does, so `model` and `check` now call
each other.

Measured on `main` at `b60f2eba5c`. Lines are file lines of shipped files
(test files inside `src/` excluded; inline `#[cfg(test)]` modules and
comments included). References are text matches of `crate::<module>` in
shipped code with comments and trailing test modules removed; re-exports,
`super::` paths and grouped `use` lists are not resolved, so each count is a
lower bound of item uses and an upper bound of distinct paths.

| Module | Lines |
| --- | --- |
| `check` | 199,583 (`lowering` 30,212; `timed_model` 15,792; `check` 14,663; `assemble` 12,618; `refinement` 9,843; `probabilistic` 8,814; `retaining` 7,519) |
| `model` | 67,551 (`observation` 18,855; `intake` 13,907; `normalize` 5,627) |
| `value` | 3,788 |
| `library` | 2,776 |
| `family` | 1,886 |
| `source.rs`, `fault.rs`, `lib.rs` | 238, 117, 200 |

| From -> to | References | Files |
| --- | --- | --- |
| check -> model | 259 | 44 |
| check -> value | 97 | 32 |
| check -> family | 75 | 25 |
| check -> library | 6 | 5 |
| model -> check | 62 | 8 |
| model -> `source` (re-exports of `check`) | 17 | 9 |
| model -> `fault` (which names `check`) | 4 | 4 |
| value -> check | 3 | 3 |
| value -> model | 3 | 1 |
| family -> check | 5 | 2 |
| `source.rs` -> check | 29 | 1 |

`check -> model`, `check -> value`, `check -> library` and the `family`
edges follow ADR-011's order. The edges into `check` from `model` and
`value`, and `value -> model`, are the cycle. Including inline test modules,
`model -> check` is 74 references in 10 files.

Outside the crate, 1,480 shipped and test files across the workspace name
`fsl_semantics` paths (`check` 3,811 times, `model` 3,795, `source` 473,
`library` 326, `CheckedGraph` 215, `value` 156, `family` 130), and so do
`filament-driver` (55) and `filament-contract-codegen` (37).

`check` and `filament-checked` define the same type names (162 by a text
match of `pub struct|enum|type|trait` names; QSL-4412 counts 158). QSL-4412
removes the checker copies, makes the checker build `filament-checked`
terms, collapses `check/evaluator.rs` (738 lines) and repoints
`fsl_semantics::source`. This record is designed to run after it.

## Decision

### Crates and ranks

A crate may refer only to crates of a lower rank.

| Rank | Crate | Holds | Lines today |
| --- | --- | --- | --- |
| 0 | `fsl-semantics-value` | `value` without `model_query`; the node identity vocabulary from `check` (`node_path.rs`, and from `node_key/mod.rs` `NodeTag`, `NodeRef`, `PlaceholderId`, `SourceOwner`, `InvalidSourceOwner`, `Owner`, `ModelOwner`, `ModelRootOwner`); the unlimited scalar-limit constant; the primitive fault constructor | about 4,500 |
| 1 | `fsl-semantics-model` | `model`, `value::model_query`, and the items moved down by cuts C-1 to C-5 | about 68,500 |
| 2 | `fsl-semantics-library` | `library` | 2,776 |
| 3 | `fsl-semantics-check` | `check`, `family`, `source.rs`, the check-side fault builders, and the items moved up by cuts C-6 and C-7 | about 201,000 before QSL-4412 |
| top | `fsl-semantics` | The facade: re-exports only | under 200 |

`family` is the check core's family contract (ADR-011 layer 3, ADR-012). It
stays with `check`: `check` names it 75 times and it names `check` 5 times,
and every outside consumer reaches it through the facade.

Dependency direction, top to bottom:

```
fsl-eval, fsl-package, fsl-analyze, fsl-replay, driver, codegen
  -> fsl-semantics (facade)
       -> fsl-semantics-check (check, family, source)
            -> fsl-semantics-library
                 -> fsl-semantics-model
                      -> fsl-semantics-value
                           -> fsl-forms, fsl-foundation, filament-* leaves
```

Each lower crate keeps the external dependencies it uses today and no more.
`filament-checked` with `construct` stays on the check crate only (FB-14).

### Cuts: every production reference from model or value into check

Every reference below is cut before any crate is created. "Move down" moves
the item to the lower crate and `check` imports it from there. "Move up"
moves the calling code into the check crate. No alias or second definition
is left behind.

| Cut | Items (defined in) | Refs, used in | Decision |
| --- | --- | --- | --- |
| C-1 | `FootprintBudget` trait (`check/footprint.rs`) | 17 via `crate::source::footprint`, in `model/{clock_reference, clock_reference/membership, observation, observation/initial, observation/initial/origins, observation/initial/provision, observation/relationships, object_environment/overlay, state}` | Move down: the trait only (its supertrait and arguments are `filament-exact` types). The footprint derivation, which reads `StateModel` and the checked graph, stays in `check` |
| C-2 | `record_node_key`, `model_declaration_key`, `record_form` (`check/lowering/model.rs`); `node_path::source_object_node_key` (`check/node_path.rs`); `clock_reference_target`, `clock_reference_type` (`check/mod.rs`) | 7 + 1 + 3, in `model/{state, observation/encode, observation/document, key, clock_reference, intake}` | Move down. `node_path` goes to the value crate with the identity vocabulary; the record key functions go to `model::key`. They read only `DomainPackageRecord` and `filament-exact` |
| C-3 | `PlaceStep`, `CollectionShape`, `PlaceRow` (`check/lowering/model.rs`); `ClockField` (`check/timed_model.rs`) | 8, in `model/clock_reference/{path, normalization}` | Move down to `model::clock_reference`. Their fields are strings, integers, `EffectiveId`, `DeclarationKey` and each other |
| C-4 | `SourceOwner`, `Owner` (`check/node_key/mod.rs`) | 3, in `model/clock_reference/normalization` | Move down with the identity vocabulary (rank 0). `NodeRef` and `node_path` are what `value` names (3 refs), so the same move removes `value -> check` |
| C-5 | `variant_type_declarations`, `VariantTypeFault` (`check/assemble.rs`); `VariantTypeDeclaration`, `VariantCaseDeclaration` (`check/check.rs`); `UNBOUNDED_SCALAR_LIMITS` (`check/family.rs` `SCALAR_LIMITS_UNLIMITED`) | 4 + 3, in `model/observation/{encode, document}` | Move down. The function reads one `EffectiveView` and C-2's key function; the constant is a `ScalarLimits` literal and goes to rank 0 |
| C-6 | The S3 assembly methods of `StateModel` (`model/state.rs`): `read_dense_data_types`, `read_state_object_types`, `require_object_attributes`, `direct_dense_model`, `direct_dense_model_context`, `operation_table`, `covering_population`, `population_domain_key`, `overlapping_populations`, and `StateObjectTypesFailure` | 30, naming `AssemblyRefusal`, `AssemblyError`, `AssemblyCause`, `ModelTimeSource`, `lowering::AdmittedModel`, `dense_model_data_environment`, `state_object_environment`, `model_operation_table`, `PopulationDomain`, `state_clause::{population_of, populations_overlapping}`, `TimedModel::direct_dense` | Move up: one extension trait in the check crate, implemented for `StateModel`, holding these methods unchanged (about 335 lines). The model crate gives it one read accessor over the admitted views. Callers keep method syntax and add one import: `fsl-eval` 10, `fsl-analyze` 14, `fsl-package` 8 call sites (text search) |
| C-7 | `SourceDeclarations::from_graph`, `from_graph_with_composites` (`model/clock_reference/normalization.rs`), which read `CheckedGraph` | 1 type, about 75 lines | Move up into the check crate as two functions that return `SourceDeclarations` through its existing `from_facts` and `with_model_declarations`. Callers: `fsl-package` 3 |
| C-8 | `TimedModel` in `DeclaredClockPlaces::new` and `with_declaration_table` (`model/clock_reference.rs`) and in `ModelSelections::with_clock_places` and its `clock_models` field (`model/observation.rs`) | 4 | Delete. Both `DeclaredClockPlaces` functions ignore the slice (`_models`), so the field and `with_clock_places` carry nothing. Callers drop the call: `fsl-eval` 2, `fsl-replay` 1, `fsl-package` 1, `fsl-semantics` 6 (text search) |
| C-9 | `fault::observation_admission`, `clock_path`, `clock_declaration` (`fault.rs`) | 4, in `model/{observation, state, clock_reference/path, clock_reference/normalization}` | Split `fault.rs` by owner: the primitive constructor to rank 0, the model builders to the model crate, the rest to the check crate. Done with the fault-module ticket (QSL-4377), not twice |
| C-10 | `value::model_query`, which names `model::key`, `model::normalize` and `model::population` | 3 | Move up into the model crate; ADR-011 already lists it as section 6.2 `model` |

After C-1 to C-10 the production counts `model -> check`, `model -> source`,
`model -> fault -> check`, `value -> check`, `value -> model` and
`library -> check` are zero. The inline tests of `model` that build checked
graphs or type environments (12 references in 3 files:
`model/state.rs`, `model/clock_reference/normalization.rs`,
`model/observation/document.rs`) move to the check crate's tests or the
facade's integration tests, because a unit test in a lower crate cannot
name the crate above it.

C-6 is a move up, not an inversion: the methods decide nothing about the
model, they call S3 assembly over its views. An inverted port (a trait the
model crate defines and `check` implements, passed into each call) would
change every call signature to keep the methods on the lower type.

### Visibility

`check` names 13 `pub(crate)` items of `model` (text search:
`AliasNode`, `AliasTree`, `TypeView`, `unit_spelling_by`,
`effective_equal_with_work`, `text_equal_with_work`,
`source_object_node_key`, `member_identity_name`, `ModelView`,
`normalize_on`, `SelectedModelsParts`, `tuple_data_projection`,
`unaliased`) and reads `pub(crate)` fields such as the admitted view of a
`ModelView`. These become `pub` in the model crate. The facade does not
re-export them, so the surface consumers see through `fsl_semantics` does
not grow. The census tool lists the full set before the first cut.

### Facade

`fsl-semantics` stays the crate that other crates and repositories name,
permanently, as `fsl-replay` does under ADR-039. Its `lib.rs` holds only
`pub use` lines: the modules `check`, `model`, `value`, `library`,
`family` and `source`, the root items that QSL-4412 leaves, and
`CATALOG_PAIRS`. Module paths such as `fsl_semantics::model::state::StateModel`
keep working. Workspace crates may later depend on a member crate directly
when that narrows their build; no crate is required to. No member crate
depends on the facade. Features (`test-support`, `test-heavy`,
`allocation-counter-tests`) are forwarded to the member crates that use
them.

### Order of pull requests

1. QSL-4412 merges first. It rewrites `check/ir.rs`, `check/mod.rs`,
   `check/evaluator.rs` and `source.rs`, which C-2 and C-6 also touch.
2. Guard and cuts, one PR: the plan file and census (see Guards) with the
   ratchet at today's counts, then C-1 to C-10 inside `fsl-semantics` with
   the caller edits in `fsl-eval`, `fsl-analyze`, `fsl-package` and
   `fsl-replay`. The ratchet ends at zero.
3. Extraction, one PR: create the four member crates bottom-up, `git mv`
   the files, make `fsl-semantics` the facade, add the `layering.toml` rows
   and the trusted-base class rows (FR-1051), move the crossing inline tests
   and split the test-support helpers in `lib.rs` (`test_package_input`,
   `stack_peak`, `small_stack`, `test_native_clock`) into each crate that
   uses them. Path edits only.
4. A census of `check`'s own modules, after QSL-4412, to decide whether the
   check crate splits further (see Not decided here).

### Guards

| Boundary | Guard | Lands |
| --- | --- | --- |
| Ranks, before extraction | `arch-lint crate-split` over `spec/architecture/semantics-split.toml`: the ADR-039 `replay-split` tool, generalised to read the source root, the rank map, the item classes and the surface files from a plan file (one tool for ADR-039, ADR-040 and this record). It counts upward and sideways references across planned crates; `[ratchet]` may only fall | PR 2, with the cuts |
| Facade surface | `spec/architecture/semantics-root-surface.txt`: the public paths of `fsl_semantics` before the split. The census fails when the facade differs | PR 2 |
| Ranks, after extraction | Cargo refuses a cycle between crates. One `layering.toml` row per member crate with an exact normal list: value names no other member; model names value; library names model and value; check names library, model and value; the facade names the four members and nothing else | PR 3 |
| Producer and checker | `arch-lint trusted-base` (FR-1051) fails on a workspace crate in no class; the four member crates join the trusted-base row that names `fsl-semantics` today | PR 3 |
| Evaluator reaches no checker internals | FB-14 / T12-H, which QSL-4412 extends to follow re-exports; it names the check crate's paths after PR 3 | QSL-4412, then PR 3 |

The known limits of the ADR-039 tool apply: function bodies, macro bodies
and glob re-exports are not followed, so each cut reads the body it moves.

### Not decided here

- A further split of the check crate. It stays at about 200,000 lines before
  QSL-4412 removes its duplicated types; ADR-039's 100,000-line target is
  not applied to it. Its modules form one dense cycle (text estimate:
  `lowering` refers to 32 sibling modules and 28 refer to it; 39 refer to
  `refusal`), so any further split needs its own census and must follow
  owners (for example family checkers above the check core), not size.
- The 13 `pub(crate)` model items and the fields `check` reads may later
  move into `check` if `check` is their only user. The census lists them;
  this record only widens them to `pub` in the model crate.

## Consequences

- `model` and `value` build and test without the 200,000-line checker; a
  change in `check` no longer rebuilds them.
- The layering check sees the order ADR-011 states, because each rank is a
  crate.
- Consumers see no path change. The callers of the C-6 methods add one
  import; the callers of `with_clock_places` drop one call.
- Each new crate gets a `layering.toml` row and a trusted-base row in the
  PR that creates it.

## Alternatives Considered

- Keep one crate and guard the module order with a lint. Rejected: the cycle
  exists today under the ADR-011 text, and build and review cost stay
  with one 275,000-line crate.
- Invert C-6 through a port (`StateAssembly` trait defined in `model`,
  implemented in `check`, passed to each call). Rejected: every call site
  changes signature to keep S3 code on a model type, and the port would
  have exactly one implementation.
- A separate `family` crate. Rejected: it is the check core's own contract
  (75 references in, 5 out), it would need five cuts for no consumer, and
  every consumer reaches it through the facade.
- Merge `library` into the model crate. Rejected: ADR-011 gives it its own
  rank above `model`, it needs no cut, and import resolution is a different
  owner from model normalization.
- Move `node_key` whole to the value crate. Rejected for now: it names
  `TemporalProfile`, which QSL-4412 moves to `filament-checked`; only the
  identity items `value` and `model` need move down.
- Split before QSL-4412. Rejected: it would move the 158 duplicated types
  into a new crate only to delete them, and both changes touch
  `check/mod.rs` and `source.rs`.
