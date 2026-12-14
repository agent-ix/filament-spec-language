---
id: ADR-041
title: "Split fsl-semantics into value, model, library and check crates behind one facade"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-039
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-400
    type: depends_on
---
# ADR-041: Split fsl-semantics into value, model, library and check crates behind one facade

## Status

Accepted; the split is carried out. The current crate map is the README `## Crates` section; the open gaps are listed under "Implementation status" below.

Accepted, 2026-12-08. Turns the module order of ADR-011 section 6.1 layer 3
(`semantic_value < model < library < check core < family checker modules`)
into crate boundaries. Uses the method of ADR-039: ranks, crossing counts, a
ratchet and one facade. Changes no verdict, code, cause, canonical byte or
work accounting.

## Implementation status at audit head eefc19b6

Two details remain gaps against the accepted design. `fsl-eval-kernel`
enables `filament-checked/construct` in dev-dependencies and through its
`test-support` feature, although the decision keeps `construct` on the check
crate only. This is an unmet implementation constraint, not an accepted dev
exception. The diagram's `fsl-semantics-value` to `fsl-forms` arrow is not a
manifest dependency; the diagram is stale on that edge. No new edge is
intended.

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
| 1 | `fsl-semantics-model` | `model`, `value::model_query`, and the items moved down by cuts C-1 to C-5 and C-6a | about 68,500 |
| 2 | `fsl-semantics-library` | `library` | 2,776 |
| 3 | `fsl-semantics-check` | `check`, `family`, `source.rs`, the check-side fault builders, the checked integer-division admission functions (`admit_integer_division`, `admit_integer_division_with`, FR-226-AC-13), and the items moved up by cuts C-6b and C-7 | about 201,000 before QSL-4412 |
| top | `fsl-semantics` | The facade: explicit `pub use` lists of named items only | no code of its own |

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
`filament-checked` with `construct` stays on the check crate only (FB-14);
the value crate reads the admitted division term used by `divide` without
enabling construction. `observations_of` and its check-only callers, plus the
checked `PopulationDomain` constructors and the two check-side population
queries, stay in the existing `fsl-semantics` check module until the rank-3
check crate is extracted. The population queries temporarily take a model and
an `EffectiveId`, because the selected domain depends on that evaluation-time
argument; follow-up work adds a read-side API in `filament-checked` and removes
the two check queries. The model crate likewise depends on
`filament-checked` without `construct`, as FR-400 allows for layer-3 `model`.
This record names no temporal-logic owner: none of the four member crates
takes `tl-syntax`, `tl-mltl` or `filament-mltl`, so TL lowering does not
move into them.

### Cuts: every production reference from model or value into check

Every reference below is cut before any crate is created. "Move down" moves
the item to the lower crate and `check` imports it from there. "Move up"
moves the calling code into the check crate. No alias or second definition
is left behind.

| Cut | Items (defined in) | Refs, used in | Decision |
| --- | --- | --- | --- |
| C-1 | `FootprintBudget` trait (`check/footprint.rs`) | 17 via `crate::source::footprint`, in `model/{clock_reference, clock_reference/membership, observation, observation/initial, observation/initial/origins, observation/initial/provision, observation/relationships, object_environment/overlay, state}` | Move down, trait and derivation. FR-400 ("Two `check` modules are runtime analyses") requires the footprint derivation (`check/footprint.rs` and `footprint/read_node.rs`, 4,528 lines) in `model`, reading checked terms from `filament-checked`. After QSL-4412 moves `check::ir` there, its other `check` reference is `observation::location_equal_with_work` (4 refs), a work-charged equality over the SV `Location`, which moves down with it. `fsl-eval` reaches the derivation through the model crate, not through `check` |
| C-2 | `record_node_key`, `model_declaration_key`, `record_form` (`check/lowering/model.rs`); `node_path::source_object_node_key` (`check/node_path.rs`); `clock_reference_target`, `clock_reference_type` (`check/mod.rs`) | 7 + 1 + 3, in `model/{state, observation/encode, observation/document, key, clock_reference, intake}` | Move down. `node_path` goes to the value crate with the identity vocabulary; the record key functions go to `model::key`. They read only `DomainPackageRecord` and `filament-exact` |
| C-3 | `PlaceStep`, `CollectionShape`, `PlaceRow` (`check/lowering/model.rs`); `ClockField` (`check/timed_model.rs`) | 8, in `model/clock_reference/{path, normalization}` | Use the `filament-checked` types; define none in FSL. `filament_checked::model::timed::ClockPlaceStep` and `ClockCollectionShape` have the same variants and fields as `PlaceStep` and `CollectionShape`, and `CheckedClockField` holds `ClockField`'s owner, field, path, name and presence bit. `model` only reads these (matches and field reads, `model/clock_reference/path.rs`), so it uses their accessors without `construct`. The check-side copies are replaced in QSL-4412 or in this cut; `ClockField`'s `aliases` stay a check-side read. `PlaceRow`, which `filament-checked` does not hold (strings and keys only), moves down to `model::clock_reference` |
| C-4 | `SourceOwner`, `Owner` (`check/node_key/mod.rs`) | 3, in `model/clock_reference/normalization` | Move down with the identity vocabulary (rank 0). `node_path` and `NodeRef` are what `value` names (3 refs). `NodeTag`, `NodeRef` and the owner types go to rank 0, keep no `check` reference and stay there: FR-400's graph step does not move them to `filament-checked`, whose semantic-graph projection carries none of them |
| C-5 | `variant_type_declarations`, `VariantTypeFault` (`check/assemble.rs`); `VariantTypeDeclaration`, `VariantCaseDeclaration` (`check/check.rs`); `UNBOUNDED_SCALAR_LIMITS` (`check/family.rs` `SCALAR_LIMITS_UNLIMITED`) | 4 + 3, in `model/observation/{encode, document}` | Move down. The function reads one `EffectiveView` and C-2's key function; the constant is a `ScalarLimits` literal and goes to rank 0 |
| C-6a | The population and model-identity reads of `StateModel` (`model/state.rs`): `covering_population`, `population_domain_key`, `overlapping_populations`, `direct_dense_model_context` | 11, naming `lowering::AdmittedModel::from_view` and its accessors `object_types`, `object_type_model_node_keys`, `model_node_key`, `population_domains`, `populations_of`, `populations_overlapping` (`check/lowering/model.rs`); `PopulationDomain`, `state_clause::{population_of, populations_overlapping}` (`check/state_clause.rs`) | Move down; the methods stay on `StateModel`. These are data reads, see "C-6 in detail" |
| C-6b | The S3 assembly methods of `StateModel`: `read_dense_data_types`, `read_state_object_types`, `require_object_attributes`, `direct_dense_model`, `operation_table`, and `StateObjectTypesFailure` | 19, naming `AssemblyRefusal`, `AssemblyError`, `AssemblyCause`, `ModelTimeSource`, `AdmittedModel`, `dense_model_data_environment`, `state_object_environment`, `model_operation_table`, `TimedModel::direct_dense` | The caller runs the assembly: the methods move up into the check crate, and `fsl-package`, which already calls the checker, runs them and hands `fsl-eval` the results. See "C-6 in detail" |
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

### C-6 in detail

ADR-011 FB-14 forbids a shipped `fsl-eval` module to name a
`fsl_semantics::check` item other than the two family markers, and no
exception row is added for this split. `fsl-eval` calls these `StateModel`
methods in shipped code today: `simulation/model/input.rs:751` (through
`fsl_package::BareWorld::read_state_object_types`), `:764`
(`operation_table`), `:1040` and `:1096` (`require_object_attributes`),
`:1478` and `:1558` (`overlapping_populations`), `:1484`
(`direct_dense_model_context`), `:1717` (`covering_population`) and
`simulation/model.rs:6503` (`overlapping_populations`,
`population_domain_key`). It also names `fsl_semantics::source::AssemblyRefusal`
in `PendingPackageForm::Operations` (`input.rs:606`) and matches
`StateObjectTypesFailure` (`:755-761`, `:1040-1046`, `:1096-1102`). The
methods split by what their `check` references are.

**C-6a: data reads move down.** `covering_population`,
`population_domain_key`, `overlapping_populations` and
`direct_dense_model_context` read the selected records and type identities
of each admitted view and nothing else. On this path `AdmittedModel` is
built by `from_view`, so its `alias` and `source_package` are `None` and its
`population_bounds` are empty. The check references are data only:

- `AdmittedModel`'s record and type tables (`selection`, `records`,
  `types`) and the six accessors above (about 100 lines);
- `PopulationDomain`, a struct of `EffectiveId`, `usize` and
  `Option<u64>`;
- `state_clause::population_of` and `populations_overlapping` (about 60
  lines), which read those tables and a `TypeEnvironment`;
- `record_node_key` and `model_declaration_key`, already moved by C-2.

They move down to the model crate as one declaration table (selection,
records by key, types by identity) with these accessors, plus
`PopulationDomain` and the two functions. The check-only inputs are passed
in: `model_node_key` takes the source alias and source package, and
`populations_of` and `populations_overlapping` take the authored
population bounds. `StateModel` passes `None`, `None` and no bounds,
which are today's values on this path. `AdmittedModel` in `check` holds the
table and calls these accessors, so there is one implementation.
`AdmittedModel::from_view` takes no caller budget, so not running its
lowering scans (`find_places`, `find_references`,
`find_field_positions`) on these paths changes no work accounting. The four
methods stay inherent on `StateModel`: the fsl-eval calls at `input.rs:1478,
1484, 1558, 1717` and `model.rs:6503`, and the fsl-analyze calls at
`analyze/document/package_run/operation_contract/simulation.rs:284, 293`,
do not change.

**C-6b: the caller runs the assembly.** `read_dense_data_types`,
`read_state_object_types`, `require_object_attributes`, `direct_dense_model`
and `operation_table` run the S3 model-type assembler
(`model_object_types` and `admit_types` in `check/assemble.rs`, about 1,700
code lines) or `TimedModel::direct_dense`, and report `AssemblyCause`, a
50-variant enum whose payloads include `TypeFormFault`, `NominalRefusal`,
`ModelGateRefusal`, `ProfileRefusal` and `SourceObjectFault`. That is not
data that can move down (ADR-039 criterion 2). They move up into the check
crate as one extension trait implemented for `StateModel`, with
`StateObjectTypesFailure`. Only crates allowed to call the checker call
it:

- `fsl-package`: `bare_world.rs:97, 137`, `bare_timed.rs:202, 228` add
  one import;
- `fsl-eval` stops calling them. `BareWorld::read_state_object_types`,
  which `input.rs:751` already calls, also returns the model's operation
  table, and a `fsl-package` function runs `require_object_attributes` for
  `input.rs:1040` and `:1096`. `PendingPackageForm::Operations` carries
  the `fsl-package` failure that holds the unchanged `AssemblyRefusal`,
  so `fsl-eval` names no `check` item. The refusal value, its code and its
  cause are unchanged. The consumers that open it
  (`fsl-command/src/command/analyze.rs:739, 883`,
  `fsl-analyze/src/analyze/items.rs:2344`) reach it through the
  `fsl-package` variant.

After C-6, `fsl-eval` names neither `AssemblyRefusal` nor
`StateObjectTypesFailure`. Its other `fsl_semantics::source` refusal types
(`PackageClauseRefusal`, `PackageProbabilisticRefusal`) are on the FR-060
T12-H package-admission allowlist, which QSL-4417 owns. This record adds
none.

### Visibility

`check` names 13 `pub(crate)` items of `model` (text search:
`AliasNode`, `AliasTree`, `TypeView`, `unit_spelling_by`,
`effective_equal_with_work`, `text_equal_with_work`,
`source_object_node_key`, `member_identity_name`, `ModelView`,
`normalize_on`, `SelectedModelsParts`, `tuple_data_projection`,
`unaliased`) and reads `pub(crate)` fields such as the admitted view of a
`ModelView`. These become `pub` in the model crate. The census lists the
full set before the first cut. The C-6a table and its accessors are also
`pub` in the model crate.

ADR-039 criterion 3 ("no visibility widens") is amended for this split:
items that cross a new crate boundary widen from `pub(crate)` to `pub`
inside the member crates, and the facade surface does not widen.
FR-400's graph step (QSL-4446) is not a PR of this record: it removes the
facade's `CheckedGraph` and `ExpressionRecord` paths and moves
`RewardEvaluator` and `RewardEvaluationFailure` to `model::reward`.

### Facade

`fsl-semantics` stays the crate that other crates and repositories name,
permanently, as `fsl-replay` does under ADR-039. Its `lib.rs` holds only
`pub use` lines. It re-exports named items, never a whole member module.
Each public module path of today (`fsl_semantics::model::state`,
`fsl_semantics::check`, ...) is a facade module that lists its items
explicitly.
The unchanged-facade clause covers these crate-root facade names; nested
module paths may change when a cut moves an item to its owning module.
`pub use fsl_semantics_model as model` and `pub use
fsl_semantics_model::state::*` are not allowed, so the items widened for the
split do not become `fsl_semantics::model::...` paths. It re-exports no item
that QSL-4412 moves to `filament-checked` (FR-400-AC-5). Module paths such as
`fsl_semantics::model::state::StateModel` keep working. Workspace crates may
later depend on a member crate directly when that narrows their build; no
crate is required to. No member crate depends on the facade. Features
(`test-support`, `test-heavy`, `allocation-counter-tests`) are forwarded to
the member crates that use them.

### Order of pull requests

Order across the split records (the same text is in ADR-042):
QSL-4377, then QSL-4412, then the fsl-semantics cuts (QSL-4438), then the
fsl-eval kernel cuts (QSL-4439), because both edit
`fsl-eval/src/simulation/model*`. The population typed-identifier PR
(ADR-045) lands after QSL-4438. The fsl-package inversions (QSL-4441,
ADR-043) are independent but follow the ADR-039 stop rule: a cut that
needs a file another open PR changes waits.

Within this record:

1. QSL-4377 merges first: C-9 splits `fault.rs` in its fault-module
   design, and the ratchet cannot reach zero without C-9.
2. QSL-4412 merges next. It rewrites `check/ir.rs`, `check/mod.rs`,
   `check/evaluator.rs` and `source.rs`, which C-2 and C-6 also touch.
3. Guard and cuts, one PR (QSL-4438): the plan file with the ratchet at
   today's counts, then C-1 to C-10 inside
   `fsl-semantics` with the caller edits in `fsl-eval`, `fsl-analyze`,
   `fsl-package`, `fsl-command` and `fsl-replay`. The ratchet ends at zero.
4. Extraction, one PR (QSL-4417): create the four member crates bottom-up, `git mv`
   the files, make `fsl-semantics` the facade, add the `layering.toml` rows
   and the trusted-base class rows (FR-1051), move the crossing inline tests
   and split the test-support helpers in `lib.rs` (`test_package_input`,
   `stack_peak`, `small_stack`, `test_native_clock`) into each crate that
   uses them. Path edits only.
5. A census of `check`'s own modules, after QSL-4412, to decide whether the
   check crate splits further (see Not decided here).

### Guards

| Boundary | Guard | Lands |
| --- | --- | --- |
| Ranks, before extraction | `arch-lint crate-split spec/architecture/semantics-split.toml` (the tool is owned by QSL-4435). It counts upward and sideways references across planned crates; `[ratchet]` may only fall | QSL-4438, with the cuts |
| Ranks, after extraction | Cargo refuses a cycle between crates. One `layering.toml` row per member crate with an exact normal list: value names no other member; model names value; library names model and value; check names library, model and value; the facade names the four members and nothing else | QSL-4417 |
| Producer and checker | `arch-lint trusted-base` (FR-1051) fails on a workspace crate in no class; the four member crates join the trusted-base row that names `fsl-semantics` today | QSL-4417 |
| Evaluator reaches no checker internals | FB-14 / T12-H. QSL-4412 adds the `one_checked_type` guard (no second checked type, no partial re-export, expiring allowlist); QSL-4446 extends T12-H to follow re-exports (FR-060). After C-6 `fsl-eval` names no `check` item through this split; after QSL-4417 the guard names the check crate's paths | QSL-4412 (guard), QSL-4446 (T12-H), then QSL-4417 |

The tool's known limits, as ADR-039 records them, apply: function bodies,
macro bodies and glob re-exports are not followed, so each cut reads the
body it moves.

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
- Consumers see no path change. `fsl-package` adds one import for the
  C-6b methods; `fsl-eval` reads the operation table and the attribute
  check through `fsl-package`; `PendingPackageForm::Operations` carries the
  `fsl-package` failure; the callers of `with_clock_places` drop one call.
- Each new crate gets a `layering.toml` row and a trusted-base row in the
  PR that creates it.

## Alternatives Considered

- Keep one crate and guard the module order with a lint. Rejected: the cycle
  exists today under the ADR-011 text, and build and review cost stay
  with one 275,000-line crate.
- Move all of C-6 up into a check-crate extension trait that `fsl-eval`
  imports. Rejected: `fsl-eval` would name a `check` item, which FB-14
  forbids, and no exception row is added.
- Move the C-6b assembly down into the model crate. Rejected: it runs the
  S3 model-type assembler (about 1,700 code lines) and reports the
  50-variant `AssemblyCause`, whose payloads are `check` types; moving it
  would carry most of `check/assemble.rs` and its refusal types down
  (ADR-039 criterion 2).
- Invert C-6b through a port (`StateAssembly` trait defined in `model`,
  implemented in `check`, passed to each call). Rejected: every call site
  changes signature to keep S3 code on a model type, the port has one
  implementation, and `fsl-eval` would still receive an `AssemblyRefusal`.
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
