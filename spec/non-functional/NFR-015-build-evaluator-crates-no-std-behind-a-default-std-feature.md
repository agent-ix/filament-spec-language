---
id: NFR-015
org: agent-ix
title: "Build evaluator-path crates no_std + alloc behind a default-on std feature"
type: NFR
quality_attribute: portability
relationships:
  - target: ix://agent-ix/filament-spec-language/AD-001
    type: references
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: references
  - target: ix://agent-ix/filament-spec-language/ADR-030
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-262
    type: references
  - target: ix://agent-ix/filament-spec-language/NFR-013
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-403
    type: references
---
# NFR-015: Build evaluator-path crates no_std + alloc behind a default-on std feature

## Statement

While its `std` feature is disabled, each FSL crate in the per-crate table
below shall build with `core` and `alloc` only, to the tier its row names.

## Scope

This is the build contract for the FSL crates that the AD-001 slices make
`no_std`-capable. It covers the feature, the target, the toolchain, what each
crate may depend on with `std` disabled, the surface each crate keeps with
`std` disabled, and the `make` gate that checks it. With `std` enabled (the
default) each crate builds and behaves as it does with no `std` feature
declared; AC-3 and AC-6 verify that.

The shared evaluation-core leaf of FR-262 lives in its own repository and
never depends on an FSL crate (ADR-011 FB-05). Its own `no_std` gate belongs
to that repository and to RT's consumer acceptance, not to this requirement.
The leaf therefore never reaches `fsl-foundation` through this contract. The
foundation items the leaf names, the catalog vocabulary `Category`,
`CatalogCode`, `CatalogCoded`, `UndefinedCoded`, `UndefinedRecord`,
`UndefinedReason` and `InternalFault`, move to SV's `catalog` module in
slice S0 (IR-583, ADR-011 X-14,
[FR-401](../functional/FR-401-host-the-evaluation-interface-in-the-filament-eval-leaf.md)).
`Code`, `RefusalRecord`, `Locus` and the setting limits
stay in `fsl-foundation`. Callers name each moved item at its new path;
`fsl-foundation` re-exports none of them (ADR-011 §7.2, as X-11 applies
it). Because `fsl-foundation` and SV both build with `core` and `alloc`
only, the move needs no `std` rework and keeps the closure tier.

### Feature contract

- The feature is named `std`. Each crate in the table declares
  `default = ["std"]`, so every dependent that takes the crate with default
  features builds unchanged.
- The crate root carries `#![cfg_attr(not(feature = "std"), no_std)]` and
  `extern crate alloc;`. With `std` disabled, shipped source names `core::`
  and `alloc::` paths only, and imports `alloc` items (`String`, `Vec`,
  `Box`, `ToString`, `format!`, `vec!`) explicitly, since the `no_std`
  prelude lacks them. An item that needs `std` is compiled only under
  `#[cfg(feature = "std")]`. Unit-test modules compiled with `std` disabled
  import their `alloc` items the same way, or declare `extern crate std;`
  under `#[cfg(test)]`.
- A dependency that has a `std` feature is declared with
  `default-features = false`, and the crate's `std` feature turns that
  dependency's `std` feature on (`serde/std`, `thiserror/std`,
  and an FSL dependency's own `std`). A dependency used only by `std` items
  is `optional = true` and enabled by `std` (`dep:<name>`).
- `--no-default-features` disables `std` and nothing else is needed to
  build. No second feature (`alloc`, `no_std`) exists: `alloc` is always
  required.
- No output changes meaning with `std` disabled. A collection whose
  iteration order reaches any output is ordered (`BTreeMap`, `BTreeSet` or a
  `Vec` in a stated order) in both configurations; the `std` feature never
  switches a map type or an encoding.
- The `std` feature changes no layer edge: ADR-011 §6.1's "Depends on"
  column holds in both configurations. A layer crate that depends on a lower
  FSL layer reaches the closure tier only when that lower layer is itself
  `no_std`-capable.

### Target and toolchain

The `no_std` target is `thumbv7em-none-eabi`, the governed target RT builds
its `std`-disabled runtime for (RT FR-275-AC-9) and the target the shared
leaves `filament-exact`, `filament-semantic-value` and `filament-canonical` build for
in their own gates. Its sysroot has no `std`, so a build that reaches `std`
fails there instead of passing on the host. It has pointer-width atomics, so
`alloc::sync::Arc` is available. The compiler is the default toolchain with
this target installed, at or above the floor RT sets in FR-275-AC-20; this
requirement adds no second toolchain.

### Tiers

- **Closure tier.** `cargo build --locked -p <crate> --no-default-features
  --target thumbv7em-none-eabi` succeeds. This holds only when every normal
  dependency in the crate's closure is `no_std`-capable with `std` disabled.
- **Crate tier.** The crate's own shipped source is `no_std` with `std`
  disabled: `cargo check --locked -p <crate> --no-default-features` succeeds
  on the host, and the crate's direct normal dependencies with `std`
  disabled are exactly the row's list. A crate is in this tier while some
  normal dependency in its closure is not `no_std`-capable; the row names
  the condition that moves it to the closure tier.

Each command selects one package with `-p`, never `--workspace`: the root
crate and other members enable `std` on shared dependencies, and Cargo's
feature unification would turn it back on.

### Per-crate rows

| Crate | Slice | Tier | Normal dependencies with `std` disabled | Behind `std` | Closure-tier condition |
| --- | --- | --- | --- | --- | --- |
| `fsl-foundation` | S3 (IR-587) | closure | `filament-exact` (no features; `#![no_std]`), `filament-semantic-value` (`#![no_std]`; from ADR-011 X-13 or X-14, whichever lands first), `serde` with `derive` and `alloc`, `serde_json` with `alloc`, `hashbrown` with `default-hasher`, `thiserror`, each with default features off; the `ix-trace-rs` proc macro, which runs on the host | no item: every `std::` path the crate uses (`cmp`, `fmt`, `str`, `hash`, `marker`, `num`, `iter`, `slice`, `error::Error`, `collections::{BTreeMap, BTreeSet, btree_map}`, `sync::Arc`) has a `core::` or `alloc::` equivalent on this target | holds: every dependency listed is `no_std`-capable |
| `fsl-package` | S5 (IR-589) | crate | `fsl-foundation` with default features off, `fsl-semantics`, `filament-checked` with default features off (from FR-400's X-13), `filament-semantic-value` and `ix-trace-rs` | `filament-contract-model`, `filament-canonical` (without `std` in the workspace table), `filament-exact` and `thiserror`, each optional and enabled by `std` because only `std` items use them (`serde` is a dev-dependency only: shipped source does not use it), and the items listed in "`fsl-package` surface with `std` disabled" | none in AD-001's slices: `fsl-package` stays crate tier. The evaluator path is `filament-eval`, `filament-checked` and the foundation items moved to SV (FR-403), so no slice makes `fsl-semantics`, `fsl-forms` or `fsl-cst` build with `std` disabled |

`fsl-semantics` and `fsl-eval` have no row. The `no_std` evaluator is
`filament-eval`'s (S6, IR-590, FR-403), gated in its own repository. S4
(IR-588) moves the evaluator-needed `fsl-semantics` code that needs no
model state into `filament-eval` or SV and leaves the model reads in `fsl-semantics`
behind `filament-eval`'s environment contract, so neither crate needs a `std`
feature for the evaluator.

### The checked-IR path

The checked-IR path is the in-memory checked package an evaluator reads:
the checked graph, dependency closure keyed by package identity, resolved
library selections and checked abstraction relation. It is separate from
the `filament.checked-package/v2` JSON wire.

With `std` disabled, `CheckedPackage::link(graph)` builds a package with an
empty dependency closure and no selections. The dependency-bearing
`link_with` constructor and wire intake remain `std` items. A `no_std`
constructor with dependencies and a `no_std` dependency reader are outside
this requirement.

With `std` disabled the checked-IR path reads no JSON. The shipped source of
`fsl-package` does not name `serde_json`; it reaches the crate through
`filament-contract-model` and through `fsl-semantics` and `fsl-cst`. The first
edge is behind `fsl-package`'s `std` feature. The others stay:
`fsl-package` is crate tier, so its host check needs only its own source to
be `no_std`.

FSpec FR-322 defines the `filament.checked-package/v2` wire. IR's
`filament-contract-model` owns its reader, and FSL's emitter writes it. Node
ids are `{package, path, ordinal}` objects, compared componentwise and never
hashed. A `no_std` crate that must read JSON uses `filament-canonical`'s
shared iterative reader (ADR-030 RU-2), never a second reader.

### `fsl-package` surface with `std` disabled

Every public export of `fsl-package`, by module:

| Module | With `std` disabled | Behind `std` |
| --- | --- | --- |
| `checked` | `CheckedPackage` with `link`, `bind_abstraction`, `bind_abstraction_at`, `abstraction`, `graph`, `shared_graph`, `dependencies`, `dependency_selections`; `ResolvedDependency` | `CheckedPackage::link_with` and the remembered emission; `Import`, the input only `link_with` takes; `LinkRefusal`, which only `link_with` returns; `EmittedPackage` |
| `export` | `export_bindings`, `BoundItem`, `ExportRefusal`, `UnboundElement` | none |
| `emit` | none | the whole module: `emit_checked`, `emit_checked_with_cancel`, `emit_package`, `checked_node_id`, `checked_occurrence`, `Emission`, `EmitRefusal`, `OmissionCause`, `OmittedNode`, and the `test-support` items `checked_node_id_of` and `emit_checked_with_fault` |
| `checked_v2` | none | the whole module: `read_import_view`, `supply_closure`, `clause_roots`, `resolve_clause_root`, `AdmittedPackages`, `ClauseRoot`, `ClauseRootUnresolved`, `ImportViewRefusal`, `SourceMapDefect`, `UnsupportedWire`, `V2ReadLimits`, `V2ReadRefusal` |

`bind_abstraction` and `bind_abstraction_at` behave the same with `std`
disabled. With `std` enabled, each clears the remembered emission when it
binds a relation, because the relation changes what the emitter writes
(and `bind_abstraction_at` adds a `declaration` occurrence at each site,
FSpec FR-451). A refused binding leaves the package and remembered emission
unchanged.

### Gate

The `make` target `build-no-std` runs, for each row, its tier's command and
`cargo clippy --locked -p <crate> --no-default-features` with
`-D warnings` (with `--target thumbv7em-none-eabi` for a closure-tier row),
in a target directory of its own (`$CARGO_TARGET_DIR/no-std`, else
`target/no-std`, so it reuses no other lane's artifacts, NFR-013). The
Makefile's `CI_CHECKS` lists it, so `make ci` runs it. It needs no network
and no tool beyond the repository toolchain. For `fsl-package` it also runs
`cargo test --locked -p fsl-package --no-default-features`, the only run of the
std-disabled surface tests and the compile-fail cases of AC-5 (NFR-015-AC-8).

## Rationale

AD-001 converts the evaluator's FSL dependencies one slice at a time, with
`std` kept on until IR-593 switches the default. A shared contract keeps
every slice's feature, target and gate the same, so a later slice adds a
row, not a new convention. Building for a target with no `std` in its
sysroot is the only check that cannot pass by accident on the host. The
host `cargo check` of the crate tier lets a crate clean its own source
before its dependencies are `no_std`-capable, so `fsl-package`'s row does
not wait for layers 3, 2 and 1. Clippy with `std` disabled catches unused imports and dead `cfg` code
that exist only in that configuration, which the default and all-features
lanes never build.

A default-on `std` feature keeps each slice from changing any dependent: the
workspace, the CLI and every test lane build `std`. Gating the JSON wire
instead of rewriting it keeps one reader (IR's) and one encoder
(`filament-canonical`) for `filament.checked-package/v2`, as ADR-013 §2 and
ADR-030 RU-2 require, and keeps structural node ids in their FSpec FR-322 form.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
| --- | --- | --- | --- |
| Per-crate rows whose tier command or clippy run fails in `make build-no-std` | 0 | 0 | Test |
| FSpec FR-322 conformance vectors that fail with default features | 0 | 0 | Test |

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| NFR-015-AC-1 | `fsl-foundation` declares a `std` feature with `default = ["std"]`, and `cargo build --locked -p fsl-foundation --no-default-features --target thumbv7em-none-eabi` succeeds on the default toolchain. | Test (TC-1110) |
| NFR-015-AC-2 | `cargo tree --locked -p fsl-foundation --no-default-features -e normal --depth 1 --target thumbv7em-none-eabi` lists exactly `filament-exact`, `filament-semantic-value` (from ADR-011 X-13 or X-14, whichever lands first), `serde`, `serde_json`, `hashbrown`, `thiserror` and the `ix-trace-rs` proc macro, and the full `cargo tree --locked -p fsl-foundation --no-default-features -e normal,features --target thumbv7em-none-eabi` lists no `std` feature of `serde`, `serde_json` or `thiserror`. | Test (TC-1110) |
| NFR-015-AC-3 | `cargo test --locked -p fsl-foundation` and `cargo test --locked -p fsl-foundation --no-default-features` both pass on the host, and every workspace test lane passes with `fsl-foundation`'s default features. | Test (TC-1110) |
| NFR-015-AC-4 | `fsl-package` declares a `std` feature with `default = ["std"]` that enables `dep:filament-contract-model` and `fsl-foundation/std`; `cargo check --locked -p fsl-package --no-default-features` succeeds on the host with the crate root `no_std`; and the full `cargo tree --locked -p fsl-package --no-default-features -e normal -i filament-contract-model` finds no path to `filament-contract-model`. | Test (TC-1111) |
| NFR-015-AC-5 | With `std` disabled, every export in the "With `std` disabled" column of the `fsl-package` surface table resolves, and every export in its "Behind `std`" column does not. | Test (TC-1111) |
| NFR-015-AC-6 | With default features, the `filament.checked-package/v2` bytes that `fsl-package` emits match the FSpec FR-322 conformance vectors (`cargo test -p fsl-package --lib checked_v2` over the vectors of the pinned standard dependency, FR-760), and the FR-091 S1-to-S4 round trip passes. | Test (TC-1111) |
| NFR-015-AC-7 | With `std` disabled, no shipped source of a crate in the per-crate table names `serde_json`, `HashMap` or `HashSet`. | Inspection (TC-1111) |
| NFR-015-AC-8 | `make build-no-std` runs AC-1's build for each closure-tier row and AC-4's host check for each crate-tier row, each with `-p`, plus `cargo clippy --no-default-features -D warnings` per row, `cargo test --no-default-features` for `fsl-package` (AC-5's evidence), in its own `no-std` target directory, and `build-no-std` is listed in the Makefile's `CI_CHECKS`; a shipped `std::` path added to a closure-tier crate outside `#[cfg(feature = "std")]` makes the target fail. | Test (TC-1110) |
| NFR-015-AC-9 | With default features, after `emit_checked` records an emission, `bind_abstraction` with valid bindings clears the remembered emission; `emit_checked` then refuses `UnlocatedOccurrence` for the unsited relation's generated occurrence, and `emit_package`, whose caller places that occurrence, includes the bound abstraction. | Test (TC-1111) |
| NFR-015-AC-10 | With default features, after `emit_checked` records an emission of a package with no abstraction relation, `bind_abstraction_at` with valid bindings and one site clears the remembered emission, and emitting again includes the relation and its declaration occurrence. After an emission, `bind_abstraction_at` with one binding whose key names a declaration the package does not hold refuses with `AbstractionRefusal::MissingDeclaration` and retains the remembered emission unchanged. | Test (TC-1111) |
| NFR-015-AC-11 | **RETIRED (source-byte integrity removed).** Withdrawn with no replacement: `fsl-foundation` takes no hashing dependency. | Test (TC-1110), retired |

## Verification

TC-1110 builds `fsl-foundation` for `thumbv7em-none-eabi` with `std` off,
reads its dependency and feature graph, runs its tests in both
configurations and checks that `make build-no-std` is part of `make ci` and
fails on a shipped `std` path. TC-1111 checks `fsl-package` on the host with
`std` off, reads its dependency closure and its whole public surface, and
reruns the FR-322 conformance vectors with default features. Rust tests
carry `#[trace("TC-...", "NFR-015-AC-...")]` attributes (NFR-005).

## Dependencies

- [AD-001](../assurance/AD-001-shared-evaluation-core-interface.md) slices
  S3 (IR-587) and S5 (IR-589).
- [ADR-011](../decisions/ADR-011-stage-dag-and-dependency-architecture.md)
  §6.1 layer rows, FB-05 and §7.2 with X-11.
- [ADR-030](../decisions/ADR-030-arbitrary-nesting-depth-no-fixed-caps.md)
  RU-2 (one shared JSON reader in `filament-canonical`).
- [NFR-013](NFR-013-isolate-native-ci-feature-artifacts.md) (lane target
  directories).
- FSpec FR-322 (`filament.checked-package/v2`); RT FR-275-AC-9 and AC-20
  (governed target and toolchain floor).
