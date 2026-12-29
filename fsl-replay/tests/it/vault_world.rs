// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-023 section 8's secure vault as a checked world for the hyper identity
//! tests: the `test/vault` domain package (object type `Vault`, secret `h` and
//! public output `l` over `Int[0, 1]`, population `vaults`, operations
//! `step(i)` and `reset()`), the same package again as a second model under
//! alias `N`, and a unit that declares one hyper clause.

use filament_exact::NodeKey;
use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeMap;

fn fixture_node(fill: u8) -> NodeKey {
    fsl_replay_base::test_support::fixture_node(fill)
}

use filament_checked::key::DeclarationKey;
use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_exact::ValueLimits;
use filament_semantic_value::checking::CheckingLimits;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{ExpansionLimits, ModelSimulationRequest, PopulationUniverse};
use fsl_foundation::bound::ProofBound;
use fsl_foundation::SourceIdentity;
use fsl_package::CheckedPackage;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_semantics::check::{
    admit_integer_division, check_clauses, check_hyper_clauses, CheckedHyper, PackageDeclarations,
};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{admit_unit, meaning};
use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
use fsl_semantics::value::DefinitionRole;
use serde_json::{json, Value as Json};

const PACKAGE: &str = "test/vault";
const OTHER: &str = "test/vault-other";
const OTHER_ALIAS: &str = "N";

/// Explicit output allowance for one native SMT settlement in this fixture.
pub(crate) fn settlement_output_owner() -> fsl_foundation::budget::OutputAdmission {
    fsl_foundation::budget::OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        projected_nodes: 1_000_000,
    })
}

pub const UNLIMITED: ValueLimits = ValueLimits {
    integer_bits: 1 << 20,
    decimal_digits: 1 << 20,
    scale_expansion: 1 << 20,
    text_input_bytes: 1 << 20,
    text_scalars: 1 << 20,
    normalized_scalars: 1 << 20,
    unit_edges: 1 << 20,
    value_occurrences: 1 << 20,
};

/// The value bounds of every call this fixture makes: [`UNLIMITED`] over a
/// handle nothing cancels.
pub fn bounds() -> &'static filament_exact::Bounds {
    static BOUNDS: std::sync::LazyLock<filament_exact::Bounds> = std::sync::LazyLock::new(|| {
        fsl_replay_spine::route::route_bounds(UNLIMITED, &filament_exact::Cancel::new())
    });
    &BOUNDS
}

/// A fresh evaluation context over [`bounds`], with default storage limits.
pub fn ctx() -> fsl_eval::context::EvalContext<'static> {
    fsl_replay_spine::route::route_ctx(bounds(), filament_eval::StorageLimits::default())
}

/// ADR-023 section 1's `NonInterference`, with `match` when asked.
pub fn non_interference(matched: &str, fairness: &str) -> String {
    with_body(matched, fairness, "always holds(v.l @ a = v.l @ b)")
}

/// `NonInterference` with `body`.
pub fn with_body(matched: &str, fairness: &str, body: &str) -> String {
    format!(
        "hyper NonInterference using inf over behaviours (v: V::Vault) \
         forall trace a of V {fairness} forall trace b of V {fairness} {matched} \
         {{ {body} }}"
    )
}

/// The body of FR-315-AC-43: in the safety fragment, not `always` over a
/// state predicate.
pub const MONITORED: &str =
    "always (holds(v.h @ a = v.h @ b) implies always holds(v.l @ a = v.l @ b))";

/// How the world's `Vault` is declared: with `reset` and the contract of
/// `step`.
pub struct Build<'a> {
    /// Whether `Vault` has FR-176-AC-3's `reset`.
    pub reset: bool,
    /// The postcondition of `step`, over `self` and `i`.
    pub post: &'a str,
    /// Further declarations of the unit.
    pub extra: &'a str,
    /// Whether `Vault` also has the no-op `widen(n: Int[0, 70000])`, whose
    /// parameter has more values than FR-120 enumerates.
    pub wide: bool,
}

/// ADR-023 section 8's secure vault: `step(i)` sets `l` to `i`.
pub const SECURE: Build<'static> = Build {
    reset: false,
    post: "self.l = i",
    extra: "",
    wide: false,
};

/// The `match` of `NonInterference`: equal operations with equal inputs.
pub const EQUAL_INPUTS: &str =
    "match { a.step.op = b.step.op and a.step.Vault::step.i = b.step.Vault::step.i }";

/// ADR-023 section 1's `SavesPower`, over two models.
pub const SAVES_POWER: &str =
    "hyper SavesPower using inf over behaviours (d: V::Vault, e: N::Vault) \
     forall trace s of V forall trace n of N \
     match { s.step.Vault::step.i = n.step.Vault::step.i } \
     { always holds(d.l @ s = e.l @ n) }";

/// An HP-3 clause.
pub const FORALL_EXISTS: &str = "hyper Exists using inf over behaviours (v: V::Vault) \
     forall trace a of V exists trace b of V { always holds(v.l @ a = v.l @ b) }";

/// A liveness body (FR-176-AC-3).
pub const LIVENESS: &str = "hyper Live using inf over behaviours (v: V::Vault) \
     forall trace a of V { always eventually holds(v.l @ a = 0) }";

fn ident(suffix: &str) -> String {
    format!("ix://{PACKAGE}/{suffix}")
}

pub(crate) fn key(suffix: &str) -> DeclarationKey {
    DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident(suffix),
    }
}

/// The declaration `suffix` of the second model.
pub(crate) fn other_key(suffix: &str) -> DeclarationKey {
    DeclarationKey {
        package: OTHER.to_owned(),
        node: format!("ix://{OTHER}/{suffix}"),
    }
}

fn origin(identity: &str) -> Json {
    json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
        "inputIdentities": [identity]}})
}

fn wire_type(identity: &str, kind: &str, extra: Json) -> Json {
    let mut node = json!({
        "identity": identity, "displayName": identity,
        "kind": {"module": PACKAGE, "name": kind}, "roles": [],
        "origin": origin(identity), "constraints": [], "extensions": [],
        "unknownPolicy": "reject",
    });
    for (name, value) in extra.as_object().expect("extra members") {
        node[name] = value.clone();
    }
    node
}

/// `Int[0, 70000]`.
fn wide_type() -> Json {
    let identity = ident("Wide");
    let constraint = |keyword: &str, value: &str| {
        json!({
            "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"), "origin": origin(&identity),
        })
    };
    wire_type(
        &identity,
        "value_type",
        json!({"scalar": "integer",
            "constraints": [constraint("min", "0"), constraint("max", "70000")]}),
    )
}

/// `Int[0, 1]`.
fn bit() -> Json {
    let identity = ident("Bit");
    let constraint = |keyword: &str, value: &str| {
        json!({
            "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"), "origin": origin(&identity),
        })
    };
    wire_type(
        &identity,
        "value_type",
        json!({"scalar": "integer",
            "constraints": [constraint("min", "0"), constraint("max", "1")]}),
    )
}

fn field(name: &str) -> Json {
    let identity = ident(&format!("Vault/{name}"));
    json!({
        "identity": identity, "name": name, "typeRef": ident("Bit"),
        "presence": "required", "nullable": false, "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": origin(&identity),
    })
}

/// An operation of `Vault` with frame `modifies_receiver` the fields `modifies`
/// (the vault it is applied to; the same as `modifies [l]` over one vault),
/// taking `i: Bit` when `input`.
fn operation(name: &str, input: bool, modifies: &[&str]) -> Json {
    let identity = ident(&format!("Vault/{name}"));
    let params: Vec<Json> = input
        .then(|| {
            let parameter = format!("{identity}/i");
            json!({
                "identity": parameter, "name": "i", "typeRef": ident("Bit"),
                "presence": "required", "nullable": false, "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": origin(&parameter),
            })
        })
        .into_iter()
        .collect();
    json!({
        "identity": identity, "name": name, "params": params, "pre": [], "post": [],
        "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
            "startLine": 1, "startColumn": 1}},
        "frame": {"modifies": [],
            "modifies_receiver": modifies.iter().map(|field| ident(&format!("Vault/{field}")))
                .collect::<Vec<_>>(),
            "creates": [], "deletes": []},
    })
}

/// The domain package, with the `busy` field and the `mix` operation when
/// `busy`, and the population `docks` of the type `Dock`, which precedes
/// `vaults` in declaration order, when `docks`.
fn document(busy: bool, reset: bool, wide: bool, docks: bool) -> Vec<u8> {
    let vault = ident("Vault");
    let constructs: Vec<Json> = [
        ("object_type", meaning::OBJECT_TYPE),
        ("population", meaning::POPULATION),
        ("value_type", meaning::VALUE_TYPE),
    ]
    .into_iter()
    .map(|(name, meaning)| {
        json!({"kind": {"module": PACKAGE, "name": name}, "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record", "members": {},
                "meaning": meaning}})
    })
    .collect();
    let mut operations = vec![operation(
        "step",
        true,
        if busy { &["l", "busy"] } else { &["l"] },
    )];
    if reset {
        operations.push(operation("reset", false, &["l"]));
    }
    if wide {
        let mut widen = operation("widen", false, &[]);
        widen["params"] = json!([{
            "identity": ident("Vault/widen/n"), "name": "n", "typeRef": ident("Wide"),
            "presence": "required", "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": origin(&ident("Vault/widen/n")),
        }]);
        operations.push(widen);
    }
    let mut fields = vec![field("h"), field("l")];
    if busy {
        operations.push(operation("mix", false, &["busy"]));
        fields.push(field("busy"));
    }
    let vaults = ident("vaults");
    let mut types = vec![
        bit(),
        wire_type(
            &vault,
            "object_type",
            json!({
                "supertypes": [],
                "fields": fields,
                "operations": operations,
                "relationships": [],
            }),
        ),
    ];
    if wide {
        types.push(wide_type());
    }
    let mut populations = vec![json!({
        "identity": vaults, "displayName": vaults,
        "kind": {"module": PACKAGE, "name": "population"},
        "members": [vault], "extent": "closed", "origin": origin(&vaults),
    })];
    if docks {
        let (dock, docks) = (ident("Dock"), ident("docks"));
        types.push(wire_type(
            &dock,
            "object_type",
            json!({"supertypes": [], "fields": [], "operations": [], "relationships": []}),
        ));
        populations.push(json!({
            "identity": docks, "displayName": docks,
            "kind": {"module": PACKAGE, "name": "population"},
            "members": [dock], "extent": "closed", "origin": origin(&docks),
        }));
    }
    json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": ident("spec"), "version": "1.0.0", "dialect": "spec-bundle"},
        "package": {"identity": PACKAGE, "version": "1.0.0",
            "mappingVersions": [], "profileVersions": []},
        "occurrences": [], "extensions": [],
        "constructs": constructs,
        "types": types,
        "populations": populations,
    })
    .to_string()
    .into_bytes()
}

/// The vault again under another package identity: the second model of a
/// clause over two aliases.
fn other_document(document: &[u8]) -> Vec<u8> {
    String::from_utf8(document.to_vec())
        .expect("the document is UTF-8")
        .replace(PACKAGE, OTHER)
        .into_bytes()
}

fn declarations(documents: &[&[u8]], text: &str) -> PackageDeclarations {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let packages = fsl_model_intake::package_input(
        documents.iter().copied(),
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("agent-ix", "hyper"),
        "hyper.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 parses the unit");
    assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the model selection admits")
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_form(
            &qsl3309_parser_context,
            text,
            fsl_cst::SyntaxLimits::default(),
            &filament_exact::Cancel::new(),
        )
    })
    .expect("the operation clauses parse");
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        built,
        models,
        Vec::new(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the unit assembles");
    // `div` reads truncating integer division.
    declarations.integer_division = Some(
        admit_integer_division(
            &[DefinitionRole::IntegerDivisionTruncating.reference()],
            None,
        )
        .expect("the division profile admits"),
    );
    declarations
}

/// One snapshot of the vaults `(key, (h, l))`, provisioned in `snapshots`;
/// each vault of a busy world has `busy` as its flag.
fn snapshot(
    snapshots: &mut fsl_semantics::model::observation::DocumentProvision,
    name: &str,
    vaults: &[(&str, (i64, i64))],
    busy: Option<i64>,
    second: Option<&[(&str, (i64, i64))]>,
) -> DocumentRef {
    let header = json!({"identity": PACKAGE});
    let population = |package: &str, vaults: &[(&str, (i64, i64))]| {
        let ident = |suffix: &str| format!("ix://{package}/{suffix}");
        json!({"population": ident("vaults"), "complete": true,
            "objects": vaults.iter().map(|(key, (h, l))| {
                let mut fields = json!({"h": {"integer": h.to_string()},
                    "l": {"integer": l.to_string()}});
                if let Some(busy) = busy {
                    fields["busy"] = json!({"integer": busy.to_string()});
                }
                json!({"key": key, "type": ident("Vault"), "fields": fields})
            }).collect::<Vec<_>>()})
    };
    let populations: Vec<Json> = std::iter::once(population(PACKAGE, vaults))
        .chain(second.map(|second| population(OTHER, second)))
        .collect();
    let body = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": name},
        "observation": "current", "model": header,
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": populations,
    });
    let bytes = body.to_string().into_bytes();
    snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    DocumentRef {
        authority: "test".to_owned(),
        identity: name.to_owned(),
    }
}

/// The unit text: the header selecting the domain package as `V` (and the
/// second as `N`), the secure `step` contract, and `body`.
fn unit_text(other: Option<&[u8]>, build: &Build<'_>, body: &str) -> String {
    let second = if other.is_some() {
        format!("model {OTHER_ALIAS} = \"{OTHER}\";\n")
    } else {
        String::new()
    };
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         profile ep = \"filament.temporal.event-position.false-extension/v1\";\n\
         model V = \"{PACKAGE}\";\n\
         {second}function Noop using v(): Boolean pure {{ true }}\n\
         post Step using v on V::Vault::step {{ {} }}\n{}\n{body}",
        build.post, build.extra,
    )
}

/// A checked vault world with one hyper clause.
pub struct World {
    package: CheckedPackage,
    temporal_clause: Option<CheckedTemporalClause>,
    /// The claim occurrence of the node of `package`'s graph that holds
    /// `temporal_clause`, what a certificate request names it by.
    temporal_occurrence: Option<filament_semantic_value::provenance::OccurrenceKey>,
    /// The same clause as S3 checked it, before any package assembled it.
    pub unassembled: CheckedHyperClause,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    /// A provision that holds no document.
    no_snapshots: fsl_semantics::model::observation::DocumentProvision,
    initial: Vec<DocumentRef>,
    /// The keys of the universe of `vaults`.
    pub universe: Vec<String>,
    /// The keys of the universe of the second model's `vaults`, when it has
    /// one.
    pub other_universe: Option<Vec<String>>,
    /// The subject of alias `N` of a world built by [`World::two_aliases`]:
    /// its own universes and initial states.
    alias_n: Option<AliasN>,
}

/// The universes and initial states of the second alias's subject.
struct AliasN {
    universe: Vec<String>,
    other_universe: Vec<String>,
    initial: Vec<DocumentRef>,
}

impl World {
    /// The vault started from `(h, l) = (0, 0)` and `(1, 0)`, with `vaults`
    /// the universe, and the hyper clause `declaration`; the vault is also the
    /// second model under alias `N` when `second`.
    pub fn new(universe: &[&str], second: bool, declaration: &str) -> Self {
        let build = Build {
            reset: true,
            ..SECURE
        };
        Self::build(universe, second, declaration, &build)
    }

    /// As [`World::new`], with the vault declared as `build` says.
    pub fn build(universe: &[&str], second: bool, declaration: &str, build: &Build<'_>) -> Self {
        Self::assemble(
            universe,
            second.then_some(universe),
            None,
            declaration,
            build,
            CheckMode::Linked,
            false,
        )
    }

    /// [`World::new`] of a model that also declares the population `docks`,
    /// which precedes `vaults` in declaration order.
    pub fn behind_another_population(universe: &[&str], declaration: &str) -> Self {
        let build = Build {
            reset: true,
            ..SECURE
        };
        Self::assemble(
            universe,
            None,
            None,
            declaration,
            &build,
            CheckMode::Linked,
            true,
        )
    }

    /// A world with genuine Kernel-checked function bodies; clauses remain Linked.
    pub fn build_with_kernel_function(
        universe: &[&str],
        declaration: &str,
        build: &Build<'_>,
        function: &str,
    ) -> Self {
        let extra = format!("{}{function}\n", build.extra);
        let build = Build {
            reset: build.reset,
            post: build.post,
            extra: &extra,
            wide: build.wide,
        };
        Self::assemble(
            universe,
            None,
            None,
            declaration,
            &build,
            CheckMode::Kernel,
            false,
        )
    }

    /// A clause over two aliases whose subjects have disjoint universes:
    /// alias `V`'s subject holds the vaults `v` of `V` and `n` of `N`, alias
    /// `N`'s subject the vaults `v` of `V` and `m` of `N`, each from
    /// `(h, l) = (0, 0)` and `(1, 0)`.
    pub fn two_aliases(declaration: &str, build: &Build<'_>) -> Self {
        Self::assemble(
            &["v"],
            Some(&["n"]),
            Some((&["v"], &["m"])),
            declaration,
            build,
            CheckMode::Linked,
            false,
        )
    }

    fn assemble(
        universe: &[&str],
        other_universe: Option<&[&str]>,
        alias_n: Option<(&[&str], &[&str])>,
        declaration: &str,
        build: &Build<'_>,
        mode: CheckMode,
        docks: bool,
    ) -> Self {
        let second = other_universe.is_some();
        let document = document(false, build.reset, build.wide, docks);
        let other = second.then(|| other_document(&document));
        let other = other.as_deref();
        let documents: Vec<&[u8]> = std::iter::once(document.as_slice()).chain(other).collect();
        let text = unit_text(other, build, &format!("{declaration}\n"));
        let assembled = declarations(&documents, &text);
        let temporal_clause = check_clauses(&assembled)
            .into_iter()
            .next()
            .map(|checked| checked.expect("the temporal clause checks").0);
        let graph = assembled
            .check(
                mode,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("{text}: the unit checks: {refusals:?}"));
        let package = CheckedPackage::link(graph);
        let unassembled = match check_hyper_clauses(&declarations(&documents, &text))
            .into_iter()
            .next()
        {
            Some(Ok(CheckedHyper::Behaviours(clause))) => clause.0,
            other => panic!("{declaration}: a checked hyper clause, not {other:?}"),
        };
        let mut snapshots = BTreeMap::new();
        let starts = [(0, 0), (1, 0)];
        let mut initials = |name: &str, universe: &[&str], other_universe: Option<&[&str]>| {
            starts
                .iter()
                .enumerate()
                .map(|(index, start)| {
                    let vaults: Vec<(&str, (i64, i64))> =
                        universe.iter().map(|key| (*key, *start)).collect();
                    let others: Option<Vec<(&str, (i64, i64))>> =
                        other_universe.map(|keys| keys.iter().map(|key| (*key, *start)).collect());
                    snapshot(
                        &mut snapshots,
                        &format!("{name}{index}"),
                        &vaults,
                        None,
                        others.as_deref(),
                    )
                })
                .collect::<Vec<_>>()
        };
        let initial = initials("s", universe, other_universe);
        let alias_n = alias_n.map(|(universe, other_universe)| AliasN {
            universe: universe.iter().map(|key| (*key).to_owned()).collect(),
            other_universe: other_universe.iter().map(|key| (*key).to_owned()).collect(),
            initial: initials("n", universe, Some(other_universe)),
        });
        let keys = |keys: &[&str]| keys.iter().map(|key| (*key).to_owned()).collect::<Vec<_>>();
        let temporal_occurrence = temporal_clause.as_ref().and_then(|clause| {
            package
                .checked()
                .temporal_clauses()
                .iter()
                .find(|node| node.clause() == clause)
                .map(fsl_replay::node_occurrence)
        });
        Self {
            package,
            temporal_clause,
            temporal_occurrence,
            unassembled,
            packages: fsl_model_intake::package_input(
                documents.iter().copied(),
                fixture_bounds(),
                fixture_storage(),
            )
            .unwrap(),
            snapshots,
            no_snapshots: BTreeMap::new(),
            initial,
            universe: keys(universe),
            other_universe: other_universe.map(keys),
            alias_n,
        }
    }

    /// The world with an empty initial list.
    pub fn without_initial_states(mut self) -> Self {
        self.initial.clear();
        self
    }

    /// The clause as the world's package assembled it.
    pub fn clause(&self) -> &CheckedHyperClause {
        &self.package.checked().hyper_clauses()[0]
    }

    /// The package the subjects are over.
    pub fn package(&self) -> &CheckedPackage {
        &self.package
    }

    /// The vault's subject over `package`, with `bounds` as its proof bounds.
    pub fn subject_over<'a>(
        &'a self,
        package: &'a CheckedPackage,
        bounds: Vec<ProofBound>,
    ) -> ModelSubject<'a> {
        self.subject_with(
            package,
            bounds,
            &self.initial,
            &self.universe,
            self.other_universe.as_ref(),
        )
    }

    /// The subject of alias `N` of a [`World::two_aliases`] world.
    pub fn subject_n(&self) -> ModelSubject<'_> {
        let alias = self.alias_n.as_ref().expect("a two-alias world");
        self.subject_with(
            &self.package,
            Vec::new(),
            &alias.initial,
            &alias.universe,
            Some(&alias.other_universe),
        )
    }

    fn subject_with<'a>(
        &'a self,
        package: &'a CheckedPackage,
        bounds: Vec<ProofBound>,
        initial: &[DocumentRef],
        universe: &'a Vec<String>,
        other_universe: Option<&'a Vec<String>>,
    ) -> ModelSubject<'a> {
        ModelSubject {
            simulation: ModelSimulationRequest {
                input: fsl_eval::simulation::model::ModelCheckInput::source(package),
                packages: &self.packages,
                snapshots: &self.snapshots,
                initial: initial.to_vec(),
                universes: [(key("vaults"), Some(universe))]
                    .into_iter()
                    .chain([(other_key("vaults"), other_universe)])
                    .filter_map(|(population, keys)| {
                        keys.map(|keys| PopulationUniverse {
                            population,
                            keys: keys.clone(),
                        })
                    })
                    .collect(),
                limits: fsl_eval::simulation::model::SubjectRunLimits {
                    normalization: ModelNormalizationLimits::default(),
                    observation: ObservationLimits::default(),
                    expansion: ExpansionLimits {
                        max_candidates: 1_000_000,
                    },
                    emit: fsl_package::EmitLimits::fixture(),
                },
            },
            proof_bounds: bounds,
        }
    }

    /// The vault's subject over a `snapshots` provision that lacks the
    /// document an initial state names, which FR-120 does not admit.
    pub fn unadmitted_subject(&self) -> ModelSubject<'_> {
        let mut subject = self.subject();
        subject.simulation.snapshots = &self.no_snapshots;
        subject
    }

    /// The vault's subject.
    pub fn subject(&self) -> ModelSubject<'_> {
        self.subject_over(&self.package, Vec::new())
    }

    /// The checker's subject over the vault (FR-1051 "No producer objects"):
    /// the package [`World::subject`] names, its binding, limits and proof
    /// bounds.
    pub fn checked_subject(&self) -> fsl_replay::CheckedSubject<'_> {
        let ModelSubject {
            simulation,
            proof_bounds,
        } = self.subject();
        fsl_replay::CheckedSubject {
            expansions: Default::default(),
            reference_budget: None,
            package: fsl_replay::SubjectPackage::Source {
                package: &self.package,
                read: None,
            },
            binding: fsl_replay::SubjectBinding {
                universe_selectors: Vec::new(),
                packages: simulation.packages,
                snapshots: simulation.snapshots,
                initial: simulation.initial,
                universes: simulation.universes,
            },
            limits: simulation.limits,
            proof_bounds,
        }
    }

    /// The claim occurrence of the world's temporal clause: the node of the
    /// package's graph that holds the separately checked clause.
    pub fn temporal_claim(&self) -> &filament_semantic_value::provenance::OccurrenceKey {
        self.temporal_occurrence
            .as_ref()
            .expect("the package lists the world's temporal clause")
    }
}

/// Source-route closure requests carry the producer's emitted bytes and
/// dependency closure. The checker binds and reads this evidence itself.
fn closure_request<'a>(world: &'a World) -> fsl_replay::CertificateRequest<'a> {
    fsl_replay::CertificateRequest {
        subject: world.checked_subject(),
        temporal_clock_selections: &[],
        item: fsl_replay::CheckItem::Clause {
            claim: world.temporal_claim(),
        },
        package_provision: fsl_package::provide_package(
            &world.package,
            &[],
            fsl_package::EmitLimits::fixture(),
            &filament_exact::Cancel::new(),
        )
        .map(Some),
        smt_encoding: Default::default(),
    }
}

/// FR-1000: replay identities retain the checked source occurrence when a
/// called function body contains a reference literal that I2 cannot encode.
#[test]
fn called_function_reference_literals_keep_temporal_and_hyper_identities() {
    use fsl_replay::{ClauseHyperIdentity, ClauseIdentity};
    use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};

    let function = "function reference using v(): Reference<V::Vault> pure { V::Vault#\"v\" }";
    let temporal = "temporal Literal using inf over (v: V::Vault) clock \"model-steps\" on origin { always holds(reference() = reference()) }";
    let hyper = with_body("", "", "always holds(reference() = reference())");
    let build = Build {
        reset: true,
        extra: function,
        ..SECURE
    };
    let world = World::build(&["v"], false, &format!("{hyper}\n{temporal}"), &build);
    let subject = world.subject();
    let temporal_clause = world
        .temporal_clause
        .as_ref()
        .expect("the temporal clause checks");
    let temporal_identity = ClauseIdentity::resolve(
        fsl_package::provide_package,
        world.package(),
        subject.simulation.packages,
        temporal_clause,
        &[],
        (fixture_bounds(), fixture_storage()),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("the temporal source identity bypasses unsupported I2 function literals");

    let hyper_identity = ClauseHyperIdentity::resolve(
        fsl_package::provide_package,
        world.package(),
        &world.packages,
        world.clause(),
        &[],
        (fixture_bounds(), fixture_storage()),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("ClauseHyperIdentity::resolve preserves the checked source occurrence");

    // A held read resolves the same identities without being consulted: it
    // is another unit's, which holds no temporal clause and another hyper
    // clause.
    let other = World::build(&["v"], false, FORALL_EXISTS, &SECURE);
    let emit = fsl_package::EmitLimits::fixture();
    let read = fsl_package::read_evaluation_package(
        other.package(),
        fsl_semantics::library::LibraryName::new(other.package().checked().package_name())
            .expect("the package name is a library name"),
        &other.packages,
        emit.read_limits(),
        emit,
    )
    .expect("the other unit reads back");
    assert_eq!(
        ClauseIdentity::resolve_in(
            world.package(),
            &read,
            temporal_clause,
            fixture_bounds(),
            fixture_storage()
        ),
        Ok(temporal_identity)
    );
    assert_eq!(
        ClauseHyperIdentity::resolve_in(
            world.package(),
            &read,
            world.clause(),
            fixture_bounds(),
            fixture_storage()
        ),
        Ok(hyper_identity)
    );
}

/// A held strict read is lent only for the package that emitted it, the
/// domain packages it was read against and an `emit.output_bytes` its bytes
/// fit; a lookup it is not lent for reads its own, so that bound still
/// refuses. Untagged: no acceptance criterion states when a read is lent.
#[test]
fn a_held_strict_read_is_lent_only_where_it_repeats_the_lookup() {
    use fsl_replay::{ClauseIdentity, ClauseRootRefusal};
    use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};

    let temporal = format!(
        "temporal Live using inf over (v: V::Vault) clock \"model-steps\" on origin {{ {} }}",
        "always holds(true)"
    );
    let declaration = format!("{FORALL_EXISTS}\n{temporal}");
    let world = World::build(&["v"], false, &declaration, &SECURE);
    // Equal content, another package and another domain-package input.
    let twin = World::build(&["v"], false, &declaration, &SECURE);
    let emit = fsl_package::EmitLimits::fixture();
    let emission = fsl_package::emit(
        world.package(),
        &fsl_package::EmitRequest {
            temporal_selections: Some(&[]),
            ..fsl_package::EmitRequest::new(emit)
        },
    )
    .expect("the package emits");
    let read = fsl_package::read_evaluation_package(
        world.package(),
        fsl_semantics::library::LibraryName::new(world.package().checked().package_name())
            .expect("the package name is a library name"),
        &world.packages,
        emit.read_limits(),
        emit,
    )
    .expect("the package reads back");
    let held = fsl_package::SourceRead::new(&read, &world.packages, &[]);
    let size = u64::try_from(emission.package().bytes().len()).expect("the size fits u64");
    let fitting = emit.with_output_bytes(size);
    let under = emit.with_output_bytes(size - 1);

    assert!(held
        .admitted_for(world.package(), &world.packages, &[], fitting)
        .is_some());
    assert!(held
        .admitted_for(twin.package(), &world.packages, &[], fitting)
        .is_none());
    assert!(held
        .admitted_for(world.package(), &twin.packages, &[], fitting)
        .is_none());
    assert!(held
        .admitted_for(world.package(), &world.packages, &[], under)
        .is_none());

    let clause = world
        .temporal_clause
        .as_ref()
        .expect("the temporal clause checks");
    let mut subject = world.subject();
    subject.simulation.input.source_read = Some(held);
    subject.simulation.limits.emit = under;
    let refusal = ClauseIdentity::resolve_for_run(
        fsl_package::provide_package,
        &subject.simulation,
        world.package(),
        clause,
        &[],
        fixture_bounds(),
        fixture_storage(),
    );
    assert!(
        matches!(refusal, Err(ClauseRootRefusal::EmitLimit(_))),
        "{refusal:?}"
    );
}

/// The TP-4 closure replay fixtures (FR-338-AC-24, FR-338-AC-25).
///
/// The explicit path keeps the child module directory the same for every
/// includer: fsl-conformance includes this file by `#[path]`, which would
/// otherwise resolve `tp4/` beside this file instead of under `vault_world/`.
#[path = "vault_world/tp4"]
mod tp4 {
    mod false_claim;

    use std::collections::{BTreeMap, BTreeSet};

    use filament_checked::model::temporal::CheckedTemporalClause;
    use filament_checked::model::temporal::TemporalProfile;
    use filament_exact::Cancel;
    use filament_exact::ValueType;
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_eval::automaton::{
        translate, BuchiState, BuchiStates, ContextBinding, Letter, StateContext, SubjectKind,
    };
    use fsl_eval::simulation::model::ModelSystem;
    use fsl_eval::smt::{encode_smt_query, SmtItem, SmtQueryKind};
    use fsl_replay::settle::TerminalRecordCrossCheck;
    use fsl_replay::ClauseIdentity;
    use fsl_replay::{
        check_components, check_smt_proof, settle_smt_proof, settle_smt_proof_with_evidence,
        BackendId, CertificateCheckLimits, CertificateLocus, CertificateRequest, CertificateRule,
        ClosureCertificate, ComponentCertificate, CrossCheck, CrossCheckRefusal, CrossCheckRun,
        CrossCheckVerdict, InconclusiveCause, ModelCheckLimits, OutcomeItem, ProofBasis,
        ProofFormat, RecordedWarning, RefutedQuery, ReplayRefusal, RequestIndex, SmtProofBasis,
        SmtProofCertificate, SmtProofOutcome, TemporalCertificateCheck, TerminalRecord,
        TerminalValue,
    };
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::{Json, World, FORALL_EXISTS};

    fn temporal_request<'a>(world: &'a World) -> CertificateRequest<'a> {
        super::closure_request(world)
    }

    fn tp2_request<'a>(world: &'a World) -> CertificateRequest<'a> {
        temporal_request(world)
    }

    fn tp2_world() -> World {
        let temporal = "temporal Bounded using ep over (v: V::Vault) clock \"model-steps\" on origin { always[0,3] holds(v.l = v.l) }";
        World::new(&["v"], false, &format!("{FORALL_EXISTS}\n{temporal}"))
    }

    fn infinite_world() -> World {
        let temporal = "temporal Invariant using inf over (v: V::Vault) clock \"model-steps\" on origin { always holds(v.l = v.l) }";
        World::new(&["v"], false, &format!("{FORALL_EXISTS}\n{temporal}"))
    }

    fn tautology_refutation(query: &[u8], positions: &[u64]) -> Vec<u8> {
        let script = String::from_utf8(query.to_vec()).expect("SMT script is UTF-8");
        let assertion = script
            .lines()
            .filter_map(|line| line.strip_prefix("(assert ")?.strip_suffix(')'))
            .next_back()
            .expect("query has a final assertion");
        let mut proof = format!("(assume a0 {assertion})");
        let mut ids = Vec::with_capacity(positions.len() + 1);
        let negated_equalities = positions
            .iter()
            .map(|position| format!("(not (= s{position}.v.l s{position}.v.l))"))
            .collect::<Vec<_>>();
        if assertion.starts_with("(or ") {
            proof.push_str(&format!(
                "(step split (cl {}) :rule or :premises (a0))",
                negated_equalities.join(" ")
            ));
            ids.push("split".to_owned());
        } else {
            ids.push("a0".to_owned());
        }
        for position in positions {
            let equality = format!("(= s{position}.v.l s{position}.v.l)");
            assert!(script.contains(&equality), "query contains {equality}");
            let id = format!("r{position}");
            proof.push_str(&format!("(step {id} (cl {equality}) :rule eq_reflexive)"));
            ids.push(id);
        }
        proof.push_str(&format!(
            "(step empty (cl) :rule resolution :premises ({}))",
            ids.join(" ")
        ));
        proof.into_bytes()
    }

    fn bounded_always_refutation(query: &[u8], positions: &[u64]) -> Vec<u8> {
        bounded_always_refutation_of(query, positions, true)
    }

    /// The refutation template of a bounded `always` query; `grounded` says
    /// the query must contain each reflexive equality the template resolves
    /// (the true claim), and a forger leaves it off.
    fn bounded_always_refutation_of(query: &[u8], positions: &[u64], grounded: bool) -> Vec<u8> {
        let script = String::from_utf8(query.to_vec()).expect("SMT script is UTF-8");
        let assertions = script
            .lines()
            .filter_map(|line| line.strip_prefix("(assert ")?.strip_suffix(')'))
            .collect::<Vec<_>>();
        let final_assertion = assertions.last().expect("query has a final assertion");
        let disjuncts = split_or_terms(final_assertion);
        let initial = assertions
            .iter()
            .find(|assertion| **assertion == "(not h0)")
            .expect("bounded always query negates the initial history flag");
        let mut proof = format!("(assume initial {initial})");
        let mut negative_flags = vec!["initial".to_owned()];
        for position in 1..=positions.last().copied().unwrap_or(0) {
            let previous = position - 1;
            let transition = assertions
                .iter()
                .find(|assertion| {
                    assertion.starts_with(&format!("(and (= h{position} h{previous})"))
                })
                .unwrap_or_else(|| panic!("query has a history transition assertion: {script}"));
            let equality = format!("flag-eq-{position}");
            let equivalent = format!("flag-not-{position}");
            let negative = format!("negative-{position}");
            proof.push_str(&format!(
                "(assume transition-{position} {transition})\
                 (step {equality} (cl (= h{position} h{previous})) :rule and :premises (transition-{position}) :args (0))\
                 (step {equivalent} (cl h{previous} (not h{position})) :rule equiv2 :premises ({equality}))\
                 (step {negative} (cl (not h{position})) :rule resolution :premises ({equivalent} {}))",
                negative_flags.last().expect("initial flag is false")
            ));
            negative_flags.push(negative);
        }
        let mut resolution_premises = vec!["split".to_owned()];
        resolution_premises.extend(negative_flags);
        for position in positions {
            let equality = format!("(= s{position}.v.l s{position}.v.l)");
            assert!(
                !grounded || script.contains(&equality),
                "query contains {equality}"
            );
            let id = format!("value-{position}");
            proof.push_str(&format!("(step {id} (cl {equality}) :rule eq_reflexive)"));
            resolution_premises.push(id);
        }
        proof.push_str(&format!("(assume final {final_assertion})"));
        proof.push_str(&format!(
            "(step split (cl {}) :rule or :premises (final))",
            disjuncts.join(" ")
        ));
        proof.push_str(&format!(
            "(step empty (cl) :rule resolution :premises ({}))",
            resolution_premises.join(" ")
        ));
        proof.into_bytes()
    }

    fn split_or_terms(term: &str) -> Vec<String> {
        let Some(body) = term
            .strip_prefix("(or ")
            .and_then(|term| term.strip_suffix(')'))
        else {
            panic!("expected final assertion to be a disjunction: {term}");
        };
        let (mut terms, mut depth, mut start) = (Vec::new(), 0_i32, 0_usize);
        for (index, character) in body.char_indices() {
            match character {
                '(' => depth += 1,
                ')' => depth -= 1,
                ' ' if depth == 0 => {
                    terms.push(body[start..index].to_owned());
                    start = index + 1;
                }
                _ => {}
            }
        }
        terms.push(body[start..].to_owned());
        terms
    }

    /// FR-315-AC-63/69: `widen(n: Int[0, 70000])` is represented symbolically
    /// and independently reconstructed byte-for-byte from a checked model.
    #[ix_trace_rs::trace("TC-900", "FR-315-AC-1", "FR-315-AC-63", "FR-315-AC-69")]
    #[test]
    fn a_large_range_parameter_is_symbolic_and_independently_checked() {
        let temporal = "temporal Invariant using inf over (v: V::Vault) clock \"model-steps\" on origin { always holds(v.l = v.l) }";
        let world = World::build(
            &["v"],
            false,
            &format!("{FORALL_EXISTS}\n{temporal}"),
            &super::Build {
                wide: true,
                ..super::SECURE
            },
        );
        let clause = world.temporal_clause.as_ref().expect("the clause checks");
        let request = temporal_request(&world);
        let encode = |kind| {
            encode_smt_query(
                &world.subject(),
                SmtItem::Clause(clause),
                kind,
                &request.smt_encoding,
                &mut super::ctx(),
            )
            .expect("a translated large-range parameter is symbolic")
        };
        let base_query = encode(SmtQueryKind::InductionBase { depth: 1 });
        let step_query = encode(SmtQueryKind::InductionStep { depth: 1 });
        let step_text = String::from_utf8(step_query.clone()).expect("SMT-LIB is UTF-8");
        assert!(
            step_text.contains("(declare-const s0.a0.o1.p0 Int)"),
            "{step_text}"
        );
        assert!(step_text.contains("(<= s0.a0.o1.p0 70000)"), "{step_text}");
        assert!(
            !step_text.contains("(declare-const s0.a0.o0.p0 Int)"),
            "the finite Bit parameter stays enumerated: {step_text}"
        );
        let certificate = SmtProofCertificate::Inductive {
            format: ProofFormat::Alethe,
            base: RefutedQuery {
                proof: tautology_refutation(&base_query, &[0, 1]),
                query: base_query,
            },
            step: RefutedQuery {
                proof: tautology_refutation(&step_query, &[1]),
                query: step_query.clone(),
            },
        };
        let checked = check_smt_proof(
            &request,
            &SmtProofBasis::Inductive { depth: 1 },
            &certificate,
            &CertificateCheckLimits::default(),
            &mut super::ctx(),
        );
        assert!(
            matches!(checked, Ok(fsl_replay::SmtProofCheck::Verified)),
            "{checked:?}"
        );

        // A forged domain guard no longer matches the independently rebuilt
        // query, even though the producer-supplied proof bytes are unchanged.
        let mut forged = certificate.clone();
        let SmtProofCertificate::Inductive { step, .. } = &mut forged else {
            unreachable!();
        };
        let text = String::from_utf8(step.query.clone()).expect("SMT-LIB is UTF-8");
        assert!(text.contains("70000"), "the type bound is present: {text}");
        step.query = text.replace("70000", "69999").into_bytes();
        assert!(matches!(
            check_smt_proof(
                &request,
                &SmtProofBasis::Inductive { depth: 1 },
                &forged,
                &CertificateCheckLimits::default(),
                &mut super::ctx(),
            ),
            Err(rejection) if rejection.rule == CertificateRule::QueryMismatch
        ));

        // A refutation of the same vault without `widen` is a second forged
        // query; the checker must retain the operation from the checked model.
        let narrow = World::build(
            &["v"],
            false,
            &format!("{FORALL_EXISTS}\n{temporal}"),
            &super::Build {
                wide: false,
                ..super::SECURE
            },
        );
        let narrow_clause = narrow.temporal_clause.as_ref().expect("the clause checks");
        let narrow_query = |kind| {
            encode_smt_query(
                &narrow.subject(),
                SmtItem::Clause(narrow_clause),
                kind,
                &fsl_replay::SmtEncodingLimits::default(),
                &mut super::ctx(),
            )
            .expect("the vault without widen encodes")
        };
        let (base_query, step_query) = (
            narrow_query(SmtQueryKind::InductionBase { depth: 1 }),
            narrow_query(SmtQueryKind::InductionStep { depth: 1 }),
        );
        let narrow_certificate = SmtProofCertificate::Inductive {
            format: ProofFormat::Alethe,
            base: RefutedQuery {
                proof: tautology_refutation(&base_query, &[0, 1]),
                query: base_query,
            },
            step: RefutedQuery {
                proof: tautology_refutation(&step_query, &[1]),
                query: step_query,
            },
        };
        assert!(matches!(
            check_smt_proof(
                &request,
                &SmtProofBasis::Inductive { depth: 1 },
                &narrow_certificate,
                &CertificateCheckLimits::default(),
                &mut super::ctx(),
            ),
            Err(rejection) if rejection.rule == CertificateRule::QueryMismatch
        ));
    }

    /// FR-315-AC-70: terminality excludes every typed symbolic argument tuple.
    #[ix_trace_rs::trace("TC-900", "FR-315-AC-70")]
    #[test]
    fn wide_parameter_terminality_is_universal_and_independently_checked() {
        let temporal = "temporal Bounded using ep over (v: V::Vault) clock \"model-steps\" on origin { always[0,1] holds(v.l = v.l) }";
        fn encode<'a>(world: &'a World) -> (CertificateRequest<'a>, Vec<u8>) {
            let clause = world.temporal_clause.as_ref().expect("the clause checks");
            let request = temporal_request(world);
            let query = encode_smt_query(
                &world.subject(),
                SmtItem::Clause(clause),
                SmtQueryKind::Unrolling { depth: 1 },
                &request.smt_encoding,
                &mut super::ctx(),
            )
            .expect("wide parameter terminality encodes");
            (request, query)
        }
        let enabled = World::build(
            &["v"],
            false,
            &format!("{FORALL_EXISTS}\n{temporal}"),
            &super::Build {
                extra: "pre StepDisabled using v on V::Vault::step { false }\npre WidenAtLast using v on V::Vault::widen { n = 69999 }\n",
                wide: true,
                ..super::SECURE
            },
        );
        let (request, query) = encode(&enabled);
        let text = String::from_utf8(query.clone()).expect("SMT-LIB is UTF-8");
        assert!(
            text.contains("(forall ((u0.0.1.0 Int))"),
            "terminality binds the operation parameter: {text}"
        );
        assert!(
            text.contains("(not (= u0.0.1.0 69999))"),
            "the in-range enabled argument makes the state nonterminal: {text}"
        );
        assert!(
            text.contains("(and (= s0.a0.o1.p0 69999)") || text.contains("(= 69999 69999)"),
            "the in-range argument is admitted as an enabled transition: {text}"
        );

        let terminal = World::build(
            &["v"],
            false,
            &format!("{FORALL_EXISTS}\n{temporal}"),
            &super::Build {
                extra: "pre StepDisabled using v on V::Vault::step { false }\npre WidenDisabled using v on V::Vault::widen { false }\n",
                wide: true,
                ..super::SECURE
            },
        );
        let (request, query) = encode(&terminal);
        let text = String::from_utf8(query.clone()).expect("SMT-LIB is UTF-8");
        assert!(
            text.contains("(forall ((u0.0.1.0 Int)) (=> (and (<= 0 u0.0.1.0) (<= u0.0.1.0 70000)) (not false)))"),
            "a disabled operation is terminal for every argument: {text}"
        );
        assert!(
            !text.contains("(= s0.a0.o1.p0 69999)"),
            "the disabled wide operation has no enabled tuple: {text}"
        );
    }

    /// FR-314-AC-1: checked base and step refutations rebuild through FR-315
    /// and settle the inductive TP-1 temporal claim certified.
    #[trace("TC-893", "FR-314-AC-1", "TC-1199", "FR-127-AC-14")]
    #[test]
    fn an_inductive_temporal_smt_certificate_settles_certified() {
        let world = infinite_world();
        let request = temporal_request(&world);
        let clause = world.temporal_clause.as_ref().expect("fixture is a clause");
        let base_query = encode_smt_query(
            &world.subject(),
            SmtItem::Clause(clause),
            SmtQueryKind::InductionBase { depth: 1 },
            &request.smt_encoding,
            &mut super::ctx(),
        )
        .expect("default encoding admits the induction base");
        let step_query = encode_smt_query(
            &world.subject(),
            SmtItem::Clause(clause),
            SmtQueryKind::InductionStep { depth: 1 },
            &request.smt_encoding,
            &mut super::ctx(),
        )
        .expect("default encoding admits the induction step");
        let certificate = SmtProofCertificate::Inductive {
            format: ProofFormat::Alethe,
            base: RefutedQuery {
                proof: tautology_refutation(&base_query, &[0, 1]),
                query: base_query,
            },
            step: RefutedQuery {
                proof: tautology_refutation(&step_query, &[1]),
                query: step_query,
            },
        };
        assert!(matches!(
            check_smt_proof(
                &request,
                &SmtProofBasis::Inductive { depth: 1 },
                &certificate,
                &CertificateCheckLimits::default(),
                &mut super::ctx(),
            ),
            Ok(fsl_replay::SmtProofCheck::Verified)
        ));
        let settled = settle_smt_proof(
            &request,
            &SmtProofOutcome {
                basis: SmtProofBasis::Inductive { depth: 1 },
                certificate: Some(certificate),
            },
            &CertificateCheckLimits::default(),
            &mut super::settlement_output_owner(),
            &mut super::ctx(),
        )
        .expect("the fixture native construction succeeds");
        assert!(matches!(
            settled,
            TerminalValue::Proved {
                basis: ProofBasis::Inductive { depth: 1 },
                certification: fsl_replay::Certification::Certified,
            }
        ));

        let bounded_world = tp2_world();
        let bounded_request = tp2_request(&bounded_world);
        let bounded_clause = bounded_world
            .temporal_clause
            .as_ref()
            .expect("fixture is a clause");
        let bounded_query = encode_smt_query(
            &bounded_world.subject(),
            SmtItem::Clause(bounded_clause),
            SmtQueryKind::Unrolling { depth: 3 },
            &bounded_request.smt_encoding,
            &mut super::ctx(),
        )
        .expect("depth 3 reaches the TP-2 horizon");
        let bounded_certificate = SmtProofCertificate::BoundedComplete {
            format: ProofFormat::Alethe,
            unrolling: RefutedQuery {
                proof: bounded_always_refutation(&bounded_query, &[0, 1, 2, 3]),
                query: bounded_query,
            },
        };
        assert!(matches!(
            check_smt_proof(
                &bounded_request,
                &SmtProofBasis::BoundedComplete { depth: 3 },
                &bounded_certificate,
                &CertificateCheckLimits::default(),
                &mut super::ctx(),
            ),
            Ok(fsl_replay::SmtProofCheck::Verified)
        ));
        let bounded_settled = settle_smt_proof(
            &bounded_request,
            &SmtProofOutcome {
                basis: SmtProofBasis::BoundedComplete { depth: 3 },
                certificate: Some(bounded_certificate),
            },
            &CertificateCheckLimits::default(),
            &mut super::settlement_output_owner(),
            &mut super::ctx(),
        )
        .expect("the fixture native construction succeeds");
        assert!(matches!(
            bounded_settled,
            TerminalValue::Proved {
                basis: ProofBasis::BoundedComplete { depth: 3 },
                certification: fsl_replay::Certification::Certified,
            }
        ));
    }

    /// An uncertified inductive outcome is read against the item's form:
    /// FR-315 writes no induction query for a TP-2 `on origin` item, so the
    /// outcome proves nothing about it.
    #[trace("TC-774", "FR-289-AC-3")]
    #[test]
    fn an_uncertified_induction_of_an_item_with_no_induction_query_proves_nothing() {
        let world = tp2_world();
        let settled = settle_smt_proof(
            &tp2_request(&world),
            &SmtProofOutcome {
                basis: SmtProofBasis::Inductive { depth: 1 },
                certificate: None,
            },
            &CertificateCheckLimits::default(),
            &mut super::settlement_output_owner(),
            &mut super::ctx(),
        )
        .expect("the fixture native construction succeeds");
        assert!(
            !matches!(settled, TerminalValue::Proved { .. }),
            "{settled:?}"
        );
    }

    /// FR-315 writes no induction query for a guarded bounded `eventually`
    /// under `on each` either, so an uncertified outcome proves nothing.
    #[trace("TC-774", "FR-289-AC-3")]
    #[test]
    fn an_uncertified_induction_of_a_guarded_each_eventually_proves_nothing() {
        let temporal = "temporal Guarded using ep over (v: V::Vault) clock \"model-steps\" on each (a: V::Vault) when (a.l = a.l) { eventually[0,3] holds(v.l = v.l) }";
        let world = World::new(&["v"], false, &format!("{FORALL_EXISTS}\n{temporal}"));
        let settled = settle_smt_proof(
            &tp2_request(&world),
            &SmtProofOutcome {
                basis: SmtProofBasis::Inductive { depth: 1 },
                certificate: None,
            },
            &CertificateCheckLimits::default(),
            &mut super::settlement_output_owner(),
            &mut super::ctx(),
        )
        .expect("the fixture native construction succeeds");
        assert!(
            !matches!(settled, TerminalValue::Proved { .. }),
            "{settled:?}"
        );
    }

    /// FR-290-AC-16: the SMT settlement of an accepted bounded certificate,
    /// the same proof without it, an independently replayed input counterexample and an
    /// inconclusive cvc5 run, each beside every cross-check verdict and
    /// beside none, serializes as the cross-check table states and reads back.
    #[trace("TC-774", "FR-290-AC-16", "FR-289-AC-3")]
    #[test]
    fn an_smt_result_settles_beside_its_cross_check_by_the_table() -> Result<(), ReplayRefusal> {
        let world = tp2_world();
        let request = tp2_request(&world);
        let index = RequestIndex::new(0);
        let proved = |certificate| {
            let settlement = settle_smt_proof_with_evidence(
                &request,
                &SmtProofOutcome {
                    basis: SmtProofBasis::BoundedComplete { depth: 3 },
                    certificate,
                },
                None,
                &CertificateCheckLimits::default(),
                &mut super::settlement_output_owner(),
                &mut super::ctx(),
            )
            .expect("the fixture native construction succeeds");
            TerminalRecord::from_smt_settlement(index, BackendId::new("cvc5"), settlement)
                .expect("no cross-check handed")
        };
        let certified = || {
            let clause = world.temporal_clause.as_ref().expect("fixture is a clause");
            let query = encode_smt_query(
                &world.subject(),
                SmtItem::Clause(clause),
                SmtQueryKind::Unrolling { depth: 3 },
                &request.smt_encoding,
                &mut super::ctx(),
            )
            .expect("depth 3 reaches the TP-2 horizon");
            let certificate = SmtProofCertificate::BoundedComplete {
                format: ProofFormat::Alethe,
                unrolling: RefutedQuery {
                    proof: bounded_always_refutation(&query, &[0, 1, 2, 3]),
                    query,
                },
            };
            proved(Some(certificate))
        };
        let uncertified = || proved(None);
        let refuted = || {
            const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
                profile v = \"filament.value.complete/v1\";\n\
                function p using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";
            let mut wire = crate::input_replay_fixture::request_with_value(
                SOURCE,
                "p",
                fsl_replay::WitnessValue::Integer(7),
            );
            wire.backend = "cvc5".to_owned();
            crate::input_replay_fixture::settle_plugin_request(
                wire,
                index,
                BackendId::new("cvc5"),
                fsl_replay::ReplayLimits::default(),
            )
        };
        let undecided = || {
            TerminalRecord::inconclusive(
                index,
                BackendId::new("cvc5"),
                InconclusiveCause::SolverInconclusive {
                    trace: None,
                    replay: None,
                },
            )
        };

        let ran = |verdict| {
            CrossCheckRun::Ran(CrossCheck {
                tool: "z3".to_owned(),
                verdict,
            })
        };
        let z3_proved = || ran(CrossCheckVerdict::Proved);
        let z3_refuted = || ran(CrossCheckVerdict::Refuted);
        let z3_inconclusive = || ran(CrossCheckVerdict::Inconclusive);
        let absent = || CrossCheckRun::Absent {
            tool: "z3".to_owned(),
        };
        // The members of the outcome item the table speaks of.
        let proof = |certification: &str, cross_check: &str| {
            json!({
                "result": "proved",
                "basis": {"type": "bounded-complete", "depth": 3},
                "certification": certification,
                "cross_check": {"tool": "z3", "verdict": cross_check},
                "cause": null,
            })
        };
        let unchecked_proof = |certification: &str| {
            json!({
                "result": "proved",
                "basis": {"type": "bounded-complete", "depth": 3},
                "certification": certification,
                "warnings": [{"code": "cross-check-absent", "tool": "z3"}],
                "cause": null,
            })
        };
        let disagreement = |primary: &str, cross_check: &str| {
            json!({
                "result": "inconclusive",
                "cause": {
                    "kind": "cross-check-disagreement",
                    "tool": "z3",
                    "primary": primary,
                    "cross_check": cross_check,
                },
            })
        };
        let refutation = json!({"result": "refuted", "cause": null});
        let unchecked_refutation = json!({
            "result": "refuted",
            "warnings": [{"code": "cross-check-absent", "tool": "z3"}],
            "cause": null,
        });
        let solver_inconclusive = json!({
            "result": "inconclusive",
            "cause": {"kind": "solver-inconclusive"},
        });
        let unchecked_solver_inconclusive = json!({
            "result": "inconclusive",
            "warnings": [{"code": "cross-check-absent", "tool": "z3"}],
            "cause": {"kind": "solver-inconclusive"},
        });

        let table = [
            (certified(), z3_proved(), proof("certified", "proved")),
            (certified(), z3_refuted(), proof("certified", "refuted")),
            (
                certified(),
                z3_inconclusive(),
                proof("certified", "inconclusive"),
            ),
            (certified(), absent(), unchecked_proof("certified")),
            (uncertified(), z3_proved(), proof("uncertified", "proved")),
            (
                uncertified(),
                z3_refuted(),
                disagreement("proved", "refuted"),
            ),
            (
                uncertified(),
                z3_inconclusive(),
                disagreement("proved", "inconclusive"),
            ),
            (uncertified(), absent(), unchecked_proof("uncertified")),
            (refuted()?, z3_proved(), disagreement("refuted", "proved")),
            (refuted()?, z3_refuted(), refutation),
            (
                refuted()?,
                z3_inconclusive(),
                disagreement("refuted", "inconclusive"),
            ),
            (refuted()?, absent(), unchecked_refutation),
            (
                undecided(),
                z3_proved(),
                disagreement("inconclusive", "proved"),
            ),
            (
                undecided(),
                z3_refuted(),
                disagreement("inconclusive", "refuted"),
            ),
            (undecided(), z3_inconclusive(), solver_inconclusive),
            (undecided(), absent(), unchecked_solver_inconclusive),
        ];
        let published = |path: &str| -> Json {
            let bytes = crate::published_fspec::file(path);
            serde_json::from_slice(bytes).expect("the schema is JSON")
        };
        let schema = published("proposals/backend-provider-v1/schema.json");
        let validator = |reference: &str| {
            jsonschema::JSONSchema::options()
                .with_draft(jsonschema::Draft::Draft202012)
                .with_document(
                    "urn:filament:checked-package:v2".to_owned(),
                    published("proposals/checked-package-v2/schema.json"),
                )
                .compile(&json!({
                    "$schema": schema["$schema"],
                    "$defs": schema["$defs"],
                    "$ref": reference,
                }))
                .expect("the schema compiles")
        };
        let check_schema = validator("#/$defs/Result/properties/cross_check");
        let warning_schema = validator("#/$defs/Warning");
        let cause_schema = validator("#/$defs/InconclusiveCause");

        for (row, (primary, run, mut expected)) in table.into_iter().enumerate() {
            let mut settled = primary
                .with_cross_check(run)
                .expect("the table has a row for the pair");
            assert_eq!(settled.backend(), Some(&BackendId::new("cvc5")), "{row}");
            assert_eq!(
                settled.replay_result().is_some(),
                expected["result"] == "refuted",
                "row {row}"
            );
            let item = serde_json::to_value(OutcomeItem::from_terminal(&mut settled))
                .expect("the item serializes");
            let expected_warnings = expected
                .as_object_mut()
                .expect("the expected item is an object")
                .remove("warnings");
            assert_eq!(
                item["accounting"].get("warnings"),
                expected_warnings.as_ref(),
                "row {row}"
            );
            assert!(
                item.get("warnings").is_none(),
                "warnings belong to accounting"
            );
            let members: serde_json::Map<String, Json> = [
                "result",
                "basis",
                "certification",
                "cross_check",
                "warnings",
                "cause",
            ]
            .into_iter()
            .filter_map(|name| Some((name.to_owned(), item.get(name)?.clone())))
            .collect();
            assert_eq!(Json::Object(members), expected, "row {row}");

            let read_check = item.get("cross_check").map(|check| {
                assert!(check_schema.is_valid(check), "row {row}: {check}");
                serde_json::from_value::<CrossCheck>(check.clone()).expect("cross_check reads")
            });
            assert_eq!(read_check.as_ref(), settled.cross_check(), "row {row}");
            let read_warnings =
                item["accounting"]
                    .get("warnings")
                    .map_or_else(Vec::new, |warnings| {
                        for warning in warnings.as_array().expect("warnings is an array") {
                            assert!(warning_schema.is_valid(warning), "row {row}: {warning}");
                        }
                        serde_json::from_value::<Vec<RecordedWarning>>(warnings.clone())
                            .expect("warnings read")
                    });
            match (read_warnings.as_slice(), settled.cross_check_warning()) {
                ([], None) => {}
                (
                    [fsl_replay::RecordedWarning::CrossCheckAbsent { tool: wire_tool }],
                    Some(fsl_replay::RecordedWarning::CrossCheckAbsent { tool: native_tool }),
                ) => assert_eq!(wire_tool, &native_tool, "row {row}"),
                (wire, native) => panic!("row {row}: warnings {wire:?} != {native:?}"),
            }
            // FSpec FR-331's provider entry tags a cause `type`, FR-286 `kind`.
            if let Some(mut cause) = item["cause"].as_object().cloned() {
                let kind = cause.remove("kind").expect("a cause has a kind");
                cause.insert("type".to_owned(), kind);
                let cause = Json::Object(cause);
                assert!(cause_schema.is_valid(&cause), "row {row}: {cause}");
            }
            let settled_disagreement = match settled.value() {
                TerminalValue::Inconclusive(
                    cause @ InconclusiveCause::CrossCheckDisagreement { .. },
                ) => Some(cause),
                _ => None,
            };
            let wire_disagreement =
                InconclusiveCause::read_cross_check_disagreement(&item["cause"]);
            match (wire_disagreement.as_ref(), settled_disagreement) {
                (None, None) => {}
                (
                    Some(InconclusiveCause::CrossCheckDisagreement {
                        tool: wire_tool,
                        primary: wire_primary,
                        cross_check: wire_cross_check,
                    }),
                    Some(InconclusiveCause::CrossCheckDisagreement {
                        tool: native_tool,
                        primary: native_primary,
                        cross_check: native_cross_check,
                    }),
                ) => {
                    assert_eq!(wire_tool, native_tool, "row {row}");
                    assert_eq!(wire_primary, native_primary, "row {row}");
                    assert_eq!(wire_cross_check, native_cross_check, "row {row}");
                }
                (wire, native) => panic!("row {row}: cause {wire:?} != {native:?}"),
            }
        }
        Ok(())
    }

    /// FR-290-AC-16, through the production route: the SMT handoff
    /// (`settle_smt_proof_with_evidence`, given CG's cross-check run beside
    /// cvc5's outcome) settles the terminal record, and the record's outcome
    /// item shows the cross-check, with no hand-called `with_cross_check`.
    /// Expected values are the AC's: certified beside Z3 `Proved` is `proved`,
    /// `certified`, `cross_check` `{z3, proved}`; certified beside Z3
    /// `Refuted` keeps `proved`, `certified`, verdict `refuted`; uncertified
    /// beside Z3 `Refuted` is `inconclusive`, `CrossCheckDisagreement
    /// {z3, primary: Proved, cross_check: Refuted}`; no cross-check ran keeps
    /// the `cross-check-absent{z3}` warning and no `cross_check`.
    #[trace("TC-774", "FR-290-AC-16")]
    #[test]
    fn the_smt_handoff_settles_its_cross_check_into_the_terminal_record() {
        let world = tp2_world();
        let request = tp2_request(&world);
        let clause = world.temporal_clause.as_ref().expect("fixture is a clause");
        let query = encode_smt_query(
            &world.subject(),
            SmtItem::Clause(clause),
            SmtQueryKind::Unrolling { depth: 3 },
            &request.smt_encoding,
            &mut super::ctx(),
        )
        .expect("depth 3 reaches the TP-2 horizon");
        let certificate = SmtProofCertificate::BoundedComplete {
            format: ProofFormat::Alethe,
            unrolling: RefutedQuery {
                proof: bounded_always_refutation(&query, &[0, 1, 2, 3]),
                query,
            },
        };
        let z3 = |verdict| {
            Some(CrossCheckRun::Ran(CrossCheck {
                tool: "z3".to_owned(),
                verdict,
            }))
        };
        let item = |certificate, cross_check| {
            let settlement = settle_smt_proof_with_evidence(
                &request,
                &SmtProofOutcome {
                    basis: SmtProofBasis::BoundedComplete { depth: 3 },
                    certificate,
                },
                cross_check,
                &CertificateCheckLimits::default(),
                &mut super::settlement_output_owner(),
                &mut super::ctx(),
            )
            .expect("the fixture native construction succeeds");
            let mut record = TerminalRecord::from_smt_settlement(
                RequestIndex::new(0),
                BackendId::new("cvc5"),
                settlement,
            )
            .expect("the table has a row for the pair");
            serde_json::to_value(OutcomeItem::from_terminal(&mut record)).expect("item serializes")
        };
        let proved = |certification: &str, verdict: &str| {
            json!({"result": "proved", "certification": certification,
                "cross_check": {"tool": "z3", "verdict": verdict}})
        };
        let members = |item: &Json, names: &[&str]| {
            Json::Object(
                names
                    .iter()
                    .filter_map(|name| Some(((*name).to_owned(), item.get(*name)?.clone())))
                    .collect(),
            )
        };
        let proof = ["result", "certification", "cross_check"];

        let certified = item(Some(certificate.clone()), z3(CrossCheckVerdict::Proved));
        assert_eq!(members(&certified, &proof), proved("certified", "proved"));
        let certified = item(Some(certificate.clone()), z3(CrossCheckVerdict::Refuted));
        assert_eq!(members(&certified, &proof), proved("certified", "refuted"));

        // Certified stands beside Inconclusive; uncertified stands beside the
        // verdict equal to its primary result, Proved.
        let certified = item(
            Some(certificate.clone()),
            z3(CrossCheckVerdict::Inconclusive),
        );
        assert_eq!(
            members(&certified, &proof),
            proved("certified", "inconclusive")
        );
        let uncertified = item(None, z3(CrossCheckVerdict::Proved));
        assert_eq!(
            members(&uncertified, &proof),
            proved("uncertified", "proved")
        );

        let disagreeing = item(None, z3(CrossCheckVerdict::Refuted));
        assert_eq!(
            members(&disagreeing, &["result", "cause"]),
            json!({"result": "inconclusive", "cause": {
                "kind": "cross-check-disagreement", "tool": "z3",
                "primary": "proved", "cross_check": "refuted"}})
        );

        let unchecked = item(
            Some(certificate.clone()),
            Some(CrossCheckRun::Absent {
                tool: "z3".to_owned(),
            }),
        );
        assert_eq!(
            members(&unchecked, &["result", "certification", "accounting"]),
            json!({"result": "proved", "certification": "certified",
                "accounting": {"request_index": 0, "settled_by": "result",
                    "warnings": [{"code": "cross-check-absent", "tool": "z3"}]}})
        );
        assert!(unchecked.get("cross_check").is_none());

        // A run the table refuses surfaces, with the settlement unchanged in
        // the refusal, for the absent warning as for a verdict.
        for run in [
            CrossCheckRun::Absent {
                tool: String::new(),
            },
            CrossCheckRun::Ran(CrossCheck {
                tool: String::new(),
                verdict: CrossCheckVerdict::Proved,
            }),
        ] {
            let settlement = || {
                settle_smt_proof_with_evidence(
                    &request,
                    &SmtProofOutcome {
                        basis: SmtProofBasis::BoundedComplete { depth: 3 },
                        certificate: Some(certificate.clone()),
                    },
                    Some(run.clone()),
                    &CertificateCheckLimits::default(),
                    &mut super::settlement_output_owner(),
                    &mut super::ctx(),
                )
                .expect("the fixture native construction succeeds")
            };
            let original = settlement();
            let TerminalValue::Proved {
                basis,
                certification,
            } = original.value()
            else {
                panic!("the fixture proof must be certified before cross-check settlement");
            };
            let expected_basis = fsl_replay::ProofBasis::BoundedComplete { depth: 3 };
            assert_eq!(basis, &expected_basis);
            let expected_certification = *certification;
            let refused = TerminalRecord::from_smt_settlement(
                RequestIndex::new(0),
                BackendId::new("cvc5"),
                original,
            )
            .expect_err("an unnamed tool is refused, not dropped");
            assert_eq!(refused.refusal, CrossCheckRefusal::EmptyTool);
            let TerminalValue::Proved {
                basis,
                certification,
            } = refused.record.value()
            else {
                panic!("the refusal must retain the original proof settlement");
            };
            assert_eq!(basis, &expected_basis);
            assert_eq!(*certification, expected_certification);
            let refused = TerminalRecord::proved_by_smt_proof(
                RequestIndex::new(0),
                BackendId::new("cvc5"),
                settlement(),
            )
            .expect_err("the proof-only entry must return the same cross-check refusal");
            assert_eq!(refused.refusal, CrossCheckRefusal::EmptyTool);
            assert_eq!(
                refused.record.value().proof_view(),
                Some((&expected_basis, expected_certification)),
            );
        }

        // Nothing handed: the settlement stands as it was.
        let bare = item(Some(certificate), None);
        assert!(bare.get("cross_check").is_none() && bare.get("warnings").is_none());
    }

    /// FR-290-AC-16, FSpec FR-349-AC-8: a cvc5 `incomplete`, `failed` (a
    /// failed tool run included), `unsupported` or `declined` result, and an
    /// `inconclusive` the core settled on its own account (`replay-parity`),
    /// keep their settlement beside each Z3 verdict, with no `cross_check`
    /// and no refusal.
    #[trace("TC-774", "FR-290-AC-16")]
    #[test]
    fn other_cvc5_results_and_replay_parity_keep_their_settlement_beside_any_z3_verdict() {
        use filament_semantic_value::catalog::Category;
        use fsl_replay::{
            DeclineCode, DisagreementCause, IncompleteCause, ProofRefusalCause,
            ReplayResultVerdict, ToolFailure, UnavailabilityCause,
        };
        let index = RequestIndex::new(0);
        let backend = || BackendId::new("cvc5");
        let records = || {
            [
                (
                    "incomplete",
                    TerminalRecord::incomplete(
                        index,
                        backend(),
                        IncompleteCause::Stopped {
                            stop: Box::new(fsl_foundation::stop_record::StopRecord {
                                cause: fsl_foundation::stop_record::StopCause::Deadline,
                                setting: None,
                                bound: None,
                                needed: None,
                                location: None,
                                call_stack: Vec::new(),
                                position: None,
                                steps: None,
                            }),
                        },
                    ),
                ),
                ("failed", TerminalRecord::failed(index, backend())),
                (
                    "failed tool run",
                    TerminalRecord::tool_failed(index, backend(), ToolFailure::Crash),
                ),
                (
                    "unsupported",
                    TerminalRecord::unsupported(
                        index,
                        backend(),
                        UnavailabilityCause::SolverAbsent,
                    ),
                ),
                (
                    "declined",
                    TerminalRecord::declined(
                        index,
                        backend(),
                        ProofRefusalCause::Refused,
                        DeclineCode::Fsl(fsl_replay::Code::InvalidRequest),
                    ),
                ),
                (
                    "replay-parity",
                    TerminalRecord::inconclusive(
                        index,
                        backend(),
                        InconclusiveCause::ReplayParity(DisagreementCause::NoValue {
                            proved: ReplayResultVerdict::from_category(Category::Violation),
                            replayed: ReplayResultVerdict::from_category(Category::Inconclusive),
                        }),
                    ),
                ),
            ]
        };
        for verdict in [
            CrossCheckVerdict::Proved,
            CrossCheckVerdict::Refuted,
            CrossCheckVerdict::Inconclusive,
        ] {
            for (name, mut record) in records() {
                let expected_item = serde_json::to_value(OutcomeItem::from_terminal(&mut record))
                    .expect("the item serializes");
                let mut settled = record
                    .with_cross_check(CrossCheckRun::Ran(CrossCheck {
                        tool: "z3".to_owned(),
                        verdict,
                    }))
                    .unwrap_or_else(|e| panic!("{name} beside Z3 {verdict:?}: {:?}", e.refusal));
                assert_eq!(settled.request_index(), index);
                assert_eq!(settled.backend(), Some(&backend()));
                assert!(settled.cross_check().is_none());
                assert!(settled.warnings().next().is_none());
                assert!(settled.replay_result().is_none());
                match (name, settled.value()) {
                    (
                        "incomplete",
                        TerminalValue::Incomplete(IncompleteCause::Stopped { stop }),
                    ) => {
                        assert_eq!(stop.cause, fsl_foundation::stop_record::StopCause::Deadline);
                    }
                    ("failed", TerminalValue::Failed)
                    | ("failed tool run", TerminalValue::ToolFailed(ToolFailure::Crash))
                    | (
                        "unsupported",
                        TerminalValue::Unsupported(UnavailabilityCause::SolverAbsent),
                    )
                    | (
                        "declined",
                        TerminalValue::Declined {
                            cause: ProofRefusalCause::Refused,
                            code: DeclineCode::Fsl(fsl_replay::Code::InvalidRequest),
                        },
                    ) => {}
                    (
                        "replay-parity",
                        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
                            DisagreementCause::NoValue { proved, replayed },
                        )),
                    ) => {
                        assert_eq!(
                            *proved,
                            ReplayResultVerdict::from_category(Category::Violation)
                        );
                        assert_eq!(
                            *replayed,
                            ReplayResultVerdict::from_category(Category::Inconclusive)
                        );
                    }
                    _ => panic!("{name} changed beside {verdict:?}: {:?}", settled.value()),
                }
                // FR-286 round trip: the serialized item is the record's own
                // and carries no `cross_check` member.
                let item = serde_json::to_value(OutcomeItem::from_terminal(&mut settled))
                    .expect("the item serializes");
                assert_eq!(item, expected_item, "{name} beside {verdict:?}");
                assert!(
                    item.get("cross_check").is_none(),
                    "{name} beside {verdict:?}"
                );
            }
        }
    }

    /// A report the cross-check table cannot settle, and a serialized member
    /// outside FSpec FR-331's spelling, are refused.
    #[trace("TC-774")]
    #[test]
    fn an_unsettleable_cross_check_and_a_malformed_member_are_refused() {
        let index = RequestIndex::new(0);
        let z3 = |tool: &str| {
            CrossCheckRun::Ran(CrossCheck {
                tool: tool.to_owned(),
                verdict: CrossCheckVerdict::Proved,
            })
        };
        let tested = TerminalRecord::tested(index, BackendId::new("cvc5"));
        assert!(matches!(
            TerminalRecord::tested(index, BackendId::new("cvc5"))
                .with_cross_check(z3("z3"))
                .map_err(|e| e.refusal),
            Err(CrossCheckRefusal::NoTableRow)
        ));
        assert!(matches!(
            TerminalRecord::tested(index, BackendId::new("cvc5"))
                .with_cross_check(z3(""))
                .map_err(|e| e.refusal),
            Err(CrossCheckRefusal::EmptyTool)
        ));
        assert!(matches!(
            TerminalRecord::tested(index, BackendId::new("cvc5"))
                .with_cross_check(CrossCheckRun::Absent {
                    tool: String::new()
                })
                .map_err(|e| e.refusal),
            Err(CrossCheckRefusal::EmptyTool)
        ));
        let checks_proof = TerminalRecord::proved(index, BackendId::new("kani"), 1);
        assert!(matches!(
            TerminalRecord::proved(index, BackendId::new("kani"), 1)
                .with_cross_check(z3("z3"))
                .map_err(|e| e.refusal),
            Err(CrossCheckRefusal::NotAnSmtProof)
        ));
        // FR-290-AC-16, FSpec FR-331: a refused cross-check keeps the item's
        // one terminal record, unchanged.
        let refused = TerminalRecord::proved(index, BackendId::new("kani"), 1)
            .with_cross_check(z3("z3"))
            .expect_err("a proof FR-331 gives no cross_check refuses one");
        assert_eq!(refused.record.request_index(), checks_proof.request_index());
        assert_eq!(refused.record.backend(), checks_proof.backend());
        assert!(matches!(
            refused.record.value(),
            TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 1 },
                certification: fsl_replay::Certification::Certified,
            }
        ));
        let refused = TerminalRecord::tested(index, BackendId::new("cvc5"))
            .with_cross_check(z3("z3"))
            .expect_err("no table row");
        assert_eq!(refused.record.request_index(), tested.request_index());
        assert_eq!(refused.record.backend(), tested.backend());
        assert!(matches!(refused.record.value(), TerminalValue::Tested));

        for cause in [
            json!({"kind": "solver-inconclusive", "tool": "z3", "primary": "proved", "cross_check": "refuted"}),
            json!({"kind": "cross-check-disagreement", "tool": "", "primary": "proved", "cross_check": "refuted"}),
            json!({"kind": "cross-check-disagreement", "tool": "z3", "primary": "unknown", "cross_check": "refuted"}),
            json!({"kind": "cross-check-disagreement", "tool": "z3", "primary": "proved"}),
            json!({"kind": "cross-check-disagreement", "tool": "z3", "primary": "proved", "cross_check": "refuted", "extra": 1}),
        ] {
            assert!(
                InconclusiveCause::read_cross_check_disagreement(&cause).is_none(),
                "{cause}"
            );
        }
        for check in [
            json!({"tool": "", "verdict": "proved"}),
            json!({"tool": "z3", "verdict": "Proved"}),
            json!({"tool": "z3", "verdict": "proved", "extra": 1}),
        ] {
            assert!(
                serde_json::from_value::<CrossCheck>(check.clone()).is_err(),
                "{check}"
            );
        }
        for warning in [
            json!({"code": "cross-check-absent", "tool": ""}),
            json!({"code": "cross-check-missing", "tool": "z3"}),
            json!({"code": "cross-check-absent", "tool": "z3", "extra": 1}),
        ] {
            assert!(
                serde_json::from_value::<RecordedWarning>(warning.clone()).is_err(),
                "{warning}"
            );
        }
    }

    /// FR-127-AC-14: absence of an SMT certificate performs no checker work
    /// and remains an uncertified proof, even with zero checker budgets.
    #[trace("TC-1199", "FR-127-AC-14")]
    #[test]
    fn temporal_smt_without_certificate_is_uncertified_without_checking() {
        let world = tp2_world();
        let request = tp2_request(&world);
        let limits = CertificateCheckLimits {
            max_certificate_bytes: 0,
            max_certificate_edges: 0,
            ..CertificateCheckLimits::default()
        };
        assert!(matches!(
            settle_smt_proof(
                &request,
                &SmtProofOutcome {
                    basis: SmtProofBasis::BoundedComplete { depth: 3 },
                    certificate: None,
                },
                &limits,
                &mut super::settlement_output_owner(),
                &mut super::ctx(),
            )
            .expect("the fixture native construction succeeds"),
            TerminalValue::Proved {
                basis: ProofBasis::BoundedComplete { depth: 3 },
                certification: fsl_replay::Certification::Uncertified,
            }
        ));
    }

    /// FR-127-AC-15: bounded basis horizons are checked before certificate
    /// work, including when no certificate was returned.
    #[trace("TC-1201", "FR-127-AC-15")]
    #[test]
    fn temporal_smt_bounded_basis_rejects_an_inadequate_shape_before_checking() {
        let nested = "temporal Bounded using ep over (v: V::Vault) clock \"model-steps\" on origin { always[0,3] eventually[0,1] holds(v.l = v.l) }";
        let horizon_world = World::new(&["v"], false, &format!("{FORALL_EXISTS}\n{nested}"));
        let horizon_request = tp2_request(&horizon_world);
        let overlaid_limits = CertificateCheckLimits {
            max_certificate_bytes: 0,
            max_certificate_edges: 0,
            ..CertificateCheckLimits::default()
        };
        for certificate in [
            None,
            Some(SmtProofCertificate::BoundedComplete {
                format: ProofFormat::Alethe,
                unrolling: RefutedQuery {
                    query: vec![],
                    proof: vec![],
                },
            }),
        ] {
            assert!(matches!(
                settle_smt_proof(
                    &horizon_request,
                    &SmtProofOutcome {
                        basis: SmtProofBasis::BoundedComplete { depth: 0 },
                        certificate,
                    },
                    &overlaid_limits,
                    &mut super::settlement_output_owner(),
                    &mut super::ctx(),
                )
                .expect("the fixture native construction succeeds"),
                TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::CertificateRejected {
                    rule: CertificateRule::ShapeMismatch,
                    at,
                }) if matches!(at.as_locus(), CertificateLocus::Query {
                    part: fsl_replay::QueryPart::Unrolling,
                })
            ));
        }

        let invariant_world = infinite_world();
        let invariant_request = temporal_request(&invariant_world);
        assert!(matches!(
            settle_smt_proof(
                &invariant_request,
                &SmtProofOutcome {
                    basis: SmtProofBasis::BoundedComplete { depth: 3 },
                    certificate: None,
                },
                &overlaid_limits,
                &mut super::settlement_output_owner(),
                &mut super::ctx(),
            )
            .expect("the fixture native construction succeeds"),
            TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::CertificateRejected {
                rule: CertificateRule::ShapeMismatch,
                at,
            }) if matches!(at.as_locus(), CertificateLocus::Query {
                part: fsl_replay::QueryPart::Unrolling,
            })
        ));

        let complete_world = tp2_world();
        let complete_request = tp2_request(&complete_world);
        assert!(matches!(
            settle_smt_proof(
                &complete_request,
                &SmtProofOutcome {
                    basis: SmtProofBasis::BoundedComplete { depth: 3 },
                    certificate: None,
                },
                &overlaid_limits,
                &mut super::settlement_output_owner(),
                &mut super::ctx(),
            )
            .expect("the fixture native construction succeeds"),
            TerminalValue::Proved {
                basis: ProofBasis::BoundedComplete { depth: 3 },
                certification: fsl_replay::Certification::Uncertified,
            }
        ));
    }

    /// FR-314-AC-8: bounded-complete evidence below the TP-2 horizon is
    /// rejected before the carried query or proof is inspected.
    #[trace("TC-893", "FR-314-AC-8", "TC-1201", "FR-127-AC-15")]
    #[test]
    fn bounded_smt_certificate_must_reach_the_tp2_horizon() {
        let world = tp2_world();
        let request = tp2_request(&world);
        let certificate = SmtProofCertificate::BoundedComplete {
            format: ProofFormat::Alethe,
            unrolling: RefutedQuery {
                query: vec![],
                proof: vec![],
            },
        };
        assert!(matches!(
            check_smt_proof(
                &request,
                &SmtProofBasis::BoundedComplete { depth: 2 },
                &certificate,
                &CertificateCheckLimits::default(),
                &mut super::ctx(),
            ),
            Err(fsl_replay::CertificateRejection {
                rule: CertificateRule::ShapeMismatch,
                at: CertificateLocus::Query {
                    part: fsl_replay::QueryPart::Unrolling
                },
            })
        ));
    }

    /// FR-314-AC-6: a carried temporal query is compared with FR-315's
    /// canonical query and reports the exact rejected locus.
    #[trace("TC-1199", "FR-314-AC-6", "TC-1199", "FR-127-AC-14")]
    #[test]
    fn temporal_smt_certificate_rejects_a_query_mismatch() {
        let world = tp2_world();
        let request = tp2_request(&world);
        let certificate = SmtProofCertificate::BoundedComplete {
            format: ProofFormat::Alethe,
            unrolling: RefutedQuery {
                query: b"(check-sat)\\n".to_vec(),
                proof: vec![],
            },
        };
        assert!(matches!(
            check_smt_proof(
                &request,
                &SmtProofBasis::BoundedComplete { depth: 3 },
                &certificate,
                &CertificateCheckLimits::default(),
                &mut super::ctx(),
            ),
            Err(fsl_replay::CertificateRejection {
                rule: CertificateRule::QueryMismatch,
                at: CertificateLocus::Query {
                    part: fsl_replay::QueryPart::Unrolling
                },
            })
        ));
    }

    /// FR-314-AC-5: the rebuilt query bytes are charged against the
    /// certificate-check budget before query comparison or proof reading.
    #[trace("TC-1165", "FR-314-AC-5", "TC-1199", "FR-127-AC-14")]
    #[test]
    fn temporal_smt_certificate_stops_at_the_query_byte_limit() {
        let world = tp2_world();
        let request = tp2_request(&world);
        let certificate = SmtProofCertificate::BoundedComplete {
            format: ProofFormat::Alethe,
            unrolling: RefutedQuery {
                query: vec![],
                proof: vec![],
            },
        };
        let limits = CertificateCheckLimits {
            max_certificate_bytes: 1,
            ..CertificateCheckLimits::default()
        };
        assert!(matches!(
            check_smt_proof(
                &request,
                &SmtProofBasis::BoundedComplete { depth: 3 },
                &certificate,
                &limits,
                &mut super::ctx(),
            ),
            Ok(fsl_replay::SmtProofCheck::Stopped(
                fsl_replay::IncompleteCause::Stopped { stop }
            )) if stop.setting == Some(fsl_replay::ModelCheckLimit::CertificateMaxBytes.setting()) && stop.bound == Some(1)
        ));
        let outcome = SmtProofOutcome {
            basis: SmtProofBasis::BoundedComplete { depth: 3 },
            certificate: Some(certificate),
        };
        assert!(matches!(
            settle_smt_proof(
                &request,
                &outcome,
                &limits,
                &mut super::settlement_output_owner(),
                &mut super::ctx(),
            )
            .expect("the fixture native construction succeeds"),
            TerminalValue::Incomplete(fsl_replay::IncompleteCause::Stopped { stop }) if stop.setting == Some(fsl_replay::ModelCheckLimit::CertificateMaxBytes.setting()) && stop.bound == Some(1)
        ));
        let settlement = settle_smt_proof_with_evidence(
            &request,
            &outcome,
            None,
            &limits,
            &mut super::settlement_output_owner(),
            &mut super::ctx(),
        )
        .expect("the bounded check yields an incomplete settlement");
        let refusal = TerminalRecord::proved_by_smt_proof(
            RequestIndex::new(0),
            BackendId::new("cvc5"),
            settlement,
        )
        .expect_err("the proof-only entry must retain the stopped check");
        assert_eq!(refusal.refusal, CrossCheckRefusal::NotAnSmtProof);
        assert!(matches!(
            refusal.record.value().incomplete_cause(),
            Some(fsl_replay::IncompleteCause::Stopped { stop }) if stop.setting == Some(fsl_replay::ModelCheckLimit::CertificateMaxBytes.setting()) && stop.bound == Some(1)
        ));
    }

    /// FR-314-AC-7: the request's recorded encoding limits determine the
    /// rebuilt query; a query encoded under different limits is rejected.
    #[trace("TC-1250", "FR-314-AC-7")]
    #[test]
    fn temporal_smt_certificate_rebuilds_with_recorded_encoding_limits() {
        let world = tp2_world();
        let mut request = tp2_request(&world);
        let clause = world.temporal_clause.as_ref().expect("fixture is a clause");
        let query = encode_smt_query(
            &world.subject(),
            SmtItem::Clause(clause),
            SmtQueryKind::Unrolling { depth: 3 },
            &request.smt_encoding,
            &mut super::ctx(),
        )
        .expect("default encoding admits the query");
        request.smt_encoding.max_constants = 0;
        let certificate = SmtProofCertificate::BoundedComplete {
            format: ProofFormat::Alethe,
            unrolling: RefutedQuery {
                query,
                proof: vec![],
            },
        };
        assert!(matches!(
            check_smt_proof(
                &request,
                &SmtProofBasis::BoundedComplete { depth: 3 },
                &certificate,
                &CertificateCheckLimits::default(),
                &mut super::ctx(),
            ),
            Err(fsl_replay::CertificateRejection {
                rule: CertificateRule::QueryMismatch,
                at: CertificateLocus::Query {
                    part: fsl_replay::QueryPart::Unrolling
                },
            })
        ));
    }

    /// FR-314-AC-3: proof locations use flattened command order and do not
    /// depend on Alethe command IDs.
    #[trace("TC-893", "FR-314-AC-3")]
    #[test]
    fn temporal_smt_certificate_names_the_first_invalid_flattened_command() {
        let world = tp2_world();
        let request = tp2_request(&world);
        let clause = world.temporal_clause.as_ref().expect("fixture is a clause");
        let query = encode_smt_query(
            &world.subject(),
            SmtItem::Clause(clause),
            SmtQueryKind::Unrolling { depth: 3 },
            &request.smt_encoding,
            &mut super::ctx(),
        )
        .expect("default encoding admits the query");
        let assertion = String::from_utf8(query.clone()).expect("query is UTF-8");
        let assertion = assertion
            .lines()
            .find_map(|line| line.strip_prefix("(assert ")?.strip_suffix(')'))
            .expect("query carries an assertion");
        let proof = format!(
            "(assume a0 {assertion})\n\
             (anchor :step t2)\n\
             (assume t2.a0 {assertion})\n\
             (step t2.t1 (cl) :rule resolution :premises (t2.t2))\n\
             (step t2.t2 (cl {assertion}) :rule hole)\n\
             (step t2 (cl (not {assertion})) :rule subproof :discharge (t2.a0))"
        );
        let certificate = SmtProofCertificate::BoundedComplete {
            format: ProofFormat::Alethe,
            unrolling: RefutedQuery {
                query,
                proof: proof.into_bytes(),
            },
        };
        assert!(matches!(
            check_smt_proof(
                &request,
                &SmtProofBasis::BoundedComplete { depth: 3 },
                &certificate,
                &CertificateCheckLimits::default(),
                &mut super::ctx(),
            ),
            Err(fsl_replay::CertificateRejection {
                rule,
                at,
            }) if rule == CertificateRule::ProofStepInvalid && matches!(at, CertificateLocus::ProofStep { part: fsl_replay::QueryPart::Unrolling, index: 3 })
        ));
    }

    /// FR-314-AC-24: a four-command proof with no `assume` whose `la_generic`
    /// steps carry a zero coefficient is rejected at its first command and
    /// the item settles inconclusive, never certified.
    #[trace("TC-893", "FR-314-AC-24")]
    #[test]
    fn temporal_smt_zero_coefficient_la_generic_settles_rejected() {
        let world = tp2_world();
        let request = tp2_request(&world);
        let clause = world.temporal_clause.as_ref().expect("fixture is a clause");
        let query = encode_smt_query(
            &world.subject(),
            SmtItem::Clause(clause),
            SmtQueryKind::Unrolling { depth: 3 },
            &request.smt_encoding,
            &mut super::ctx(),
        )
        .expect("default encoding admits the query");
        let proof = "(step t1 (cl (>= (abs 1) 2)) :rule la_generic :args (0))\n\
             (step t2 (cl (<= (abs 1) 1)) :rule la_generic :args (0))\n\
             (step t3 (cl (not (>= (abs 1) 2)) (not (<= (abs 1) 1))) \
             :rule la_generic :args (1 1))\n\
             (step t4 (cl) :rule resolution :premises (t1 t3 t2))";
        let settled = settle_smt_proof(
            &request,
            &SmtProofOutcome {
                basis: SmtProofBasis::BoundedComplete { depth: 3 },
                certificate: Some(SmtProofCertificate::BoundedComplete {
                    format: ProofFormat::Alethe,
                    unrolling: RefutedQuery {
                        query,
                        proof: proof.as_bytes().to_vec(),
                    },
                }),
            },
            &CertificateCheckLimits::default(),
            &mut super::settlement_output_owner(),
            &mut super::ctx(),
        )
        .expect("the fixture native construction succeeds");
        assert!(matches!(
            settled,
            TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::CertificateRejected {
                rule: CertificateRule::ProofStepInvalid,
                at,
            }) if matches!(at.as_locus(), CertificateLocus::ProofStep {
                part: fsl_replay::QueryPart::Unrolling,
                index: 0,
            })
        ));
    }

    /// FR-314-AC-6: a rejected temporal proof settles inconclusive rather
    /// than certifying the engine's claim.
    #[trace("TC-1199", "FR-314-AC-6", "TC-1199", "FR-127-AC-14")]
    #[test]
    fn temporal_smt_rejection_settles_inconclusive() {
        let world = tp2_world();
        let request = tp2_request(&world);
        let settled = settle_smt_proof(
            &request,
            &SmtProofOutcome {
                basis: SmtProofBasis::BoundedComplete { depth: 3 },
                certificate: Some(SmtProofCertificate::BoundedComplete {
                    format: ProofFormat::Alethe,
                    unrolling: RefutedQuery {
                        query: b"(check-sat)\\n".to_vec(),
                        proof: vec![],
                    },
                }),
            },
            &CertificateCheckLimits::default(),
            &mut super::settlement_output_owner(),
            &mut super::ctx(),
        )
        .expect("the fixture native construction succeeds");
        assert!(matches!(
            settled,
            TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::CertificateRejected {
                rule: CertificateRule::QueryMismatch,
                at,
            }) if matches!(at.as_locus(), CertificateLocus::Query {
                part: fsl_replay::QueryPart::Unrolling,
            })
        ));
    }

    /// FR-314-AC-6: an unchecked Alethe rule keeps the engine result proved
    /// but marks it uncertified.
    #[trace("TC-1199", "FR-314-AC-6", "TC-1199", "FR-127-AC-14")]
    #[test]
    fn temporal_smt_unverifiable_proof_settles_uncertified() {
        let world = tp2_world();
        let request = tp2_request(&world);
        let clause = world.temporal_clause.as_ref().expect("fixture is a clause");
        let query = encode_smt_query(
            &world.subject(),
            SmtItem::Clause(clause),
            SmtQueryKind::Unrolling { depth: 3 },
            &request.smt_encoding,
            &mut super::ctx(),
        )
        .expect("default encoding admits the query");
        let settled = settle_smt_proof(
            &request,
            &SmtProofOutcome {
                basis: SmtProofBasis::BoundedComplete { depth: 3 },
                certificate: Some(SmtProofCertificate::BoundedComplete {
                    format: ProofFormat::Alethe,
                    unrolling: RefutedQuery {
                        query,
                        proof: b"(step t0 (cl) :rule hole)".to_vec(),
                    },
                }),
            },
            &CertificateCheckLimits::default(),
            &mut super::settlement_output_owner(),
            &mut super::ctx(),
        )
        .expect("the fixture native construction succeeds");
        assert!(matches!(
            settled,
            TerminalValue::Proved {
                basis: ProofBasis::BoundedComplete { depth: 3 },
                certification: fsl_replay::Certification::Uncertified,
            }
        ));
    }

    /// FR-290-AC-17, the SMT row: an accepted bounded certificate settles
    /// `proved`, `certified`; the same proof with no certificate, and with
    /// one step's rule replaced by `hole`, settles `proved`, `uncertified`;
    /// a certificate whose query is encoded at depth 2 settles
    /// `inconclusive`, `CertificateRejected { QueryMismatch, Unrolling }`,
    /// never `proved`; each `proved` record carries exactly one certification
    /// and names the SMT backend's `BackendId`.
    #[trace("TC-774", "FR-290-AC-17")]
    #[test]
    fn the_smt_row_settles_certified_uncertified_and_rejected_by_the_ac_17_table() {
        let world = tp2_world();
        let request = tp2_request(&world);
        let clause = world.temporal_clause.as_ref().expect("fixture is a clause");
        let query_at = |depth| {
            encode_smt_query(
                &world.subject(),
                SmtItem::Clause(clause),
                SmtQueryKind::Unrolling { depth },
                &request.smt_encoding,
                &mut super::ctx(),
            )
            .expect("the depth is admitted")
        };
        let certificate = |query: Vec<u8>, proof: Vec<u8>| {
            Some(SmtProofCertificate::BoundedComplete {
                format: ProofFormat::Alethe,
                unrolling: RefutedQuery { query, proof },
            })
        };
        let settle = |certificate| {
            let settlement = settle_smt_proof_with_evidence(
                &request,
                &SmtProofOutcome {
                    basis: SmtProofBasis::BoundedComplete { depth: 3 },
                    certificate,
                },
                None,
                &CertificateCheckLimits::default(),
                &mut super::settlement_output_owner(),
                &mut super::ctx(),
            )
            .expect("the fixture native construction succeeds");
            TerminalRecord::from_smt_settlement(
                RequestIndex::new(0),
                BackendId::new("cvc5"),
                settlement,
            )
            .expect("no cross-check handed")
        };
        let query = query_at(3);
        let accepted = settle(certificate(
            query.clone(),
            bounded_always_refutation(&query, &[0, 1, 2, 3]),
        ));
        match accepted.value() {
            TerminalValue::Proved {
                basis: ProofBasis::BoundedComplete { depth: 3 },
                certification,
            } => assert_eq!(*certification, fsl_replay::Certification::Certified),
            other => panic!("expected a certified depth-3 proof, got {other:?}"),
        }
        let uncertified = [
            settle(None),
            settle(certificate(
                query.clone(),
                b"(step t0 (cl) :rule hole)".to_vec(),
            )),
        ];
        for record in &uncertified {
            match record.value() {
                TerminalValue::Proved {
                    basis: ProofBasis::BoundedComplete { depth: 3 },
                    certification,
                } => assert_eq!(*certification, fsl_replay::Certification::Uncertified),
                other => panic!("expected an uncertified depth-3 proof, got {other:?}"),
            }
        }
        for record in uncertified.iter().chain([&accepted]) {
            assert_eq!(record.backend(), Some(&BackendId::new("cvc5")));
        }

        let shallow = query_at(2);
        let rejected = settle(certificate(
            shallow.clone(),
            bounded_always_refutation(&shallow, &[0, 1, 2]),
        ));
        assert!(matches!(
            rejected.value(),
            TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::CertificateRejected {
                rule: CertificateRule::QueryMismatch,
                at,
            }) if matches!(at.as_locus(), CertificateLocus::Query {
                part: fsl_replay::QueryPart::Unrolling,
            })
        ));
    }

    /// FR-315-AC-30: a fault while rebuilding the base query. A clause whose
    /// profile is altered after S3 faults the encoder. Since QSL-3501 commit H
    /// the checker request names the clause by its claim occurrence and the
    /// checker reads the clause its package lists (FR-1051 "No producer
    /// objects"), so the altered clause, which no package lists, cannot reach
    /// the checker: the check over the listed clause does not fault, and the
    /// checker leg of FR-127-AC-14 (a fault settles Failed) is not reachable
    /// through this request (QSL-3501 V3 class c).
    #[trace("TC-900", "FR-315-AC-30")]
    #[test]
    fn temporal_smt_faulting_rebuild_cannot_reach_the_checker() {
        let world = infinite_world();
        let original = world
            .temporal_clause
            .as_ref()
            .expect("the TP-1 clause is checked");
        let altered = crate::altered_clause::with_profile(
            original,
            TemporalProfile::EventPositionFalseExtension,
        );
        let rebuilt = fsl_eval::smt::encode_smt_query(
            &world.subject(),
            fsl_eval::smt::SmtItem::Clause(&altered),
            fsl_eval::smt::SmtQueryKind::InductionBase { depth: 1 },
            &Default::default(),
            &mut super::ctx(),
        );
        assert!(
            matches!(
                &rebuilt,
                Err(fsl_eval::smt::SmtEncodingRefusal::Fault(fault))
                    if fault.stage() == "smt-encoding"
                        && fault.invariant() == "a TP-1 or TP-3 item binds infinite-trace"
            ),
            "unexpected encoder result: {rebuilt:?}"
        );
        let request = super::closure_request(&world);
        let certificate = SmtProofCertificate::Inductive {
            format: ProofFormat::Alethe,
            base: RefutedQuery {
                query: vec![],
                proof: vec![],
            },
            step: RefutedQuery {
                query: vec![],
                proof: vec![],
            },
        };
        let check = check_smt_proof(
            &request,
            &SmtProofBasis::Inductive { depth: 1 },
            &certificate,
            &CertificateCheckLimits::default(),
            &mut super::ctx(),
        );
        // The listed clause rebuilds: its base query is not the empty one the
        // certificate carries.
        assert!(matches!(
            check,
            Err(fsl_replay::CertificateRejection {
                rule: CertificateRule::QueryMismatch,
                at: CertificateLocus::Query {
                    part: fsl_replay::QueryPart::Base,
                },
            })
        ));
        assert!(matches!(
            settle_smt_proof(
                &request,
                &SmtProofOutcome {
                    basis: SmtProofBasis::Inductive { depth: 1 },
                    certificate: Some(certificate),
                },
                &CertificateCheckLimits::default(),
                &mut super::settlement_output_owner(),
                &mut super::ctx(),
            )
            .expect("the fixture native construction succeeds"),
            TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::CertificateRejected {
                rule: CertificateRule::QueryMismatch,
                at,
            }) if matches!(at.as_locus(), CertificateLocus::Query {
                part: fsl_replay::QueryPart::Base,
            })
        ));
    }

    /// A TP-4 liveness clause whose reached automaton states carry several
    /// distinct keys: the past operand's retained history differs between
    /// the first position and the later ones. Its atom is true in every
    /// model state, matching the independent all-true replay below.
    const BODY: &str = "always eventually (holds(v.l = v.l) and once[1,1] holds(v.l = v.l))";

    pub struct Case {
        world: World,
    }

    impl Case {
        pub fn new() -> Self {
            let temporal = format!(
                "temporal Live using inf over (v: V::Vault) clock \"model-steps\" on origin {{ {BODY} }}"
            );
            let world = World::new(&["v"], false, &format!("{FORALL_EXISTS}\n{temporal}"));
            Self { world }
        }

        pub fn clause(&self) -> &CheckedTemporalClause {
            self.world
                .temporal_clause
                .as_ref()
                .expect("the checked package contains the TP-4 clause")
        }

        pub fn request(&self) -> CertificateRequest<'_> {
            super::closure_request(&self.world)
        }

        /// Check `certificate` as the closure of a component certificate: a
        /// TP-4 clause is proved only by a component certificate (FR-339), and
        /// a plain closure for it is refused `LivenessNeedsComponents`. The
        /// closure is checked first (FR-338), so a certificate with no
        /// components is rejected at the closure's own rules while the closure
        /// is incomplete, and `NotPartition` once the closure is accepted.
        pub fn check(
            &self,
            certificate: &ClosureCertificate,
        ) -> Result<TemporalCertificateCheck, fsl_replay::ClosureRefusal> {
            check_components(
                &self.request(),
                &ComponentCertificate {
                    closure: certificate.clone(),
                    components: Vec::new(),
                },
                &ModelCheckLimits::default(),
                &mut super::ctx(),
            )
        }

        /// The closure the checker accepts, grown from the checker's named
        /// product states, each key of which must be one the engine replay
        /// reached. The closure is accepted when only the (absent) component
        /// partition remains to reject (`NotPartition`).
        pub fn certificate(&self) -> ClosureCertificate {
            let keys = self.expected_keys();
            let mut certificate = ClosureCertificate { states: Vec::new() };
            // The checker names each absent product state (its model-state
            // state key is the model's identity, which this test does not
            // recompute); the automaton key of every one is checked against
            // the independent replay, and the key set is pinned by the tests.
            for _ in 0..512 {
                match self.check(&certificate).expect("the request admits") {
                    TemporalCertificateCheck::Rejected(rejection)
                        if rejection.rule == CertificateRule::NotPartition =>
                    {
                        return certificate;
                    }
                    TemporalCertificateCheck::Rejected(rejection) => {
                        let CertificateLocus::ProductState(state) = rejection.at else {
                            panic!("TP-4 closure failures name product states");
                        };
                        assert!(
                            matches!(
                                rejection.rule,
                                CertificateRule::InitialMissing | CertificateRule::SuccessorMissing
                            ),
                            "unexpected rejection {:?}",
                            rejection.rule
                        );
                        assert!(
                            keys.contains_key(state.automaton_state.as_bytes()),
                            "the checker named a key the independent replay did not reach"
                        );
                        certificate.states.push(state);
                        certificate.states.sort();
                        certificate.states.dedup();
                    }
                    other => panic!("unexpected TP-4 closure result: {other:?}"),
                }
            }
            panic!("the reachable product closure is finite");
        }

        /// The key context the checker builds for the clause's one instance:
        /// the package's own clause identity and the instance's reference.
        fn context(&self) -> StateContext {
            let subject = self.world.subject();
            let identity = ClauseIdentity::resolve(
                fsl_package::provide_package,
                subject
                    .simulation
                    .source_package()
                    .expect("a source-route subject"),
                subject.simulation.packages,
                self.clause(),
                &[],
                (
                    fsl_replay_base::test_support::fixture_bounds(),
                    fsl_replay_base::test_support::fixture_storage(),
                ),
                fsl_package::EmitLimits::fixture(),
            )
            .expect("the clause resolves in its package");
            let system =
                ModelSystem::new(subject.simulation, &mut super::ctx()).expect("the model admits");
            let over = &self.clause().over().1;
            let storage = fsl_replay_base::test_support::fixture_storage();
            let instance = system
                .instances(over, super::bounds(), storage)
                .expect("the population is bounded")
                .into_iter()
                .next()
                .expect("one instance");
            let ValueType::Reference(object_type) = over else {
                panic!("the clause ranges over a reference");
            };
            let reference = system
                .bound_reference(object_type.clone(), &instance, super::bounds(), storage)
                .expect("the instance's reference is not stopped")
                .expect("the instance has a reference");
            let evaluator_clause = self.clause();
            StateContext::clause(
                evaluator_clause,
                identity.occurrence().clone(),
                vec![ContextBinding::instance(
                    identity.over().expect("the clause has an over node"),
                    reference.object().as_str(),
                )],
            )
        }

        pub fn keys(&self) -> BuchiStates {
            let evaluator_clause = self.clause();
            BuchiStates::clause(evaluator_clause, &self.context(), SubjectKind::Ordinary)
                .expect("the TP-4 key context translates")
        }

        /// Every automaton key at least one letter-step from the initial
        /// state under the all-true letter, by replaying the engine alone.
        pub fn expected_keys(&self) -> BTreeMap<Vec<u8>, BuchiState> {
            let keys = self.keys();
            let evaluator_clause = self.clause();
            let mut automaton = translate(
                evaluator_clause,
                ModelCheckLimits::default().max_automaton_states,
                Cancel::new(),
            )
            .expect("the clause translates");
            let letter = Letter::from_bits((1u64 << automaton.atoms().len()) - 1);
            let mut seen = BTreeSet::new();
            let mut reached = BTreeMap::new();
            let mut pending = vec![automaton.initial().expect("initial state fits")];
            while let Some(from) = pending.pop() {
                for to in automaton
                    .successors(from, letter)
                    .expect("successors materialize")
                {
                    if seen.insert(to) {
                        let structural = automaton
                            .buchi_state(to, keys.max_key_bytes())
                            .expect("the state resolves structurally");
                        let key = keys.key(&structural).expect("the state encodes");
                        reached.insert(key.as_bytes().to_vec(), structural);
                        pending.push(to);
                    }
                }
            }
            reached
        }

        pub fn foreign_keys(&self) -> BuchiStates {
            let identity = OccurrenceKey::new(
                super::fixture_node(0x53),
                fsl_replay_base::test_support::fixture_origin("temporal", 1),
            );
            let evaluator_clause = self.clause();
            let context = StateContext::clause(evaluator_clause, identity, Vec::new());
            BuchiStates::clause(evaluator_clause, &context, SubjectKind::Ordinary)
                .expect("the foreign TP-4 key context builds")
        }
    }

    fn assert_missing(case: &Case, certificate: &ClosureCertificate, what: &str) {
        match case.check(certificate).expect("the request admits") {
            TemporalCertificateCheck::Rejected(rejection) => assert!(
                matches!(
                    rejection.rule,
                    CertificateRule::InitialMissing | CertificateRule::SuccessorMissing
                ),
                "{what}: rejected {:?}",
                rejection.rule
            ),
            other => panic!("{what}: expected a rejection, got {other:?}"),
        }
    }

    /// FR-338-AC-24: the TP-4 certificate carries the keys of the structural
    /// states an independent replay of the engine reaches, with at least two
    /// distinct keys, and the checker accepts it.
    #[ix_trace_rs::trace("TC-525", "FR-338-AC-24")]
    #[test]
    fn tp4_closure_accepts_the_independently_replayed_keys() {
        let case = Case::new();
        let expected = case.expected_keys();
        assert!(
            expected.len() >= 2,
            "the fixture must reach distinct automaton keys"
        );
        let certificate = case.certificate();
        let carried: BTreeSet<Vec<u8>> = certificate
            .states
            .iter()
            .map(|state| state.automaton_state.as_bytes().to_vec())
            .collect();
        assert_eq!(carried, expected.keys().cloned().collect::<BTreeSet<_>>());
        // The closure is accepted: the only rule left to reject is the
        // component partition this fixture does not carry.
        assert!(matches!(
            case.check(&certificate),
            Ok(TemporalCertificateCheck::Rejected(rejection))
                if rejection.rule == CertificateRule::NotPartition
        ));
        // A plain closure for the TP-4 clause is refused outright (FR-339).
        assert!(matches!(
            fsl_replay::check_closure(
                &case.request(),
                &certificate,
                &ModelCheckLimits::default(),
                &mut super::ctx(),
            ),
            Err(fsl_replay::ClosureRefusal::LivenessNeedsComponents)
        ));
    }

    /// FR-338-AC-24: a certificate whose key is replaced, swapped, rotated or
    /// dropped is rejected at a missing product state, never accepted.
    #[ix_trace_rs::trace("TC-525", "FR-338-AC-24")]
    #[test]
    fn tp4_closure_refuses_each_key_tamper() {
        let case = Case::new();
        let certificate = case.certificate();
        let states = &certificate.states;
        let key = |index: usize| states[index].automaton_state.clone();
        let (first, second) = (0..states.len())
            .flat_map(|first| (0..states.len()).map(move |second| (first, second)))
            .find(|&(first, second)| key(first) != key(second))
            .expect("two product states carry distinct keys");

        let mut replaced = certificate.clone();
        replaced.states[first].automaton_state = key(second);
        assert_missing(&case, &replaced, "replacing one state's key");

        // A swap of two keys of one model state leaves the same set, so the
        // pair is one whose swap changes the set.
        let swap = |first: usize, second: usize| {
            let mut swapped = certificate.clone();
            swapped.states[first].automaton_state = key(second);
            swapped.states[second].automaton_state = key(first);
            swapped
        };
        let as_set = |certificate: &ClosureCertificate| {
            certificate.states.iter().cloned().collect::<BTreeSet<_>>()
        };
        let (a, b) = (0..states.len())
            .flat_map(|a| (0..states.len()).map(move |b| (a, b)))
            .find(|&(a, b)| as_set(&swap(a, b)) != as_set(&certificate))
            .expect("some swap changes the product-state set");
        assert_missing(&case, &swap(a, b), "swapping two states' keys");

        let mut rotated = certificate.clone();
        for (index, state) in rotated.states.iter_mut().enumerate() {
            state.automaton_state = key((index + 1) % states.len());
        }
        assert_ne!(rotated, certificate);
        assert_missing(&case, &rotated, "rotating every state's key");

        for index in 0..states.len() {
            let mut dropped = certificate.clone();
            dropped.states.remove(index);
            assert_missing(&case, &dropped, "dropping a product state");
        }
    }

    /// FR-338-AC-25: a well-formed key of another clause context is rejected
    /// `ShapeMismatch` at its product state, before membership is checked.
    #[ix_trace_rs::trace("TC-525", "FR-338-AC-25")]
    #[test]
    fn tp4_closure_refuses_a_foreign_context_key() {
        let case = Case::new();
        let certificate = case.certificate();
        let (_, structural) = case.expected_keys().into_iter().next().expect("a key");
        let foreign_key = case
            .foreign_keys()
            .key(&structural)
            .expect("the foreign key is well formed");
        let mut foreign = certificate.clone();
        foreign.states[0].automaton_state = foreign_key;
        let at = foreign.states[0].clone();
        assert!(matches!(
            case.check(&foreign),
            Ok(TemporalCertificateCheck::Rejected(rejection))
                if rejection.rule == CertificateRule::ShapeMismatch
                    && matches!(
                        &rejection.at,
                        CertificateLocus::ProductState(actual) if actual == &at
                    )
        ));
    }
}

mod en1_closure_certificate {

    use fsl_replay::{
        check_closure, CertificateLocus, CertificateRequest, CertificateRule, ClosureCertificate,
        ModelCheckLimits, ProductStateRef, TemporalCertificateCheck,
    };
    use ix_trace_rs::trace;

    use super::{closure_request, World, FORALL_EXISTS};

    fn world() -> World {
        let temporal = "temporal Invariant using inf over (v: V::Vault) clock \"model-steps\" on origin { always holds(v.l = v.l) }";
        World::new(&["v"], false, &format!("{FORALL_EXISTS}\n{temporal}"))
    }

    fn request(world: &World) -> CertificateRequest<'_> {
        closure_request(world)
    }

    /// The state set the closure checker itself asks for: each state it
    /// reports missing is added until it accepts. No EN-1 run produces it.
    fn complete_certificate(world: &World) -> ClosureCertificate {
        let request = request(world);
        let mut certificate = ClosureCertificate { states: Vec::new() };
        for _ in 0..256 {
            match check_closure(
                &request,
                &certificate,
                &ModelCheckLimits::default(),
                &mut super::ctx(),
            )
            .expect("the finite invariant subject admits")
            {
                TemporalCertificateCheck::Accepted => return certificate,
                TemporalCertificateCheck::Rejected(rejection)
                    if matches!(
                        rejection.rule,
                        CertificateRule::InitialMissing | CertificateRule::SuccessorMissing
                    ) =>
                {
                    let CertificateLocus::ProductState(missing) = rejection.at else {
                        panic!("a missing closure member names its product state");
                    };
                    certificate.states.push(missing);
                    certificate.states.sort();
                    certificate.states.dedup();
                }
                other => panic!("the invariant closure reaches an unexpected result: {other:?}"),
            }
        }
        panic!("the finite model's reachable closure terminates");
    }

    /// TC-764, the checker's rejection half: removing a reached state from an
    /// accepted closure names that state as a missing successor.
    #[trace("TC-764")]
    #[test]
    fn en1_closure_accepts_the_finite_invariant_and_names_a_removed_successor() {
        let world = world();
        let request = request(&world);
        let certificate = complete_certificate(&world);
        assert!(
            certificate.states.len() > 1,
            "the model reaches successor states"
        );
        assert!(matches!(
            check_closure(
                &request,
                &certificate,
                &ModelCheckLimits::default(),
                &mut super::ctx(),
            ),
            Ok(TemporalCertificateCheck::Accepted)
        ));

        let removed_successor: ProductStateRef = (0..certificate.states.len())
            .find_map(|index| {
                let removed = certificate.states[index].clone();
                let mut altered = certificate.clone();
                altered.states.remove(index);
                match check_closure(
                    &request,
                    &altered,
                    &ModelCheckLimits::default(),
                    &mut super::ctx(),
                )
                .expect("the finite invariant subject admits")
                {
                    TemporalCertificateCheck::Rejected(rejection)
                        if rejection.rule == CertificateRule::SuccessorMissing
                            && matches!(&rejection.at, CertificateLocus::ProductState(state) if state == &removed) =>
                    {
                        Some(removed)
                    }
                    _ => None,
                }
            })
            .expect("removing one reached product state names its missing successor");
        assert!(certificate.states.contains(&removed_successor));
    }
}
