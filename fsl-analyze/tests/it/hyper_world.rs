// SPDX-License-Identifier: AGPL-3.0-or-later
#![allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
//! ADR-023 section 8's vault as a hyper world: the `test/vault` domain
//! package (object type `Vault`, secret `h` and public output `l` over
//! `Int[0, 1]`, population `vaults`, operation `step(i: Int[0, 1])` with frame
//! `modifies [l]`, and `reset()`), the units that give it the leaky and the
//! secure `step` contract, the two initial snapshots `(h, l) = (0, 0)` and
//! `(1, 0)`, and the seams a hyper run reads its letters and `match` through.
//!
//! A hyper clause's `holds` atoms and `match` conjuncts are checked nodes at
//! S3 (FR-487), so the seams evaluate them through the one clause evaluator
//! over the world's package: `CheckedHyperLetters` for the atoms
//! (`holds(v.l @ x = v.l @ y)`, `holds(v.l @ x = k)`) and `CheckedStepMatch`
//! for the conjuncts.

use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::temporal::FormulaNode;
use filament_semantic_value::checking::CheckMode;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::key::DeclarationKey;
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, Meter, ScalarLimits, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_analyze::model_check::{
    alias_provisions, alias_system, check_hyper, check_single_existential, retain,
    FingerprintOptions, HyperCheckRequest, ModelCheckRefusal, ProductStateId, RetainedGraph,
    SingleExistentialRequest, SingleExistentialRun,
};
use fsl_eval::fairness::{analyze, EdgeLabel, Graph, Identity, Outcome as FairnessOutcome, Vertex};
use fsl_eval::hyper::{
    BodySense, CheckedHyperLetters, CheckedStepMatch, HyperAdmissionFailure, HyperFinding,
    HyperInputs, HyperLetters, HyperProduct, HyperReconstruction, HyperState, HyperTransition,
    HyperWorkAdmission, MatchIncomplete, MatchReading, ParameterBinding, Property, StepLabel,
    StepMatch, WitnessInputs, WitnessProduct,
};
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelSubject};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelSimState, ModelSimulationRequest, ModelSystem, PopulationUniverse,
};
use fsl_eval::simulation::ExplorationLimits;
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::temporal::AtomReading;
use fsl_foundation::diagnostic::StageFailure;
use fsl_package::CheckedPackage;
use fsl_replay::{
    replay_hyper_trace_tuple, HyperCounterexample, HyperOutcome, HyperReplayRequest,
    ModelCheckLimits, ModelTraceSettlement, ReplayRefusal, DEFAULT_MAX_WITNESS_SET,
};
use fsl_route::reductions::Reductions;
use fsl_semantics::check::{
    admit_integer_division, check_hyper_clauses, CheckCause, PackageDeclarations,
};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::meaning;
use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
use fsl_semantics::value::DefinitionRole;
use serde_json::{json, Value as Json};

use crate::counter::UNLIMITED;
use crate::shared_world::{self, write_snapshot, ModelDocuments, OperationClauses, UnitSource};

pub(crate) const PACKAGE: &str = "test/vault";
/// The package of the second model of a two-alias world, under alias
/// [`OTHER_ALIAS`].
const OTHER: &str = "test/vault-other";
const OTHER_ALIAS: &str = "N";

/// The key of the vault in `vaults`.
pub(crate) const KEY: &str = "v";

/// The vaults `(key, (h, l))` of each initial state.
type Starts<'a> = Vec<Vec<(&'a str, (i64, i64))>>;

/// Which `step` contract the vault has (ADR-023 section 8).
#[derive(Clone, Copy)]
pub(crate) enum Vault {
    /// `self.l = (i + self.h) mod 2`: `l` is the exclusive or of the input and
    /// the secret, written as a disjunction because the checker types `=`
    /// between a bounded field and arithmetic as a mismatch.
    Leaky,
    /// `self.l = i`.
    Secure,
    /// `self.l = i`, enabled only while `self.l = 0`: after one `step` the
    /// vault is terminal, so a trace takes its stutter step from there.
    Terminal,
    /// The contracts as written: the `step` and `reset` contract text.
    Custom(&'static str),
    /// ADR-023 section 13's vault: a field `busy` and an internal operation
    /// `mix`. `step(i)` requires `busy = 0`, sets `l = i` and sets `busy` to
    /// `h`; `mix` requires `busy = 1` and clears it.
    Busy,
    /// [`Self::Busy`] whose `step` leaks as [`Self::Leaky`] does:
    /// `l = (i + h) mod 2`.
    BusyLeaky,
    /// [`Self::Busy`] whose `step` also requires
    /// `quotient(1 - self.l + self.h) >= 0`, which has no value at
    /// `(h, l) = (0, 1)` (needs the `quotient` function of a Kernel world).
    BusyUndefined,
}

impl Vault {
    /// Whether the vault has the `busy` field and the `mix` operation.
    fn busy(self) -> bool {
        matches!(self, Self::Busy | Self::BusyLeaky | Self::BusyUndefined)
    }

    fn contracts(self, reset: bool) -> String {
        if let Self::Custom(text) = self {
            return text.to_owned();
        }
        let step = match self {
            Self::Leaky => {
                "post Step using v on V::Vault::step { (i = self.h and self.l = 0) or (i != self.h and self.l = 1) }\n"
            }
            Self::Secure => "post Step using v on V::Vault::step { self.l = i }\n",
            Self::Terminal => {
                "pre Fresh using v on V::Vault::step { self.l = 0 }\n\
                 post Step using v on V::Vault::step { self.l = i }\n"
            }
            Self::Busy => {
                "pre Idle using v on V::Vault::step { self.busy = 0 }\n\
                 post Step using v on V::Vault::step { self.l = i and self.busy = self.h }\n\
                 pre Busy using v on V::Vault::mix { self.busy = 1 }\n\
                 post Mixed using v on V::Vault::mix { self.busy = 0 }\n"
            }
            Self::BusyUndefined => {
                "pre Idle using v on V::Vault::step { self.busy = 0 }\n\
                 pre Guard using v on V::Vault::step { quotient(1 - self.l + self.h) >= 0 }\n\
                 post Step using v on V::Vault::step { ((i = self.h and self.l = 0) or (i != self.h and self.l = 1)) and self.busy = self.h }\n\
                 pre Busy using v on V::Vault::mix { self.busy = 1 }\n\
                 post Mixed using v on V::Vault::mix { self.busy = 0 }\n"
            }
            Self::BusyLeaky => {
                "pre Idle using v on V::Vault::step { self.busy = 0 }\n\
                 post Step using v on V::Vault::step { ((i = self.h and self.l = 0) or (i != self.h and self.l = 1)) and self.busy = self.h }\n\
                 pre Busy using v on V::Vault::mix { self.busy = 1 }\n\
                 post Mixed using v on V::Vault::mix { self.busy = 0 }\n"
            }
            Self::Custom(_) => unreachable!("returned above"),
        };
        let reset = if reset {
            "post Reset using v on V::Vault::reset { self.l = 0 }\n"
        } else {
            ""
        };
        format!("{step}{reset}")
    }
}

pub(crate) fn ident(suffix: &str) -> String {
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
/// `busy`.
pub(crate) fn document(busy: bool, reset: bool) -> Vec<u8> {
    document_with_symmetry(busy, reset, true)
}

fn document_with_symmetry(busy: bool, reset: bool, symmetric: bool) -> Vec<u8> {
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
    let mut fields = vec![field("h"), field("l")];
    if busy {
        operations.push(operation("mix", false, &["busy"]));
        fields.push(field("busy"));
    }
    let population = ident("vaults");
    json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": ident("spec"), "version": "1.0.0", "dialect": "spec-bundle"},
        "package": {"identity": PACKAGE, "version": "1.0.0",
            "mappingVersions": [], "profileVersions": []},
        "occurrences": [], "extensions": [],
        "constructs": constructs,
        "types": [
            bit(),
            wire_type(&vault, "object_type", json!({
                "supertypes": [],
                "fields": fields,
                "operations": operations,
                "relationships": [],
            })),
        ],
        "populations": [{
            "identity": population, "displayName": population,
            "kind": {"module": PACKAGE, "name": "population"},
            "members": [vault], "extent": "closed", "origin": origin(&population),
            "symmetric": symmetric,
        }],
    })
    .to_string()
    .into_bytes()
}

/// The unit text: the header selecting the domain package as `V`, the `step`
/// contract of `vault`, and `body`.
pub(crate) fn unit_text(other: Option<&[u8]>, vault: Vault, reset: bool, body: &str) -> String {
    unit_text_with_functions(other, vault, reset, "", body)
}

/// The unit text with extra function declarations before the model contracts.
pub(crate) fn unit_text_with_functions(
    other: Option<&[u8]>,
    vault: Vault,
    reset: bool,
    functions: &str,
    body: &str,
) -> String {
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
         profile p = \"filament.protocol.finite-global/v1\";\n\
         model V = \"{PACKAGE}\";\n\
         {second}function Noop using v(): Boolean pure {{ true }}\n\
         {functions}{}{body}",
        vault.contracts(reset),
    )
}

/// The vault again under another package identity: the second model of a
/// clause over two aliases.
pub(crate) fn other_document(document: &[u8]) -> Vec<u8> {
    String::from_utf8(document.to_vec())
        .expect("the document is UTF-8")
        .replace(PACKAGE, OTHER)
        .into_bytes()
}

pub(crate) fn declarations(documents: &[&[u8]], text: &str) -> PackageDeclarations {
    let packages = fsl_model_intake::package_input(documents.iter().copied()).unwrap();
    let mut declarations = shared_world::declarations(
        text,
        &UnitSource {
            authority: "agent-ix",
            identity: "hyper",
            path: "hyper.native",
        },
        "package",
        &packages,
        OperationClauses::Parsed,
        Vec::new(),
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
pub(crate) fn snapshot(
    snapshots: &mut fsl_semantics::model::observation::DocumentProvision,
    name: &str,
    vaults: &[(&str, (i64, i64))],
    busy: Option<i64>,
    second: Option<&[(&str, (i64, i64))]>,
) -> DocumentRef {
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
    write_snapshot(snapshots, name, PACKAGE, populations)
}

/// The `l` of the vault at `state`.
pub(crate) fn low(state: &ModelSimState) -> i64 {
    field_of(state, KEY, "l")
}

/// The `l` of the vault `key` at `state`.
pub(crate) fn low_of(state: &ModelSimState, key: &str) -> i64 {
    field_of(state, key, "l")
}

/// The `busy` of the vault at `state`, for a busy vault.
pub(crate) fn busy_of(state: &ModelSimState) -> i64 {
    field_of(state, KEY, "busy")
}

/// The `h` of the vault at `state`.
pub(crate) fn high(state: &ModelSimState) -> i64 {
    field_of(state, KEY, "h")
}

fn field_of(state: &ModelSimState, vault: &str, field: &str) -> i64 {
    match state.state().populations[&key("vaults")][vault]
        .fields
        .get(&key(&format!("Vault/{field}")))
    {
        Some(Value::Integer(value)) => value.to_string().parse().expect("a small value"),
        other => panic!("{field} is not an integer: {other:?}"),
    }
}

/// What this file holds next to the shared world.
pub(crate) struct HyperExtra {
    pub(crate) text: String,
    pub(crate) clause: CheckedHyperClause,
    pub(crate) evaluator_clause: filament_checked::model::hyper::CheckedHyperClause,
    pub(crate) max_candidates: u64,
    /// The search horizon of an HP-2, HP-3 or HP-6 run (`max_depth`).
    pub(crate) max_depth: Option<usize>,
    /// The keys of the universe of `vaults`.
    pub(crate) universe: Vec<String>,
    /// Whether the request bounds `vaults` with `universe`; when it does not,
    /// the population has no universe.
    pub(crate) bounded: bool,
    /// The keys of the universe of the second model's `vaults`, when it has
    /// one.
    pub(crate) other_universe: Option<Vec<String>>,
    /// Each alias's snapshots, reduced to its own model's populations.
    provisions:
        std::cell::OnceCell<Vec<Option<fsl_semantics::model::observation::DocumentProvision>>>,
}

/// A checked vault world with one hyper clause.
pub(crate) type World = crate::shared_world::World<HyperExtra>;

/// A hyper declaration whose divisor cannot be proved nonzero is refused by
/// S3 at the divisor expression (FR-495).
pub(crate) fn assert_hyper_division_refused(declaration: &str, divisor: &str) {
    assert_hyper_division_refused_in(Vault::Secure, false, declaration, divisor);
}

pub(crate) fn assert_hyper_division_refused_in(
    vault: Vault,
    reset: bool,
    declaration: &str,
    divisor: &str,
) {
    let document = document(vault.busy(), reset);
    let documents = [document.as_slice()];
    let text = unit_text(None, vault, reset, &format!("{declaration}\n"));
    let package = declarations(&documents, &text);
    let mut checked = check_hyper_clauses(&package);
    let refusal = match checked.pop() {
        Some(Err(StageFailure::Refused(refusal))) if checked.is_empty() => refusal,
        Some(Err(StageFailure::RefusedWithPayload(refusal, _))) if checked.is_empty() => *refusal,
        other => panic!("{declaration}: expected one S3 refusal, got {other:?}"),
    };

    assert_eq!(refusal.cause.code().as_str(), "undefined_expression");
    assert_eq!(refusal.cause.cause(), Some("unproved-nonzero"));
    let span = match &*refusal.cause {
        CheckCause::Hyper(cause) => cause.span().expect("the refusal has an expression span"),
        other => panic!("expected a hyper refusal, got {other:?}"),
    };
    assert_eq!(
        &text[span.start as usize..span.end as usize],
        divisor,
        "the refusal is located at the divisor"
    );
}

impl World {
    /// The vault under `vault`'s contract, with `reset` when asked, started
    /// from `starts` and the hyper clause `declaration`.
    pub(crate) fn new(vault: Vault, reset: bool, starts: &[(i64, i64)], declaration: &str) -> Self {
        let starts: Vec<_> = starts.iter().copied().map(Some).collect();
        Self::started(vault, reset, &starts, declaration)
    }

    /// [`Self::new`] with an additional function declaration checked under
    /// `CheckMode::Kernel`; clauses and contracts remain Linked.
    pub(crate) fn new_with_kernel_function(
        vault: Vault,
        reset: bool,
        starts: &[(i64, i64)],
        declaration: &str,
        function: &str,
    ) -> Self {
        let snapshots = starts.iter().map(|start| vec![(KEY, *start)]).collect();
        Self::build_with_kernel_function(
            vault,
            reset,
            snapshots,
            vec![KEY.to_owned()],
            declaration,
            function,
        )
    }

    /// [`Self::new`] from `starts`, each a vault `(h, l)` or, for `None`, an
    /// initial state whose population holds no object.
    pub(crate) fn started(
        vault: Vault,
        reset: bool,
        starts: &[Option<(i64, i64)>],
        declaration: &str,
    ) -> Self {
        let snapshots = starts
            .iter()
            .map(|start| start.map(|start| (KEY, start)).into_iter().collect())
            .collect();
        Self::build(vault, reset, snapshots, vec![KEY.to_owned()], declaration)
    }

    /// One initial state holding the vaults `objects`, `(key, (h, l))`, which
    /// are also the universe: the clause has one instance for each.
    pub(crate) fn with_vaults(
        vault: Vault,
        objects: &[(&str, (i64, i64))],
        declaration: &str,
    ) -> Self {
        let universe = objects.iter().map(|(key, _)| (*key).to_owned()).collect();
        Self::build(vault, false, vec![objects.to_vec()], universe, declaration)
    }

    /// One initial state for each of `snapshots`, each holding its vaults
    /// `(key, (h, l))`; `universe` are the keys the clause has an instance
    /// for.
    pub(crate) fn with_snapshots(
        vault: Vault,
        snapshots: Vec<Vec<(&str, (i64, i64))>>,
        universe: &[&str],
        declaration: &str,
    ) -> Self {
        let universe = universe.iter().map(|key| (*key).to_owned()).collect();
        Self::build(vault, false, snapshots, universe, declaration)
    }

    /// Reference-literal controls observe identity, so FR-150 requires a
    /// population without a symmetry declaration.
    pub(crate) fn with_identity_snapshots(
        vault: Vault,
        snapshots: Vec<Vec<(&str, (i64, i64))>>,
        universe: &[&str],
        declaration: &str,
    ) -> Self {
        Self::assemble_with_mode(
            vault,
            false,
            snapshots,
            None,
            Vec::new(),
            universe.iter().map(|key| (*key).to_owned()).collect(),
            declaration,
            "",
            CheckMode::Linked,
            false,
        )
    }

    /// The vault, started from `starts`, with the vault again as a second
    /// model under alias `N`: the world of a clause over two aliases.
    pub(crate) fn with_second_model(
        vault: Vault,
        starts: &[(i64, i64)],
        declaration: &str,
    ) -> Self {
        let snapshots: Vec<_> = starts.iter().map(|start| vec![(KEY, *start)]).collect();
        Self::assemble(
            vault,
            false,
            snapshots.clone(),
            Some(snapshots),
            Vec::new(),
            vec![KEY.to_owned()],
            declaration,
        )
    }

    /// [`Self::with_second_model`] with an additional function declaration
    /// checked under `CheckMode::Kernel`; clauses and contracts remain Linked.
    pub(crate) fn with_second_model_kernel_function(
        vault: Vault,
        starts: &[(i64, i64)],
        declaration: &str,
        function: &str,
    ) -> Self {
        let snapshots: Vec<_> = starts.iter().map(|start| vec![(KEY, *start)]).collect();
        let mut world = Self::assemble_with_mode(
            vault,
            false,
            snapshots.clone(),
            Some(snapshots),
            Vec::new(),
            vec![KEY.to_owned()],
            declaration,
            function,
            CheckMode::Kernel,
            true,
        );
        world.extra.other_universe = Some(vec![KEY.to_owned()]);
        world
    }

    /// [`Self::with_second_model`] from one initial state that holds the
    /// vaults `first` in the first model and `second` in the second model,
    /// `(key, (h, l))`, each of which is also its model's universe.
    pub(crate) fn with_second_vaults(
        vault: Vault,
        first: &[(&str, (i64, i64))],
        second: &[(&str, (i64, i64))],
        declaration: &str,
    ) -> Self {
        let keys = |objects: &[(&str, (i64, i64))]| {
            objects.iter().map(|(key, _)| (*key).to_owned()).collect()
        };
        let mut world = Self::assemble(
            vault,
            false,
            vec![first.to_vec()],
            Some(vec![second.to_vec()]),
            Vec::new(),
            keys(first),
            declaration,
        );
        world.extra.other_universe = Some(keys(second));
        world
    }

    /// A busy vault (ADR-023 section 13) started from each of `starts`, a
    /// vault `(h, l, busy)`, and the hyper clause `declaration`.
    pub(crate) fn busy(vault: Vault, starts: &[(i64, i64, i64)], declaration: &str) -> Self {
        let snapshots = starts
            .iter()
            .map(|(h, l, _)| vec![(KEY, (*h, *l))])
            .collect();
        let flags = starts.iter().map(|(_, _, busy)| *busy).collect();
        Self::assemble(
            vault,
            false,
            snapshots,
            None,
            flags,
            vec![KEY.to_owned()],
            declaration,
        )
    }

    /// A busy world with an additional Kernel-checked helper body.
    pub(crate) fn busy_with_kernel_function(
        vault: Vault,
        starts: &[(i64, i64, i64)],
        declaration: &str,
        function: &str,
    ) -> Self {
        let snapshots = starts
            .iter()
            .map(|(h, l, _)| vec![(KEY, (*h, *l))])
            .collect();
        let flags = starts.iter().map(|(_, _, busy)| *busy).collect();
        Self::assemble_with_mode(
            vault,
            false,
            snapshots,
            None,
            flags,
            vec![KEY.to_owned()],
            declaration,
            function,
            CheckMode::Kernel,
            true,
        )
    }

    fn build(
        vault: Vault,
        reset: bool,
        starts: Vec<Vec<(&str, (i64, i64))>>,
        universe: Vec<String>,
        declaration: &str,
    ) -> Self {
        Self::assemble(
            vault,
            reset,
            starts,
            None,
            Vec::new(),
            universe,
            declaration,
        )
    }

    fn build_with_kernel_function(
        vault: Vault,
        reset: bool,
        starts: Vec<Vec<(&str, (i64, i64))>>,
        universe: Vec<String>,
        declaration: &str,
        function: &str,
    ) -> Self {
        Self::assemble_with_mode(
            vault,
            reset,
            starts,
            None,
            Vec::new(),
            universe,
            declaration,
            function,
            CheckMode::Kernel,
            true,
        )
    }

    /// The world over `starts`, whose snapshot `index` has the flag
    /// `flags[index]` (0 when `flags` holds none) in a busy vault, with the
    /// vaults `second_starts` as a second model under alias `N` when given.
    fn assemble(
        vault: Vault,
        reset: bool,
        starts: Vec<Vec<(&str, (i64, i64))>>,
        second_starts: Option<Starts<'_>>,
        flags: Vec<i64>,
        universe: Vec<String>,
        declaration: &str,
    ) -> Self {
        Self::assemble_with_mode(
            vault,
            reset,
            starts,
            second_starts,
            flags,
            universe,
            declaration,
            "",
            CheckMode::Linked,
            true,
        )
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "mirrors the existing wide signature; a parameter struct is a separate refactor"
    )]
    fn assemble_with_mode(
        vault: Vault,
        reset: bool,
        starts: Vec<Vec<(&str, (i64, i64))>>,
        second_starts: Option<Starts<'_>>,
        flags: Vec<i64>,
        universe: Vec<String>,
        declaration: &str,
        function: &str,
        mode: CheckMode,
        symmetric: bool,
    ) -> Self {
        let document = document_with_symmetry(vault.busy(), reset, symmetric);
        let other = second_starts.as_ref().map(|_| other_document(&document));
        let other = other.as_deref();
        let documents: Vec<&[u8]> = std::iter::once(document.as_slice()).chain(other).collect();
        let text =
            unit_text_with_functions(other, vault, reset, function, &format!("{declaration}\n"));
        let graph = declarations(&documents, &text)
            .check(
                mode,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("{text}: the unit checks: {refusals:?}"));
        let package = CheckedPackage::link(graph);
        let [clause] = package.checked().hyper_clauses() else {
            panic!("{declaration}: one checked hyper clause");
        };
        let clause = clause.clone();
        let evaluator_clause = clause.clone();
        let mut snapshots = BTreeMap::new();
        let initial = starts
            .iter()
            .enumerate()
            .map(|(index, start)| {
                let busy = vault.busy().then(|| flags.get(index).copied().unwrap_or(0));
                snapshot(
                    &mut snapshots,
                    &format!("s{index}"),
                    start,
                    busy,
                    second_starts
                        .as_ref()
                        .map(|second| second[index].as_slice()),
                )
            })
            .collect();
        Self {
            package,
            documents: ModelDocuments {
                document: documents[0].to_vec(),
                packages: fsl_model_intake::package_input(documents.iter().copied()).unwrap(),
                snapshots,
            },
            initial,
            extra: HyperExtra {
                text,
                clause,
                evaluator_clause,
                max_candidates: 1_000_000,
                max_depth: None,
                universe,
                bounded: true,
                other_universe: None,
                provisions: std::cell::OnceCell::new(),
            },
        }
    }

    /// The vault's subject.
    pub(crate) fn subject(&self) -> ModelSubject<'_> {
        ModelSubject {
            simulation: ModelSimulationRequest {
                input: fsl_eval::simulation::model::ModelCheckInput::source(&self.package),
                packages: &self.documents.packages,
                snapshots: &self.documents.snapshots,
                initial: self.initial.clone(),
                universes: [(
                    key("vaults"),
                    self.extra.bounded.then_some(&self.extra.universe),
                )]
                .into_iter()
                .chain([(other_key("vaults"), self.extra.other_universe.as_ref())])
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
                        max_candidates: self.extra.max_candidates,
                    },
                    meter: UNLIMITED,
                    emit: fsl_package::EmitLimits::fixture(),
                },
            },
            proof_bounds: Vec::new(),
        }
    }

    /// The letters and the `match` of this world's clause.
    pub(crate) fn seams(&self) -> Seams<'_> {
        let provisions = self
            .extra
            .provisions
            .get_or_init(|| alias_provisions(&self.subject().simulation, &self.extra.clause));
        Seams {
            world: self,
            systems: self
                .extra
                .clause
                .identity()
                .aliases()
                .iter()
                .enumerate()
                .map(|(index, alias)| {
                    alias_system(
                        &self.subject().simulation,
                        provisions.get(index).and_then(Option::as_ref),
                        alias.as_str(),
                    )
                    .expect("the world's subject admits")
                })
                .collect(),
        }
    }

    /// The run of the clause under `limits`.
    pub(crate) fn run(
        &self,
        limits: ModelCheckLimits,
        cancel: &Cancel,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        let seams = self.seams();
        self.run_through(&seams, &seams, limits, cancel)
    }

    /// The run of the clause using the selected fingerprint identity.
    pub(crate) fn run_fingerprinted(
        &self,
        fingerprint: FingerprintOptions,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        self.run_with_search_options(Some(fingerprint), None)
    }

    /// The run with explicit state identity and resident spill controls.
    pub(crate) fn run_with_search_options(
        &self,
        fingerprint: Option<FingerprintOptions>,
        spill_memory_ceiling_bytes: Option<u64>,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        let seams = self.seams();
        check_hyper(
            HyperCheckRequest {
                fingerprint,
                spill_memory_ceiling_bytes,
                clause: &self.extra.clause,
                evaluator_clause: &self.extra.evaluator_clause,
                subjects: (0..self.extra.clause.identity().aliases().len())
                    .map(|_| self.subject())
                    .collect(),
                letters: &seams,
                matcher: &seams,
                limits: ModelCheckLimits::default(),
                meter: UNLIMITED,
                retained: None,
                reductions: Reductions::default(),
                retained: None,
                max_depth: self.extra.max_depth,
            },
            &Cancel::new(),
        )
    }

    /// The run of the clause when the request selects `reductions`, with one
    /// subject for each alias of the clause.
    pub(crate) fn run_selecting(
        &self,
        reductions: Reductions,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        let seams = self.seams();
        check_hyper(
            HyperCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                clause: &self.extra.clause,
                evaluator_clause: &self.extra.evaluator_clause,
                subjects: (0..self.extra.clause.identity().aliases().len())
                    .map(|_| self.subject())
                    .collect(),
                letters: &seams,
                matcher: &seams,
                limits: ModelCheckLimits::default(),
                meter: UNLIMITED,
                retained: None,
                reductions,
                retained: None,
                max_depth: self.extra.max_depth,
            },
            &Cancel::new(),
        )
    }

    /// The HP-5 run of the clause under `limits` and `seed` (FR-181).
    pub(crate) fn run_single(
        &self,
        limits: ModelCheckLimits,
        seed: Option<u64>,
        cancel: &Cancel,
    ) -> Result<SingleExistentialRun, ModelCheckRefusal> {
        self.run_single_metered(limits, seed, UNLIMITED, cancel)
    }

    /// [`Self::run_single`] with the evaluation meter `meter`.
    pub(crate) fn run_single_metered(
        &self,
        limits: ModelCheckLimits,
        seed: Option<u64>,
        meter: ScalarLimits,
        cancel: &Cancel,
    ) -> Result<SingleExistentialRun, ModelCheckRefusal> {
        let parent_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_owner =
            crate::analyze_cli_support::output_admission_for_limits(&parent_limits);
        let seams = self.seams();
        let evaluator_clause = &self.extra.clause;
        check_single_existential(
            SingleExistentialRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                clause: &self.extra.clause,
                evaluator_clause: evaluator_clause,
                subject: self.subject(),
                letters: &seams,
                limits,
                max_depth: self.extra.max_depth,
                seed,
                meter,
                retained: None,
            },
            &mut output_owner,
            cancel,
        )
    }

    /// The HP-5 run using the selected fingerprint identity.
    pub(crate) fn run_single_fingerprinted(
        &self,
        limits: ModelCheckLimits,
        fingerprint: FingerprintOptions,
        seed: Option<u64>,
    ) -> Result<SingleExistentialRun, ModelCheckRefusal> {
        self.run_single_with_search_options(limits, Some(fingerprint), None, seed)
    }

    /// The HP-5 run with explicit state identity and resident spill controls.
    pub(crate) fn run_single_with_search_options(
        &self,
        limits: ModelCheckLimits,
        fingerprint: Option<FingerprintOptions>,
        spill_memory_ceiling_bytes: Option<u64>,
        seed: Option<u64>,
    ) -> Result<SingleExistentialRun, ModelCheckRefusal> {
        let parent_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_owner =
            crate::analyze_cli_support::output_admission_for_limits(&parent_limits);
        let seams = self.seams();
        let evaluator_clause = &self.extra.clause;
        check_single_existential(
            SingleExistentialRequest {
                fingerprint,
                spill_memory_ceiling_bytes,
                clause: &self.extra.clause,
                evaluator_clause: evaluator_clause,
                subject: self.subject(),
                letters: &seams,
                limits,
                max_depth: self.extra.max_depth,
                seed,
                meter: UNLIMITED,
                retained: None,
            },
            &mut output_owner,
            &Cancel::new(),
        )
    }

    /// The run of the clause storing its product states on `retained`.
    pub(crate) fn run_retaining(
        &self,
        retained: &fsl_foundation::budget::Budget,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        let seams = self.seams();
        check_hyper(
            HyperCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                clause: &self.extra.clause,
                evaluator_clause: &self.extra.evaluator_clause,
                subjects: vec![self.subject()],
                letters: &seams,
                matcher: &seams,
                limits: ModelCheckLimits::default(),
                max_depth: self.extra.max_depth,
                meter: UNLIMITED,
                reductions: Reductions::default(),
                retained: Some(retained),
            },
            &Cancel::new(),
        )
    }

    /// The run of the clause reading its atoms through `letters` and its
    /// `match` through `matcher`.
    pub(crate) fn run_through(
        &self,
        letters: &dyn HyperLetters,
        matcher: &dyn StepMatch,
        limits: ModelCheckLimits,
        cancel: &Cancel,
    ) -> Result<HyperOutcome, ModelCheckRefusal> {
        check_hyper(
            HyperCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                clause: &self.extra.clause,
                evaluator_clause: &self.extra.evaluator_clause,
                subjects: vec![self.subject()],
                letters,
                matcher,
                limits,
                max_depth: self.extra.max_depth,
                meter: UNLIMITED,
                reductions: Reductions::default(),
                retained: None,
            },
            cancel,
        )
    }

    /// The source text of the body atom `atom`.
    pub(crate) fn atom_text(&self, atom: FormulaNodeId) -> &str {
        assert!(
            matches!(
                self.extra.clause.formula().nodes().get(atom.index()),
                Some(FormulaNode::Holds)
            ),
            "the letter reads only holds atoms"
        );
        let span = self
            .package
            .checker_record()
            .hyper_clause_facts()
            .first()
            .expect("the clause has facts")
            .atom_span(atom.index())
            .expect("a holds atom has a span");
        &self.extra.text[span.start..span.end]
    }
}

/// Deny the first canonical tuple through the same product transition route
/// used by the explicit hyper engine.
#[trace("FR-184-AC-3")]
#[test]
fn hyper_product_denies_before_generating_an_unpaid_joint_tuple() {
    struct OneTuple(std::cell::Cell<u64>);

    impl HyperWorkAdmission for OneTuple {
        fn admit_tuple(&self) -> Result<(), HyperAdmissionFailure> {
            let admitted = self.0.get();
            self.0.set(admitted + 1);
            if admitted < 3 {
                Ok(())
            } else {
                Err(HyperAdmissionFailure::Work(1))
            }
        }
    }

    let world = World::new(
        Vault::Secure,
        false,
        &[(0, 0)],
        "hyper Bounded using ep over behaviours (v: V::Vault) \\
         forall trace a of V forall trace b of V \\
         { always [0, 1] holds(v.l @ a <= 1 and v.l @ b <= 1) }",
    );
    let system = ModelSystem::new(world.subject().simulation).expect("subject admits");
    let seams = world.seams();
    let cancel = Cancel::new();
    let instance = instance();
    let work = OneTuple(std::cell::Cell::new(0));
    let mut product = HyperProduct::new(HyperInputs {
        systems: vec![&system; world.extra.clause.quantifiers().len()],
        instance: &instance,
        body: world.extra.evaluator_clause.formula(),
        profile: world.extra.evaluator_clause.profile(),
        sense: BodySense::Negated,
        letters: &seams,
        matcher: None,
        max_automaton_states: u64::MAX,
        meter: UNLIMITED,
        work_admission: &work,
        cancel: &cancel,
        copy_swap: None,
        key_generators: Vec::new(),
        constraint: None,
    })
    .expect("automaton admits");
    product.start().expect("initial product admits");
    assert_eq!(
        work.0.get(),
        3,
        "two component roots plus one initial tuple"
    );
    assert_eq!(system.generated_initial_count(), 2);
    let initial = product
        .initial_iter()
        .next()
        .expect("one initial state")
        .expect("initial state is infallible");
    assert!(product.successors(&initial).is_err());
    assert_eq!(
        work.0.get(),
        4,
        "the next grant is the first successor tuple"
    );
    assert_eq!(system.generated_initial_count(), 2);
    assert!(matches!(
        product.take_halt(),
        Some(fsl_eval::hyper::HyperProductHalt::Work(1))
    ));
}

#[trace("FR-184-AC-3")]
#[test]
fn hyper_initial_candidates_are_not_materialized_before_work_admission() {
    struct Work {
        admitted: std::cell::Cell<u64>,
        limit: u64,
    }

    impl HyperWorkAdmission for Work {
        fn admit_tuple(&self) -> Result<(), HyperAdmissionFailure> {
            let admitted = self.admitted.get();
            if admitted == self.limit {
                return Err(HyperAdmissionFailure::Work(1));
            }
            self.admitted.set(admitted + 1);
            Ok(())
        }
    }

    let world = World::new(
        Vault::Secure,
        false,
        &[(0, 0)],
        "hyper Bounded using ep over behaviours (v: V::Vault) \\
         forall trace a of V forall trace b of V \\
         { always [0, 1] holds(v.l @ a <= 1 and v.l @ b <= 1) }",
    );
    for (limit, expected_generated) in [(0, 0), (1, 1)] {
        let system = ModelSystem::new(world.subject().simulation).expect("subject admits");
        let seams = world.seams();
        let cancel = Cancel::new();
        let instance = instance();
        let work = Work {
            admitted: std::cell::Cell::new(0),
            limit,
        };
        let mut product = HyperProduct::new(HyperInputs {
            systems: vec![&system; world.extra.clause.quantifiers().len()],
            instance: &instance,
            body: world.extra.evaluator_clause.formula(),
            profile: world.extra.evaluator_clause.profile(),
            sense: BodySense::Negated,
            letters: &seams,
            matcher: None,
            max_automaton_states: u64::MAX,
            meter: UNLIMITED,
            work_admission: &work,
            cancel: &cancel,
            copy_swap: None,
            key_generators: Vec::new(),
            constraint: None,
        })
        .expect("automaton admits");
        assert!(
            product.start().is_err(),
            "limit {limit} cannot admit startup"
        );
        assert_eq!(system.generated_initial_count(), expected_generated);
        assert_eq!(work.admitted.get(), limit);
    }
}

/// Candidate keys are rejected by the request retention owner before staging.
#[trace("FR-184-AC-3")]
#[test]
fn hyper_product_admits_candidate_retention_before_staging() {
    struct NoRetention {
        admitted: std::cell::Cell<u64>,
        limit: std::cell::Cell<u64>,
    }

    impl HyperWorkAdmission for NoRetention {
        fn admit_tuple(&self) -> Result<(), HyperAdmissionFailure> {
            Ok(())
        }

        fn admit_retained(&self, _bytes: u64) -> Result<(), HyperAdmissionFailure> {
            let admitted = self.admitted.get();
            self.admitted.set(admitted + 1);
            if admitted < self.limit.get() {
                Ok(())
            } else {
                Err(HyperAdmissionFailure::Retained(0))
            }
        }
    }

    let world = World::new(
        Vault::Secure,
        false,
        &[(0, 0)],
        "hyper Bounded using ep over behaviours (v: V::Vault) \\
         forall trace a of V forall trace b of V \\
         { always [0, 1] holds(v.l @ a <= 1 and v.l @ b <= 1) }",
    );
    let system = ModelSystem::new(world.subject().simulation).expect("subject admits");
    let seams = world.seams();
    let cancel = Cancel::new();
    let instance = instance();
    let owner = NoRetention {
        admitted: std::cell::Cell::new(0),
        limit: std::cell::Cell::new(u64::MAX),
    };
    let mut product = HyperProduct::new(HyperInputs {
        systems: vec![&system; world.extra.clause.quantifiers().len()],
        instance: &instance,
        body: world.extra.evaluator_clause.formula(),
        profile: world.extra.evaluator_clause.profile(),
        sense: BodySense::Negated,
        letters: &seams,
        matcher: None,
        max_automaton_states: u64::MAX,
        meter: UNLIMITED,
        work_admission: &owner,
        cancel: &cancel,
        copy_swap: None,
        key_generators: Vec::new(),
        constraint: None,
    })
    .expect("automaton admits");
    product
        .start()
        .expect("initial tuple and candidate are admitted");
    owner.limit.set(owner.admitted.get());
    let initial = product
        .initial_iter()
        .next()
        .expect("one initial state")
        .expect("initial state is infallible");
    assert!(product.successors(&initial).is_err());
    assert!(matches!(
        product.take_halt(),
        Some(fsl_eval::hyper::HyperProductHalt::Retained(0))
    ));
}

/// Initial component keys are streamed and charged before their component
/// lists retain them; exact fit succeeds and one byte short stops the start.
#[trace("FR-126-AC-26", "FR-184-AC-3")]
#[test]
fn hyper_initial_component_retention_exact_fit_and_one_short() {
    struct RetainedBound {
        used: std::cell::Cell<u64>,
        bound: u64,
    }

    impl HyperWorkAdmission for RetainedBound {
        fn admit_tuple(&self) -> Result<(), HyperAdmissionFailure> {
            Ok(())
        }

        fn admit_retained(&self, bytes: u64) -> Result<(), HyperAdmissionFailure> {
            let next = self.used.get().saturating_add(bytes);
            if next > self.bound {
                Err(HyperAdmissionFailure::Retained(self.bound))
            } else {
                self.used.set(next);
                Ok(())
            }
        }
    }

    let world = World::new(
        Vault::Secure,
        false,
        &[(0, 0)],
        "hyper Bounded using ep over behaviours (v: V::Vault) \\\n         forall trace a of V forall trace b of V \\\n         { always [0, 1] holds(v.l @ a <= 1 and v.l @ b <= 1) }",
    );
    let system = ModelSystem::new(world.subject().simulation).expect("subject admits");
    let first_initial = system
        .initial_iter()
        .next()
        .expect("one initial candidate")
        .expect("initial candidate is valid");
    let (initial_key, _) = system
        .state_key(
            &first_initial,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .expect("initial key encodes");
    let expected_retained = u64::try_from(initial_key.len())
        .unwrap_or(u64::MAX)
        .saturating_mul(6)
        .saturating_add(48);
    let run = |bound| {
        let system = ModelSystem::new(world.subject().simulation).expect("subject admits");
        let seams = world.seams();
        let cancel = Cancel::new();
        let instance = instance();
        let owner = RetainedBound {
            used: std::cell::Cell::new(0),
            bound,
        };
        let mut product = HyperProduct::new(HyperInputs {
            systems: vec![&system; world.extra.clause.quantifiers().len()],
            instance: &instance,
            body: world.extra.evaluator_clause.formula(),
            profile: world.extra.evaluator_clause.profile(),
            sense: BodySense::Negated,
            letters: &seams,
            matcher: None,
            max_automaton_states: u64::MAX,
            meter: UNLIMITED,
            work_admission: &owner,
            cancel: &cancel,
            copy_swap: None,
            key_generators: Vec::new(),
            constraint: None,
        })
        .expect("automaton admits");
        let started = product.start().is_ok();
        let halt = product.take_halt();
        (started, owner.used.get(), halt)
    };

    let (started, exact, halt) = run(u64::MAX);
    assert!(started, "unlimited initial component list: {halt:?}");
    assert_eq!(exact, expected_retained, "fixed canonical R schedule");
    let (fits, paid, halt) = run(exact);
    assert!(fits, "exact R fit must start: {halt:?}");
    assert_eq!(paid, exact);
    let (short, paid, halt) = run(exact - 1);
    assert!(
        !short,
        "one byte short stops before initial retention: {halt:?}"
    );
    assert_eq!(paid, exact - 1);
    assert!(
        matches!(halt, Some(fsl_eval::hyper::HyperProductHalt::Retained(limit)) if limit == exact - 1)
    );
}

/// The seams to the vault world's atoms and `match` conjuncts: the clause's
/// checked nodes, evaluated through the one clause evaluator over the
/// world's package (FR-487).
pub(crate) struct Seams<'w> {
    world: &'w World,
    /// One system per alias of the clause: a trace ranges over its own model.
    systems: Vec<ModelSystem<'w>>,
}

impl<'w> Seams<'w> {
    /// The system of each trace variable, in quantifier order.
    pub(crate) fn per_trace(&self) -> Vec<&ModelSystem<'w>> {
        per_trace(&self.world.extra.clause, &self.systems)
    }
}

/// The system of each trace variable of `clause`, in quantifier order, out of
/// one system per alias.
pub(crate) fn per_trace<'s, 'w>(
    clause: &CheckedHyperClause,
    systems: &'s [ModelSystem<'w>],
) -> Vec<&'s ModelSystem<'w>> {
    clause
        .quantifiers()
        .iter()
        .map(|quantifier| {
            let slot = clause
                .identity()
                .aliases()
                .iter()
                .position(|alias| alias.as_str() == quantifier.model_alias())
                .expect("a quantifier names an alias of the clause");
            &systems[slot]
        })
        .collect()
}

impl HyperLetters for Seams<'_> {
    fn atom(
        &self,
        atom: filament_checked::model::temporal::FormulaNodeId,
        instance: &[ParameterBinding],
        states: &[&ModelSimState],
        meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        CheckedHyperLetters::new(
            &self.world.package,
            &self.world.extra.evaluator_clause,
            self.per_trace(),
        )
        .map_err(|_| AtomStop::Fault(InternalFault::new("hyper-world", "letters-admit")))?
        .atom(atom, instance, states, meter)
    }
}

/// Whether the operation text names `Vault::step`: the text is the canonical
/// document of the operation's declaration identity.
fn is_step(operation: &str) -> bool {
    operation.contains("/Vault/step\"")
}

/// The argument `i` of a `step` label: `Some` exactly when the step is a
/// `step`, and its integer.
pub(crate) fn input_of(label: &StepLabel<'_>) -> Option<i64> {
    match label {
        StepLabel::Operation(transition) if is_step(transition.operation()) => {
            let [argument] = transition.arguments() else {
                panic!("step takes one argument: {:?}", transition.arguments());
            };
            let value = argument
                .split("\"value\":\"")
                .nth(1)
                .and_then(|rest| rest.split('"').next())
                .unwrap_or_else(|| panic!("{argument} is not an integer"));
            Some(value.parse().expect("an integer input"))
        }
        _ => None,
    }
}

impl StepMatch for Seams<'_> {
    fn universal(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<MatchReading, MatchIncomplete> {
        CheckedStepMatch::new(&self.world.package, &self.world.extra.evaluator_clause)
            .universal(instance, steps, meter)
    }

    fn existential(
        &self,
        instance: &[ParameterBinding],
        steps: &[StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<MatchReading, MatchIncomplete> {
        CheckedStepMatch::new(&self.world.package, &self.world.extra.evaluator_clause)
            .existential(instance, steps, meter)
    }
}

/// The documents the unit of [`package_with_clause`] is checked against: the
/// vault's, and with `second` the same vault under the second model's package.
pub(crate) fn clause_documents(vault: Vault, second: bool) -> Vec<Vec<u8>> {
    let first = document(vault.busy(), false);
    let other = second.then(|| other_document(&first));
    std::iter::once(first).chain(other).collect()
}

/// The vault unit with `declaration` linked into its checked package, so the
/// package carries the clause's `hyperproperty` node. With `second` the unit
/// also selects the second model, which the clause does not name.
pub(crate) fn package_with_clause(vault: Vault, second: bool, declaration: &str) -> CheckedPackage {
    let documents = clause_documents(vault, second);
    let documents: Vec<&[u8]> = documents.iter().map(Vec::as_slice).collect();
    let text = unit_text(
        second.then_some(&[][..]),
        vault,
        false,
        &format!("{declaration}\n"),
    );
    let graph = declarations(&documents, &text)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{text}: the unit checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// ADR-023 section 1's `NonInterference`, with `match` when asked.
pub(crate) fn non_interference(matched: &str) -> String {
    format!(
        "hyper NonInterference using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace b of V {matched} \
         {{ always holds(v.l @ a = v.l @ b) }}"
    )
}

/// ADR-023 section 8.2's `Opaque`, with `conjuncts` added to its `match`.
pub(crate) fn opaque(conjuncts: &str) -> String {
    format!(
        "hyper Opaque using inf over behaviours (v: V::Vault) \
         forall trace a of V exists trace b of V \
         match {{ a.step.Vault::step.i = b.step.Vault::step.i{conjuncts} }} \
         {{ holds(v.h @ a != v.h @ b) and always holds(v.l @ a = v.l @ b) }}"
    )
}

/// The `match` of `NonInterference`: equal operations with equal inputs.
pub(crate) const EQUAL_INPUTS: &str =
    "match { a.step.op = b.step.op and a.step.Vault::step.i = b.step.Vault::step.i }";

/// The two initial states of ADR-023 section 8's vault, `(h, l)`.
pub(crate) const STARTS: [(i64, i64); 2] = [(0, 0), (1, 0)];

/// The product of `world`'s clause explored in full, for a test that reads
/// the retained graph itself: the graph, and the automaton's acceptance sets
/// as the states of the graph each holds.
pub(crate) struct Explored {
    pub(crate) graph: RetainedGraph<HyperState, HyperTransition, HyperFinding, HyperReconstruction>,
    pub(crate) accepting: Vec<Vec<usize>>,
    pub(crate) states: Vec<HyperState>,
}

/// The one instance of `NonInterference`'s object parameter `v`: the vault.
pub(crate) fn instance() -> [ParameterBinding; 1] {
    [ParameterBinding {
        parameter: "v".to_owned(),
        instance: ModelInstance {
            population: key("vaults"),
            key: KEY.to_owned(),
        },
    }]
}

impl World {
    /// Replay `counterexample` through the vault's system (FR-183).
    pub(crate) fn replay(
        &self,
        counterexample: &HyperCounterexample,
    ) -> Result<ModelTraceSettlement, ReplayRefusal> {
        self.replay_under(counterexample, DEFAULT_MAX_WITNESS_SET)
    }

    /// Replay `counterexample` with witness sets of at most `max_witness_set`
    /// members (FR-184).
    pub(crate) fn replay_under(
        &self,
        counterexample: &HyperCounterexample,
        max_witness_set: u64,
    ) -> Result<ModelTraceSettlement, ReplayRefusal> {
        let cancel = Cancel::new();
        let mut request = self.replay_request(&cancel);
        request.max_witness_set = max_witness_set;
        replay_hyper_trace_tuple(&request, counterexample)
    }

    /// Replay `counterexample` with replay's `identity.input_bytes` at `input_bytes`.
    pub(crate) fn replay_under_identity(
        &self,
        counterexample: &HyperCounterexample,
        input_bytes: u64,
    ) -> Result<ModelTraceSettlement, ReplayRefusal> {
        let cancel = Cancel::new();
        let mut request = self.replay_request(&cancel);
        request.identity.input_bytes = input_bytes;
        replay_hyper_trace_tuple(&request, counterexample)
    }

    /// Original native inputs of this world's authored checked claim.
    pub(crate) fn replay_request<'w, 'r>(
        &'w self,
        cancel: &'r Cancel,
    ) -> HyperReplayRequest<'w, 'r> {
        // One binding per object parameter, each to the vault of its alias.
        let instance = self
            .extra
            .clause
            .parameters()
            .iter()
            .map(|parameter| (parameter.name().to_owned(), KEY.to_owned()))
            .collect();
        HyperReplayRequest {
            subject: fsl_replay::CheckedProductSubject {
                subjects: self
                    .extra
                    .clause
                    .identity()
                    .aliases()
                    .iter()
                    .map(|_| {
                        let subject = self.subject();
                        fsl_replay::checked_subject(&subject.simulation, subject.proof_bounds)
                            .expect("the alias names its checked owner")
                    })
                    .collect(),
                claim: self
                    .extra
                    .clause
                    .occurrence()
                    .expect("authored claim occurrence")
                    .clone(),
                position_limit: u64::MAX,
            },
            instance,
            meter: UNLIMITED,
            max_witness_set: DEFAULT_MAX_WITNESS_SET,
            identity: Default::default(),
            max_states: u64::try_from(ModelCheckLimits::default().limits.max_states)
                .unwrap_or(u64::MAX),
            cancel,
            retained: None,
        }
    }

    /// Explore the self-composition product of the clause (FR-176) with the
    /// engine's own exploration, with no limit.
    pub(crate) fn explore(&self) -> Explored {
        let system = ModelSystem::new(self.subject().simulation).expect("the subject admits");
        let seams = self.seams();
        let cancel = Cancel::new();
        let instance = instance();
        let mut product = HyperProduct::new(HyperInputs {
            systems: vec![&system; self.extra.clause.quantifiers().len()],
            instance: &instance,
            body: self.extra.evaluator_clause.formula(),
            profile: self.extra.evaluator_clause.profile(),
            sense: BodySense::Negated,
            letters: &seams,
            matcher: (!self.extra.clause.mu_universal().is_empty())
                .then_some(&seams as &dyn StepMatch),
            max_automaton_states: u64::MAX,
            meter: UNLIMITED,
            work_admission: &fsl_eval::hyper::UNLIMITED_HYPER_WORK_ADMISSION,
            cancel: &cancel,
            copy_swap: None,
            key_generators: Vec::new(),
            constraint: None,
        })
        .expect("the negated body translates");
        product.start().expect("the initial states read");
        let exploration = retain(
            &product,
            ExplorationLimits {
                max_states: usize::MAX,
                max_transitions: usize::MAX,
            },
            IdentityLimits::default(),
            None,
            || false,
        )
        .expect("the keys encode");
        let states: Vec<_> = exploration
            .graph
            .states()
            .iter()
            .enumerate()
            .map(|(index, _)| {
                exploration
                    .graph
                    .state_at(&product, ProductStateId::from_index(index))
                    .expect("the retained product path replays")
            })
            .collect();
        let automaton = product.automaton();
        let accepting = (0..automaton.acceptance_set_count())
            .map(|set| {
                exploration
                    .graph
                    .states()
                    .iter()
                    .enumerate()
                    .filter(|(index, _)| {
                        matches!(&states[*index].property,
                            Property::After(at) if automaton.is_accepting_in(set, *at))
                    })
                    .map(|(index, _)| index)
                    .collect()
            })
            .collect();
        drop(automaton);
        Explored {
            graph: exploration.graph,
            accepting,
            states,
        }
    }
}

/// The witness-set product of `world`'s HP-3 clause explored in full: the
/// graph, and the number of states the safety automaton reached.
pub(crate) struct WitnessExplored {
    pub(crate) graph: RetainedGraph<HyperState, HyperTransition, HyperFinding, HyperReconstruction>,
    pub(crate) automaton_states: usize,
    pub(crate) states: Vec<HyperState>,
}

impl World {
    /// Explore the witness-set product of the clause (FR-177) with the
    /// engine's own exploration, with no limit.
    pub(crate) fn explore_witness(&self) -> WitnessExplored {
        let system = ModelSystem::new(self.subject().simulation).expect("the subject admits");
        let seams = self.seams();
        let cancel = Cancel::new();
        let instance = instance();
        let mut product = WitnessProduct::new(WitnessInputs {
            systems: vec![&system; self.extra.clause.quantifiers().len()],
            universal: fsl_semantics::source::hyper_universals(&self.extra.clause),
            instance: &instance,
            body: self.extra.evaluator_clause.formula(),
            profile: self.extra.evaluator_clause.profile(),
            letters: &seams,
            universal_match: (!self.extra.clause.mu_universal().is_empty())
                .then_some(&seams as &dyn StepMatch),
            existential_match: (!self.extra.clause.mu_existential().is_empty())
                .then_some(&seams as &dyn StepMatch),
            max_automaton_states: u64::MAX,
            max_witness_set: u64::MAX,
            meter: UNLIMITED,
            work_admission: &fsl_eval::hyper::UNLIMITED_HYPER_WORK_ADMISSION,
            cancel: &cancel,
        })
        .expect("the body translates to a safety automaton");
        product.start().expect("the initial states read");
        let exploration = retain(
            &product,
            ExplorationLimits {
                max_states: usize::MAX,
                max_transitions: usize::MAX,
            },
            IdentityLimits::default(),
            None,
            || false,
        )
        .expect("the keys encode");
        let states = exploration
            .graph
            .states()
            .iter()
            .enumerate()
            .map(|(index, _)| {
                exploration
                    .graph
                    .state_at(&product, ProductStateId::from_index(index))
                    .expect("the retained product path replays")
            })
            .collect();
        let automaton_states = product.automaton().reached_states();
        WitnessExplored {
            graph: exploration.graph,
            automaton_states,
            states,
        }
    }
}

impl Explored {
    /// The number of strongly connected components of the graph that hold a
    /// cycle through a state of every acceptance set, with no fairness
    /// constraint: ADR-023 section 8.1's accepting SCCs.
    pub(crate) fn accepting_components(&self) -> usize {
        let mut graph = Graph::new();
        let vertices: Vec<_> = self
            .graph
            .states()
            .iter()
            .map(|_| graph.add_vertex([]))
            .collect();
        for edge in self.graph.edges() {
            graph
                .add_edge(
                    vertices[edge.source.index()],
                    vertices[edge.target.index()],
                    EdgeLabel::Transition(Identity::new(0)),
                )
                .expect("both ends exist");
        }
        for set in &self.accepting {
            graph
                .add_acceptance_set(set.iter().map(|index| vertices[*index]))
                .expect("members exist");
        }
        let all: BTreeSet<Vertex> = graph.vertices().collect();
        analyze(&graph, &all, &[], &Cancel::new())
            .expect("the graph analyses")
            .iter()
            .filter(|analysis| *analysis.outcome() == FairnessOutcome::Fair)
            .count()
    }
}

/// The unit text (with `declaration` after the contracts), the domain
/// package and the one initial snapshot of a single vault `(h, l)`, as files
/// for a `native-analyze/1` request (FR-631).
pub(crate) fn request_files(
    vault: Vault,
    reset: bool,
    start: (i64, i64),
    declaration: &str,
) -> (String, Vec<u8>, Vec<u8>) {
    let document = document(vault.busy(), reset);
    let text = unit_text(None, vault, reset, &format!("{declaration}\n"));
    let mut snapshots = fsl_semantics::model::observation::DocumentProvision::new();
    snapshot(&mut snapshots, "s0", &[(KEY, start)], None, None);
    let bytes = snapshots.into_values().next().expect("one snapshot");
    (text, document, bytes)
}

/// A command subject with distinct snapshots for each initial high/low pair.
pub(crate) fn request_files_over_starts(
    vault: Vault,
    reset: bool,
    starts: &[(i64, i64)],
    declaration: &str,
) -> (String, Vec<u8>, Vec<Vec<u8>>) {
    let document = document(vault.busy(), reset);
    let text = unit_text(None, vault, reset, &format!("{declaration}\n"));
    let mut snapshots = fsl_semantics::model::observation::DocumentProvision::new();
    let references = starts
        .iter()
        .enumerate()
        .map(|(index, start)| {
            snapshot(
                &mut snapshots,
                &format!("s{index}"),
                &[(KEY, *start)],
                vault.busy().then_some(0),
                None,
            )
        })
        .collect::<Vec<_>>();
    let bytes = references
        .iter()
        .map(|reference| snapshots.get(reference).expect("initial snapshot").clone())
        .collect();
    (text, document, bytes)
}

/// [`request_files`] over two models: the vault under `V` and again under
/// `N` (`test/vault-other`), with the unit text, the two domain packages and
/// the one initial snapshot holding vault `(h, l)` in each.
pub(crate) fn two_model_request_files(
    start: (i64, i64),
    declaration: &str,
) -> (String, Vec<u8>, Vec<u8>, Vec<u8>) {
    let vault = Vault::Secure;
    let document = document(vault.busy(), false);
    let other = other_document(&document);
    let text = unit_text(Some(&other), vault, false, &format!("{declaration}\n"));
    let mut snapshots = fsl_semantics::model::observation::DocumentProvision::new();
    snapshot(
        &mut snapshots,
        "s0",
        &[(KEY, start)],
        None,
        Some(&[(KEY, start)]),
    );
    let bytes = snapshots.into_values().next().expect("one snapshot");
    (text, document, other, bytes)
}
