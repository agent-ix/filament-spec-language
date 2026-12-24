// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-391 (TC-1076): a state clause or a `holds` atom that names a
//! domain-package population, evaluated at S6a over the snapshot of its
//! observation; its read footprint; and the package emission that writes
//! its population reference (FR-322). The S3 half is `fsl-semantics`'s
//! `named_population`.

use crate::support::route;
use crate::RouteCopy as _;
use std::collections::BTreeMap;

use filament_checked::model::operation::OperationLookup;
use filament_checked::model::temporal::FormulaNode;
use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::{Outcome, Value};
use fsl_eval::value::{undefined_contract_code, CheckedPackageEvaluation};
use fsl_foundation::QualifiedName;
use fsl_package::emit;
use fsl_package::CheckedPackage;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::footprint::{derive_footprint, SymbolicLocation};
use fsl_semantics::model::observation::{
    admit_observations, admit_trace_snapshot, AdmissionFailure, AdmittedObservations, ClauseFacts,
    ClauseSelection, ClauseSelectionInput, DocumentRef, ObservationLimits, OperationFacts,
    Provisions, SelectedAnchor, SelectedObject,
};
use fsl_semantics::model::state::StateModel;
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

mod evaluator_closure_cases;
#[path = "../../../fsl-semantics/tests/support/named_population.rs"]
mod fixture;

use fixture::{checked, ident, key, PACKAGE};

/// A checked unit, its packages and the snapshots its tests add.
struct Unit {
    package: CheckedPackage,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    invocations: fsl_semantics::model::observation::DocumentProvision,
}

/// What a snapshot of the fixture lists: the counters (key and `v`), and
/// whether `counters` and `others` are listed `complete` (`None`: the
/// snapshot has no row for it); `link` makes the first counter reference the
/// `Other` `x`.
struct Listing<'c> {
    counters: &'c [(&'c str, i64)],
    complete: Option<bool>,
    others_complete: Option<bool>,
    link: bool,
}

/// A document's reference, by its canonical digest.
fn document_ref(label: &str) -> DocumentRef {
    DocumentRef {
        authority: "test".to_owned(),
        identity: label.to_owned(),
    }
}

fn identity(reference: &DocumentRef) -> Json {
    json!({"authority": reference.authority, "identity": reference.identity})
}

impl Unit {
    fn new(archive: bool, declarations: &str) -> Self {
        let checked = checked(archive, declarations);
        Self {
            package: CheckedPackage::link(checked.graph),
            packages: checked.packages,
            snapshots: BTreeMap::new(),
            invocations: BTreeMap::new(),
        }
    }

    fn model(&self) -> Json {
        json!({"identity": PACKAGE})
    }

    /// The invocation `label` of `Counter::bump` on the counter `a`, between
    /// `pre` and `post`.
    fn invocation(&mut self, label: &str, pre: &DocumentRef, post: &DocumentRef) -> DocumentRef {
        let reference = |reference: &DocumentRef| json!({"identity": identity(reference)});
        let bytes = serde_json::to_vec(&json!({
            "format": "filament.state.invocation/v1",
            "identity": {"authority": "test", "identity": label},
            "model": self.model(),
            "context": ident("Counter"),
            "operation": "bump",
            "self": {"population": ident("counters"), "key": "a"},
            "pre": reference(pre),
            "post": reference(post),
            "parameters": {},
            "result": null,
            "created": [],
            "deleted": [],
        }))
        .expect("the invocation serializes");
        let document = document_ref(label);
        self.invocations.insert(document.clone(), bytes);
        document
    }

    /// The invocation observation of the postcondition `name`.
    fn invoked(
        &self,
        name: &str,
        invocation: &DocumentRef,
    ) -> Result<AdmittedObservations, AdmissionFailure> {
        self.admit(
            name,
            ClauseSelectionInput::Invocation {
                invocation: invocation.clone(),
            },
        )
    }

    fn graph(&self) -> &SourceCheckedGraph {
        self.package.checker_record()
    }

    /// A snapshot `label` at `observation`: the counters `counters` (key and
    /// `v`), listed complete when `complete`, and the widget `w1`, the
    /// watcher `w` and no `Other`, each listed complete.
    fn snapshot(
        &mut self,
        label: &str,
        observation: &str,
        counters: &[(&str, i64)],
        complete: bool,
    ) -> DocumentRef {
        self.listed(
            label,
            observation,
            &Listing {
                counters,
                complete: Some(complete),
                others_complete: Some(true),
                link: false,
            },
        )
    }

    /// A snapshot `label` at `observation` listing `listing`, the widget
    /// `w1` and the watcher `w`.
    fn listed(&mut self, label: &str, observation: &str, listing: &Listing<'_>) -> DocumentRef {
        let counters: Vec<Json> = listing
            .counters
            .iter()
            .enumerate()
            .map(|(index, (key, v))| {
                let link = if listing.link && index == 0 {
                    json!({"present": {"reference": {"population": ident("others"), "key": "x"}}})
                } else {
                    json!({"absent": {}})
                };
                let fields = json!({"v": {"integer": v.to_string()}, "link": link});
                json!({"key": key, "type": ident("Counter"), "fields": fields})
            })
            .collect();
        let mut populations = Vec::new();
        if let Some(complete) = listing.complete {
            populations.push(
                json!({"population": ident("counters"), "complete": complete,
                "objects": counters}),
            );
        }
        populations.push(
            json!({"population": ident("widgets"), "complete": true, "objects": [
            {"key": "w1", "type": ident("Widget"), "fields": {}}]}),
        );
        populations.push(
            json!({"population": ident("watchers"), "complete": true, "objects": [
            {"key": "w", "type": ident("Watch"), "fields": {}}]}),
        );
        if let Some(complete) = listing.others_complete {
            populations.push(json!({"population": ident("others"), "complete": complete,
                "objects": []}));
        }
        let mut document = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": label},
            "observation": observation,
            "model": self.model(),
            "populations": populations,
        });
        if observation == "current" {
            document["anchor"] = json!({"kind": "handler", "name": "validate"});
        }
        let bytes = serde_json::to_vec(&document).expect("the snapshot serializes");
        let document = document_ref(label);
        self.snapshots.insert(document.clone(), bytes);
        document
    }

    /// The observations of the clause `name` selected by `input`.
    fn admit(
        &self,
        name: &str,
        input: ClauseSelectionInput,
    ) -> Result<AdmittedObservations, AdmissionFailure> {
        let clause = self
            .graph()
            .checked()
            .state_clause(name)
            .expect("the clause");
        let facts = ClauseFacts {
            identity: clause.identity().clone(),
            kind: clause.kind(),
            context: clause.context().clone(),
            operation: clause.operation().map(|operation| OperationFacts {
                declaring: operation.declaring().clone(),
                declaration: operation
                    .declaration()
                    .checked_copy(&route::bounds(), &route::builder(route::STORAGE_BYTES))
                    .expect("the route bounds admit the copy"),
            }),
            operations: self
                .graph()
                .scope()
                .operations()
                .checked_copy(&route::bounds(), &route::builder(route::STORAGE_BYTES))
                .expect("the route bounds admit the copy"),
            named_populations: fsl_semantics::source::state_clause_named_reads(clause),
            read_members: None,
        };
        admit_observations(
            self.graph().checked().model_selections(),
            self.graph().scope().types(),
            &facts,
            &self.packages,
            ModelNormalizationLimits::default(),
            &Provisions {
                snapshots: &self.snapshots,
                invocations: &self.invocations,
            },
            &ClauseSelection {
                name: name.to_owned(),
                input,
            },
            ObservationLimits::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
    }

    /// The pre-call observation of the precondition `name` with `self` the
    /// object `key` of `population`.
    fn pre_call(
        &self,
        name: &str,
        snapshot: &DocumentRef,
        (population, key): (&str, &str),
    ) -> Result<AdmittedObservations, AdmissionFailure> {
        self.admit(
            name,
            ClauseSelectionInput::PreCall {
                snapshot: snapshot.clone(),
                self_object: Some(SelectedObject {
                    population: fsl_semantics::model::key::PopulationKey::decode(ident(population)),
                    key: key.to_owned(),
                }),
                parameters: BTreeMap::new(),
            },
        )
    }

    /// The current observation of the invariant `name` with `self` the
    /// counter `key`.
    fn current(
        &self,
        name: &str,
        snapshot: &DocumentRef,
        key: &str,
    ) -> Result<AdmittedObservations, AdmissionFailure> {
        self.admit(
            name,
            ClauseSelectionInput::Current {
                snapshot: snapshot.clone(),
                anchor: SelectedAnchor {
                    kind: fsl_semantics::model::observation::AnchorKind::Handler,
                    name: "validate".to_owned(),
                },
                self_object: Some(SelectedObject {
                    population: fsl_semantics::model::key::PopulationKey::decode(ident("counters")),
                    key: key.to_owned(),
                }),
            },
        )
    }

    /// The outcome of the clause `name` over `observations`.
    fn evaluate(&self, name: &str, observations: &AdmittedObservations) -> FamilyOutcome<Value> {
        self.package
            .evaluate_clause(
                &QualifiedName::unqualified(
                    name,
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect("a name"),
                observations,
                &mut route::root(&route::bounds()),
            )
            .expect("the observations evaluate")
            .evaluation
            .outcome
    }

    /// The truth of the clause `name` over `observations`.
    fn holds(&self, name: &str, observations: &AdmittedObservations) -> bool {
        match self.evaluate(name, observations) {
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(holds))) => holds,
            other => panic!("{name} decides: {other:?}"),
        }
    }
}

/// The admission failure is FR-106's `Incomplete`
/// `incomplete_population`/`incomplete-scope`.
fn assert_incomplete(admitted: Result<AdmittedObservations, AdmissionFailure>) {
    let Err(AdmissionFailure::Incomplete(record)) = admitted else {
        panic!("an incomplete admission: {admitted:?}");
    };
    assert_eq!(
        (record.catalog.code(), record.catalog.cause()),
        ("incomplete_population", "incomplete-scope")
    );
}

const ROOM: &str = "pre Room using v on M::Counter::bump { \
                    forall(o in allInstances<M::Counter>(M::counters) : o.v < 2) }";
const SIZE: &str = "pre Size using v on M::Counter::bump { \
                    size(allInstances<M::Counter>(M::counters)) = 3 }";
const GROW: &str = "pre Grow using v on M::Widget::grow { \
                    forall(o in allInstances<M::Counter>(M::counters) : o.v < 2) }";
const OTHER: &str = "pre Others using v on M::Widget::grow { \
                     size(allInstances<M::Other>(M::counters)) = 0 }";

/// TC-1076 row 7 (FR-391-AC-5): the precondition of AC-1 decides over
/// exactly the snapshot's `a`, `b` and `c`; a `counters` not listed
/// `complete` is `Incomplete` `incomplete_population`/`incomplete-scope`
/// before evaluation, even when `self` is a widget; `allInstances<M::Other>`
/// over `counters`, which no member type covers, is FR-084's typed
/// incomplete result, `Undefined` with reason `incomplete-closure` naming
/// `Other`.
#[trace("TC-1076", "FR-391-AC-5", "FSpec-TC-198", "FSpec-FR-153-AC-12")]
#[test]
fn a_named_population_is_read_from_the_snapshot_of_the_clause_s_observation() {
    let mut unit = Unit::new(false, &format!("{ROOM}\n{SIZE}\n{GROW}\n{OTHER}"));
    let low = unit.snapshot("low", "pre", &[("a", 0), ("b", 1), ("c", 1)], true);
    let high = unit.snapshot("high", "pre", &[("a", 0), ("b", 1), ("c", 2)], true);
    let open = unit.snapshot("open", "pre", &[("a", 0), ("b", 1), ("c", 1)], false);
    let room = |snapshot| unit.pre_call("Room", snapshot, ("counters", "a"));
    assert!(unit.holds("Room", &room(&low).expect("admits")));
    assert!(
        !unit.holds("Room", &room(&high).expect("admits")),
        "c is read"
    );
    let size = unit
        .pre_call("Size", &low, ("counters", "a"))
        .expect("admits");
    assert!(unit.holds("Size", &size), "exactly a, b and c");

    let grow = |snapshot| unit.pre_call("Grow", snapshot, ("widgets", "w1"));
    assert!(unit.holds("Grow", &grow(&low).expect("admits")));
    assert!(!unit.holds("Grow", &grow(&high).expect("admits")));
    assert_incomplete(grow(&open));

    let others = unit
        .pre_call("Others", &low, ("widgets", "w1"))
        .expect("admits");
    let FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) =
        unit.evaluate("Others", &others)
    else {
        panic!("an undefined result");
    };
    let record = cause.undefined_record();
    assert_eq!(record.reason.as_str(), "incomplete-closure");
    assert_eq!(record.fields["queried_type"], ident("Other"));
}

/// FR-046-AC-6 (TC-128): a quantified query over a named population gives no
/// successful total when the population's completeness is missing or false,
/// when its row is absent, when `self` names a member the snapshot does not
/// list, or when `self` is not supplied; each is a typed admission failure
/// before evaluation, never an empty domain. The independently supplied
/// complete snapshot evaluates to the total of exactly its listed members.
#[trace("TC-128", "FR-046-AC-6")]
#[test]
fn an_incomplete_or_missing_population_gives_no_total_and_a_complete_one_does() {
    let mut unit = Unit::new(false, SIZE);
    let counters = [("a", 0), ("b", 1), ("c", 1)];
    let complete = unit.snapshot("complete", "pre", &counters, true);
    let open = unit.snapshot("open", "pre", &counters, false);
    let rowless = unit.listed(
        "rowless",
        "pre",
        &Listing {
            counters: &counters,
            complete: None,
            others_complete: Some(true),
            link: false,
        },
    );
    let short = unit.snapshot("short", "pre", &counters[..2], true);

    // The complete counterpart decides over exactly its three members.
    let total = unit
        .pre_call("Size", &complete, ("counters", "a"))
        .expect("the complete snapshot admits");
    assert!(unit.holds("Size", &total), "size is 3 over a, b and c");
    // A complete snapshot with one member fewer is a different total, not a
    // reconstruction of the missing member.
    let fewer = unit
        .pre_call("Size", &short, ("counters", "a"))
        .expect("the shorter complete snapshot admits");
    assert!(!unit.holds("Size", &fewer), "size is 2 over a and b");

    // Completeness false, and no row at all, never become an empty domain.
    assert_incomplete(unit.pre_call("Size", &open, ("counters", "a")));
    let Err(AdmissionFailure::Incomplete(record)) =
        unit.pre_call("Size", &rowless, ("counters", "a"))
    else {
        panic!("a snapshot without the population row is incomplete");
    };
    assert_eq!(record.catalog.code(), "incomplete_population");

    // A self object the complete snapshot does not list, and a missing self.
    let unknown = unit.pre_call("Size", &complete, ("counters", "zz"));
    assert!(
        matches!(unknown, Err(ref failure) if !matches!(failure, AdmissionFailure::Incomplete(_))),
        "an unlisted member is refused, not admitted: {unknown:?}"
    );
    let missing = unit.admit(
        "Size",
        ClauseSelectionInput::PreCall {
            snapshot: complete.clone(),
            self_object: None,
            parameters: BTreeMap::new(),
        },
    );
    assert!(missing.is_err(), "no self object admits no evaluation");
}

/// The symbolic footprint of `operation` on `object_type` in `unit`.
fn footprint(
    unit: &Unit,
    object_type: &str,
    operation: &str,
) -> fsl_semantics::model::footprint::SymbolicFootprint {
    let graph = unit.graph();
    let model = StateModel::new(
        graph.checked().model_selections(),
        crate::kernel::built(
            graph
                .scope()
                .types()
                .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage()),
        ),
        &unit.packages,
        ModelNormalizationLimits::default(),
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("model views");
    let identity = model
        .type_identity(&key(object_type))
        .expect("the type is declared");
    let Ok(OperationLookup::Declared {
        declaring,
        operation,
    }) = graph.scope().operations().resolve(
        graph.scope().types(),
        identity.clone(),
        operation,
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    else {
        panic!("{object_type} declares {operation}");
    };
    derive_footprint(
        graph,
        &model,
        identity,
        declaring,
        operation,
        &[],
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("a footprint derives")
}

/// TC-1076 row 8, the footprint half (FR-391-AC-6): `A` reads
/// `AnyMembership{counters}` and not `archive`'s, `B` the reverse, each
/// beside the receiver's own membership; FR-155-AC-2's precondition over
/// `counters` reads `AnyField{v}` and `AnyMembership{counters}`.
#[trace("TC-1076", "FR-391-AC-6", "TC-574", "FR-155-AC-2")]
#[test]
fn a_named_population_is_the_one_membership_read() {
    const A: &str = "pre A using v on M::Widget::grow { \
                     forall(o in allInstances<M::Counter>(M::counters) : true) }";
    const B: &str = "pre B using v on M::Widget::grow { \
                     forall(o in allInstances<M::Counter>(M::archive) : true) }";
    for (clause, read) in [(A, "counters"), (B, "archive")] {
        let grow = footprint(&Unit::new(true, clause), "Widget", "grow");
        let memberships: Vec<_> = grow
            .reads
            .iter()
            .filter_map(|location| match location {
                SymbolicLocation::AnyMembership { population } => Some(population.clone()),
                _ => None,
            })
            .collect();
        assert_eq!(memberships, [key(read)], "{clause}");
        assert!(
            grow.reads
                .iter()
                .any(|location| matches!(location, SymbolicLocation::Membership { .. })),
            "the receiver's own membership: {clause}"
        );
    }

    let unit = Unit::new(false, ROOM);
    let bump = footprint(&unit, "Counter", "bump");
    assert!(bump.reads.contains(&SymbolicLocation::AnyField {
        field: key("Counter/v")
    }));
    assert!(bump.reads.contains(&SymbolicLocation::AnyMembership {
        population: key("counters")
    }));
}

/// TC-1076 row 9, the evaluation half (FR-391-AC-7): the postcondition `P`,
/// the precondition `Q` and the invariant `Cap`, each over `M::counters`,
/// evaluate to the result of their `allInstances` spellings, and the `holds`
/// atom of `C` reads the observed snapshot. Over a `counters` not listed
/// `complete`, `P`, `Q` and `Cap` are `Incomplete` at admission, and so is
/// `C`'s trace, whose snapshots require the populations its `holds` atoms
/// name; over an environment admitted without that requirement the atom's
/// read itself stops `incomplete_population`/`incomplete-scope`.
#[trace("TC-1076", "FR-391-AC-7")]
#[test]
fn a_population_domain_evaluates_as_its_all_instances_spelling() {
    let mut unit = Unit::new(
        false,
        "bound B on M::counters [3]\n\
         post P using v on M::Counter::bump { forall(o in M::counters : o.v < 2) }\n\
         post PAll using v on M::Counter::bump { \
         forall(o in allInstances<M::Counter>(M::counters) : o.v < 2) }\n\
         invariant Seen using v on M::Widget at current { true }\n\
         pre Q using v on M::Counter::bump { exists(o in M::counters : o.v = 2) }\n\
         pre QAll using v on M::Counter::bump { \
         exists(o in allInstances<M::Counter>(M::counters) : o.v = 2) }\n\
         pre GrowQ using v on M::Widget::grow { exists(o in M::counters : o.v = 2) }\n\
         invariant Cap using v on M::Counter at current { \
         count(o in M::counters where o.v = 0) < 2 }\n\
         invariant CapAll using v on M::Counter at current { \
         size(filter(o in allInstances<M::Counter>(M::counters) : o.v = 0)) < 2 }\n\
         temporal C using t over (w: M::Watch) clock \"model-steps\" on origin { \
         eventually holds(forall(x in M::counters : x.v < 2)) }",
    );
    let shapes: [&[(&str, i64)]; 2] = [&[("a", 0), ("b", 2)], &[("a", 0), ("b", 0)]];
    for (index, counters) in shapes.into_iter().enumerate() {
        let pre = unit.snapshot(&format!("pre{index}"), "pre", counters, true);
        let post = unit.snapshot(&format!("post{index}"), "post", counters, true);
        let current = unit.snapshot(&format!("now{index}"), "current", counters, true);
        let invocation = unit.invocation(&format!("bump{index}"), &pre, &post);
        let p = unit.holds("P", &unit.invoked("P", &invocation).expect("P"));
        let p_all = unit.holds("PAll", &unit.invoked("PAll", &invocation).expect("PAll"));
        assert_eq!(p, p_all, "{counters:?}");
        assert_eq!(p, index == 1, "{counters:?}");
        let q = unit.holds(
            "Q",
            &unit.pre_call("Q", &pre, ("counters", "a")).expect("Q"),
        );
        let q_all = unit.holds(
            "QAll",
            &unit
                .pre_call("QAll", &pre, ("counters", "a"))
                .expect("QAll"),
        );
        assert_eq!(q, q_all, "{counters:?}");
        assert_eq!(q, index == 0, "{counters:?}");
        let cap = unit.holds("Cap", &unit.current("Cap", &current, "a").expect("Cap"));
        let cap_all = unit.holds(
            "CapAll",
            &unit.current("CapAll", &current, "a").expect("CapAll"),
        );
        assert_eq!(cap, cap_all, "{counters:?}");
        assert_eq!(cap, index == 0, "{counters:?}");

        // The `holds` atom over the current snapshot's objects.
        let observations = unit.current("Cap", &current, "a").expect("Cap");
        let objects = &observations.current.as_ref().expect("current").environment;
        assert!(
            matches!(
                holds_atom(&unit, objects),
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(holds)))
                    if holds == (index == 1)
            ),
            "{counters:?}"
        );
    }

    // Over a `counters` that is not `complete`, each is `Incomplete`.
    let counters: &[(&str, i64)] = &[("a", 0)];
    let pre = unit.snapshot("open-pre", "pre", counters, false);
    let post = unit.snapshot("open-post", "post", counters, false);
    let current = unit.snapshot("open-now", "current", counters, false);
    let invocation = unit.invocation("open-bump", &pre, &post);
    assert_incomplete(unit.invoked("P", &invocation));
    assert_incomplete(unit.pre_call("Q", &pre, ("counters", "a")));
    assert_incomplete(unit.pre_call("GrowQ", &pre, ("widgets", "w1")));
    assert_incomplete(unit.current("Cap", &current, "a"));
    // `C`'s trace: each snapshot requires the populations its `holds` atoms
    // name, so a trace over this one is `Incomplete` too.
    let complete = unit.snapshot("trace-now", "current", counters, true);
    let [clause] = unit.graph().checked().temporal_clauses() else {
        panic!("one temporal clause");
    };
    assert_eq!(named_populations(clause), [ident("counters")]);
    let trace = |snapshot: &DocumentRef| {
        admit_trace_snapshot(
            unit.graph().checked().model_selections(),
            unit.graph().scope().types(),
            &unit.packages,
            ModelNormalizationLimits::default(),
            &unit.snapshots,
            snapshot,
            ObservationLimits::default(),
            &named_populations(clause),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .map(|_| ())
    };
    trace(&complete).expect("a complete counters admits");
    let Err(AdmissionFailure::Incomplete(record)) = trace(&current) else {
        panic!("the trace over an incomplete counters is Incomplete");
    };
    assert_eq!(
        (record.catalog.code(), record.catalog.cause()),
        ("incomplete_population", "incomplete-scope")
    );
    // An environment admitted without that requirement (a clause that
    // names no population): the atom's read itself still stops.
    let seen = unit
        .admit(
            "Seen",
            ClauseSelectionInput::Current {
                snapshot: current,
                anchor: SelectedAnchor {
                    kind: fsl_semantics::model::observation::AnchorKind::Handler,
                    name: "validate".to_owned(),
                },
                self_object: Some(SelectedObject {
                    population: fsl_semantics::model::key::PopulationKey::decode(ident("widgets")),
                    key: "w1".to_owned(),
                }),
            },
        )
        .expect("Seen requires only widgets");
    let objects = &seen.current.as_ref().expect("current").environment;
    assert_refused_incomplete(holds_atom(&unit, objects));
}

/// The one temporal clause's `holds` atom over `objects`, with its `over`
/// bound to the watcher `w`.
fn holds_atom(
    unit: &Unit,
    objects: &fsl_semantics::model::object_environment::ObjectEnvironment,
) -> FamilyOutcome<Value> {
    holds_atom_metered(unit, objects, &mut route::root(&route::bounds()))
}

fn holds_atom_metered(
    unit: &Unit,
    objects: &fsl_semantics::model::object_environment::ObjectEnvironment,
    meter: &mut fsl_eval::context::EvalContext<'_>,
) -> FamilyOutcome<Value> {
    let [clause] = unit.graph().checked().temporal_clauses() else {
        panic!("one temporal clause");
    };
    let atom = clause
        .clause()
        .formula()
        .nodes()
        .iter()
        .position(|node| matches!(node, FormulaNode::Holds))
        .map(filament_checked::model::temporal::FormulaNodeId::from_arena_index)
        .expect("a holds atom");
    let watcher = objects
        .references()
        .iter()
        .find(|reference| reference.object().as_str() == "w")
        .expect("the watcher")
        .clone();
    unit.package
        .evaluate_holds(
            &fsl_eval::value::HoldsAtom::of_source(clause, atom).expect("a formula use"),
            Value::Reference(watcher),
            &[],
            objects,
            meter,
        )
        .expect("the atom evaluates")
        .outcome
}

/// The read of a named population the snapshot does not list `complete`
/// stops `incomplete_population`/`incomplete-scope` naming `counters`.
fn assert_refused_incomplete(outcome: FamilyOutcome<Value>) {
    let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) = outcome else {
        panic!("an incomplete population stops the read: {outcome:?}");
    };
    let code = cause.catalog_code();
    assert_eq!(
        (code.code(), code.cause()),
        ("incomplete_population", "incomplete-scope")
    );
    assert_eq!(
        cause.catalog_fields().expect("fields")["population"],
        ident("counters")
    );
}

/// SR-12229 FND-001 (FR-391-AC-5): a `counters` listed `complete` with no
/// objects is an empty domain: `forall` over it holds, `exists` does not,
/// and its `allInstances` has size 0.
#[trace("TC-1076", "FR-391-AC-5")]
#[test]
fn a_complete_population_with_no_objects_is_an_empty_domain() {
    let mut unit = Unit::new(
        false,
        &format!(
            "{GROW}\n{OTHER}\n\
             pre Some using v on M::Widget::grow {{ exists(o in M::counters : true) }}"
        ),
    );
    let empty = unit.snapshot("empty", "pre", &[], true);
    let admitted = |name| {
        unit.pre_call(name, &empty, ("widgets", "w1"))
            .expect("admits")
    };
    assert!(unit.holds("Grow", &admitted("Grow")));
    assert!(!unit.holds("Some", &admitted("Some")));
}

/// SR-12229 FND-004 (FR-106 "required population", FR-391 "Evaluation"):
/// the population a reference field of an object of a named population
/// names is required too, so a `counters` whose `a` links into an `others`
/// not listed `complete` is `Incomplete`; with `others` complete it admits.
#[trace("TC-1076", "FR-391-AC-5")]
#[test]
fn a_named_population_requires_the_populations_its_objects_reference() {
    let mut unit = Unit::new(false, GROW);
    let mut listed = |label, others_complete| {
        unit.listed(
            label,
            "pre",
            &Listing {
                counters: &[("a", 0)],
                complete: Some(true),
                others_complete: Some(others_complete),
                link: true,
            },
        )
    };
    let open = listed("linked-open", false);
    let closed = listed("linked-closed", true);
    assert_incomplete(unit.pre_call("Grow", &open, ("widgets", "w1")));
    let Err(AdmissionFailure::Refused(record)) = unit.pre_call("Grow", &closed, ("widgets", "w1"))
    else {
        panic!("a link to an absent object of a complete population dangles");
    };
    assert_eq!(record.catalog.code(), "dangling_reference");
}

/// FR-106's `Incomplete` `incomplete_population`/`cause` naming `population`.
fn assert_incomplete_cause(
    admitted: Result<AdmittedObservations, AdmissionFailure>,
    cause: &str,
    population: &str,
) {
    let Err(AdmissionFailure::Incomplete(record)) = admitted else {
        panic!("an incomplete admission: {admitted:?}");
    };
    assert_eq!(
        (record.catalog.code(), record.catalog.cause()),
        ("incomplete_population", cause)
    );
    assert_eq!(record.fields["population"], ident(population));
}

/// TC-1076 row 7b (FR-106-AC-67, FR-391-AC-5; FSpec FR-153-AC-14): a
/// snapshot with no row for a required population is `incomplete_population`/
/// `missing-required-artifact` naming it, a row not marked `complete` is
/// `incomplete-scope`, and with an unlisted required population and a listed
/// incomplete one the first in walk order is named with its own cause, each
/// with no collection; an environment admitted without that requirement
/// stops the atom's read with the same two causes; and an uncovered queried
/// type is FR-084's `incomplete-closure` result, reported at the contract
/// boundary as `incomplete_population`/`unclosed-subtypes`.
#[trace(
    "TC-1076",
    "FR-106-AC-67",
    "FR-391-AC-5",
    "FR-090-AC-21",
    "FR-406-AC-13",
    "FSpec-TC-198",
    "FSpec-FR-153-AC-14"
)]
#[test]
fn a_missing_row_an_open_extent_and_an_uncovered_subtype_each_have_their_own_cause() {
    let mut unit = Unit::new(
        false,
        &format!(
            "{GROW}\n{OTHER}\n\
             invariant Seen using v on M::Widget at current {{ true }}\n\
             temporal C using t over (w: M::Watch) clock \"model-steps\" on origin {{ \
             eventually holds(forall(x in M::counters : x.v < 2)) }}"
        ),
    );
    let mut listed = |label, observation, complete, others_complete, link| {
        unit.listed(
            label,
            observation,
            &Listing {
                counters: &[("a", 0)],
                complete,
                others_complete,
                link,
            },
        )
    };
    let missing = listed("missing", "pre", None, Some(true), false);
    let open = listed("open", "pre", Some(false), Some(true), false);
    let linked_missing = listed("linked-missing", "pre", Some(true), None, true);
    let both = listed("both", "pre", Some(false), None, true);
    let now_missing = listed("now-missing", "current", None, Some(true), false);
    let now_open = listed("now-open", "current", Some(false), Some(true), false);
    let grow = |snapshot: &DocumentRef| unit.pre_call("Grow", snapshot, ("widgets", "w1"));

    assert_incomplete_cause(grow(&missing), "missing-required-artifact", "counters");
    assert_incomplete_cause(grow(&open), "incomplete-scope", "counters");
    // `others` is required through `a`'s link and has no row.
    assert_incomplete_cause(grow(&linked_missing), "missing-required-artifact", "others");
    // `counters` (listed, incomplete) precedes the unlisted `others`.
    assert_incomplete_cause(grow(&both), "incomplete-scope", "counters");

    // The atom's own read over an environment that does not require
    // `counters`.
    for (snapshot, cause) in [
        (now_missing, "missing-required-artifact"),
        (now_open, "incomplete-scope"),
    ] {
        let seen = unit
            .admit(
                "Seen",
                ClauseSelectionInput::Current {
                    snapshot,
                    anchor: SelectedAnchor {
                        kind: fsl_semantics::model::observation::AnchorKind::Handler,
                        name: "validate".to_owned(),
                    },
                    self_object: Some(SelectedObject {
                        population: fsl_semantics::model::key::PopulationKey::decode(ident(
                            "widgets",
                        )),
                        key: "w1".to_owned(),
                    }),
                },
            )
            .expect("Seen requires only widgets");
        let objects = &seen.current.as_ref().expect("current").environment;
        let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(refused)) =
            holds_atom(&unit, objects)
        else {
            panic!("the read stops with no collection ({cause})");
        };
        let code = refused.catalog_code();
        assert_eq!(
            (code.code(), code.cause()),
            ("incomplete_population", cause)
        );
        assert_eq!(
            refused.catalog_fields().expect("fields")["population"],
            ident("counters")
        );
    }

    let complete = unit.snapshot("complete", "pre", &[("a", 0)], true);
    let others = unit
        .pre_call("Others", &complete, ("widgets", "w1"))
        .expect("admits");
    let FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) =
        unit.evaluate("Others", &others)
    else {
        panic!("an undefined result with no collection");
    };
    let reason = cause.undefined_record().reason;
    assert_eq!(reason.as_str(), "incomplete-closure");
    let code = undefined_contract_code(reason).expect("a contract-boundary code");
    assert_eq!(
        (code.code(), code.cause()),
        ("incomplete_population", "unclosed-subtypes")
    );
}

/// FR-391 "Typing" and "Evaluation" over `lookup<T>(M::P, r)`: a present
/// reference is found; a `T` no member type of the population covers is
/// FR-084's typed incomplete result.
#[trace("TC-1076")]
#[test]
fn a_named_lookup_finds_a_member_and_an_uncovered_type_is_incomplete() {
    let mut unit = Unit::new(
        false,
        "pre Found using m on M::Counter::bump { \
         lookup<M::Counter>(M::counters, self) absent refused = self }\n\
         pre Undefined using m on M::Counter::bump { \
         lookup<M::Counter>(M::counters, self) absent undefined = self }\n\
         pre Uncovered using m on M::Widget::grow { \
         lookup<M::Widget>(M::counters, self) absent refused = self }",
    );
    let pre = unit.snapshot("pre", "pre", &[("a", 0), ("b", 1)], true);
    assert!(unit.holds(
        "Found",
        &unit
            .pre_call("Found", &pre, ("counters", "a"))
            .expect("Found")
    ));
    assert!(unit.holds(
        "Undefined",
        &unit
            .pre_call("Undefined", &pre, ("counters", "a"))
            .expect("Undefined")
    ));
    let uncovered = unit
        .pre_call("Uncovered", &pre, ("widgets", "w1"))
        .expect("Uncovered");
    let FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) =
        unit.evaluate("Uncovered", &uncovered)
    else {
        panic!("an undefined result");
    };
    assert_eq!(
        cause.undefined_record().reason.as_str(),
        "incomplete-closure"
    );
}

/// The `relation`/`population` nodes of an emitted package, as the node's
/// owning declaration identity.
fn population_references(unit: &Unit) -> Vec<String> {
    let emission = emit(
        &unit.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("the package emits");
    assert!(emission.omitted().is_empty(), "{:?}", emission.omitted());
    let wire: Json = serde_json::from_slice(emission.package().bytes()).expect("the wire is JSON");
    let mut owners: Vec<String> = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("nodes")
        .iter()
        .filter(|node| node["node_tag"] == "relation" && node["semantic_form"] == "population")
        .map(|node| node["owner"]["node"].as_str().expect("an owner").to_owned())
        .collect();
    owners.sort();
    owners
}

/// TC-1076 row 8, the emission half (FR-391-AC-6): `A` and `B` reference two
/// population nodes, `C` the same node as `A`, so the package holds one
/// `relation`/`population` node per declared population read.
#[trace("TC-1076", "FR-391-AC-6")]
#[test]
fn a_named_population_is_emitted_once_per_declared_population_read() {
    let unit = Unit::new(
        true,
        "pre A using v on M::Widget::grow { \
         forall(o in allInstances<M::Counter>(M::counters) : true) }\n\
         pre B using v on M::Widget::grow { \
         forall(o in allInstances<M::Counter>(M::archive) : true) }\n\
         pre C using v on M::Widget::grow { \
         forall(o in allInstances<M::Counter>(M::counters) : true) }",
    );
    assert_eq!(
        population_references(&unit),
        [ident("archive"), ident("counters")]
    );
}

/// TC-1076 row 8 (FR-391-AC-6): a unit whose only population reference is
/// in a `holds` atom emits it too.
#[trace("TC-1076", "FR-391-AC-6")]
#[test]
fn a_holds_atom_naming_a_population_is_emitted() {
    let unit = Unit::new(
        false,
        "temporal C using t over (w: M::Watch) clock \"model-steps\" on origin { \
         eventually holds(forall(x in M::counters : x.v < 2)) }",
    );
    assert_eq!(population_references(&unit), [ident("counters")]);
}

/// TC-136 H3: an existing non-holds formula node and an index valid only in
/// a larger clause both fault with the rejected node's exact identity before
/// evaluation and leave the meter unchanged.
#[trace("TC-136")]
#[test]
fn invalid_holds_handles_fault_without_spending_the_meter() {
    let mut unit = Unit::new(false,
        "temporal C using t over (w: M::Watch) clock \"model-steps\" on origin { eventually holds(true) }");
    let larger = Unit::new(false,
        "temporal C using t over (w: M::Watch) clock \"model-steps\" on origin { eventually always eventually holds(true) }");
    let snapshot = unit.snapshot("holds-handles", "current", &[], true);
    let [clause] = unit.graph().checked().temporal_clauses() else {
        panic!("one temporal clause")
    };
    let [larger_clause] = larger.graph().checked().temporal_clauses() else {
        panic!("one larger clause")
    };
    let formula = clause.clause().formula();
    let non_holds =
        filament_checked::model::temporal::FormulaNodeId::from_arena_index(formula.root().index());
    assert!(!matches!(
        formula.nodes()[non_holds.index()],
        FormulaNode::Holds
    ));
    let larger_formula = larger_clause.clause().formula();
    let beyond = filament_checked::model::temporal::FormulaNodeId::from_arena_index(
        larger_formula.nodes().len() - 1,
    );
    assert!(beyond.index() >= formula.nodes().len());
    let valid = formula
        .nodes()
        .iter()
        .position(|node| matches!(node, FormulaNode::Holds))
        .map(filament_checked::model::temporal::FormulaNodeId::from_arena_index)
        .expect("one holds atom");
    let (objects, _) = admit_trace_snapshot(
        unit.graph().checked().model_selections(),
        unit.graph().scope().types(),
        &unit.packages,
        ModelNormalizationLimits::default(),
        &unit.snapshots,
        &snapshot,
        ObservationLimits::default(),
        &[],
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the complete watcher snapshot admits");
    let over = Value::Reference(
        objects
            .references()
            .iter()
            .find(|reference| reference.object().as_str() == "w")
            .expect("the watcher")
            .clone(),
    );
    // FR-940: the atom is named by its formula use; the root is a use that
    // is no `holds` atom, and the larger clause's last use is past this one.
    let non_holds =
        fsl_eval::value::HoldsAtom::of_source(clause, non_holds).expect("the root is a use");
    let beyond = fsl_eval::value::HoldsAtom {
        clause: clause.identity().clone(),
        position: fsl_eval::value::HoldsAtom::of_source(larger_clause, beyond)
            .expect("the larger clause uses its last node")
            .position,
    };
    assert!(beyond.position >= formula.nodes().len());
    for atom in [non_holds, beyond] {
        let meter_bounds = route::bounds();
        let mut meter = route::root(&meter_bounds);
        let result =
            unit.package
                .evaluate_holds(&atom, over.route_copy(), &[], &objects, &mut meter);
        let filament_eval::CallFailure::Fault(fault) =
            result.expect_err("invalid atom must not yield an Evaluation")
        else {
            panic!("an invalid holds atom must return a typed fault");
        };
        assert_eq!(fault.stage(), "S6a");
        assert_eq!(fault.invariant(), "holds-atom-resolved-by-clause");
        assert_eq!(fault.named(), &[("position", atom.position.to_string())]);
    }
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let result = unit
        .package
        .evaluate_holds(
            &fsl_eval::value::HoldsAtom::of_source(clause, valid).expect("a formula use"),
            over.route_copy(),
            &[],
            &objects,
            &mut meter,
        )
        .expect("the selected valid holds atom evaluates");
    assert!(matches!(
        result.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
    ));
}

/// The declaration identities of the populations the clause's `holds` atoms,
/// guard and captures name (FR-391), ascending and each once.
fn named_populations(
    clause: &filament_checked::model::temporal::CheckedTemporalClauseNode,
) -> Vec<String> {
    use fsl_semantics::source::NodeWalk;
    let mut named: Vec<String> = clause
        .conditions()
        .values()
        .map(|(body, _)| body)
        .chain(clause.guard().map(|(body, _)| body))
        .chain(clause.captures().iter().map(|(body, _)| body))
        .flat_map(|body| body.root().descendants())
        .filter_map(|node| match node.kind() {
            filament_checked::NodeKind::NamedPopulation { population, .. } => {
                Some(population.node.clone())
            }
            _ => None,
        })
        .collect();
    named.sort();
    named.dedup();
    named
}
