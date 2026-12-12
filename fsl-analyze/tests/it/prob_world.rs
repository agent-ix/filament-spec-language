// SPDX-License-Identifier: AGPL-3.0-or-later
#![allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
//! The probabilistic models of FR-196's tests (TC-631, TC-641, TC-630): each
//! a `test/<name>` domain package with one object type in one population
//! over the universe `{<key>}`, a unit selecting it as `M` that writes its
//! contracts, FR-185 declarations and claims, and one initial snapshot.
//!
//! The models are ADR-024 §7's and ADR-028 §15's. `Service`'s `phase` is
//! `Int[0, 2]` (`0` Idle, `1` Busy, `2` Done), its `d` is `Int[1, 12]` and
//! its `outcome` a Boolean `ok`. Quantity-valued probabilistic tests use a
//! variant whose `d` parameter is typed by the declared `ms` unit.

use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeMap;

use crate::shared_world::{self, write_snapshot, ModelDocuments, OperationClauses, UnitSource};
use filament_checked::model::probabilistic::CheckedProbabilisticClaim;
use filament_checked::model::probabilistic::CheckedReward;
use filament_exact::{Integer, ScalarLimits, Value};
use filament_semantic_value::checking::CheckingLimits;
use fsl_analyze::exact_probabilistic::{ExactProbLimits, ProductRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{ExpansionLimits, ModelSimulationRequest, PopulationUniverse};
use fsl_eval::value::S6aRewardEvaluator;
use fsl_package::CheckedPackage;
use fsl_replay::ModelCheckLimits;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{PackageDeclarations, SemanticCheckRefusal};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::meaning;
use fsl_semantics::model::observation::{declared_type_universe_for, ObservationLimits};
use fsl_semantics::model::reward::{RewardEvaluationFailure, RewardEvaluator};
use serde_json::{json, Value as Json};

/// Native fixture operations borrowing the producer's original accounting scope.
pub(crate) struct NativeProbabilityOperations;

impl fsl_analyze::exact_probabilistic::route::ProbabilityOperations
    for NativeProbabilityOperations
{
    type Admission<'a> = NativeProbabilityAdmission<'a>;

    fn admission<'a>(
        &self,
        meter: &'a mut filament_exact::Meter,
        storage: &'a mut u64,
        storage_bound: u64,
        cancel: &'a filament_exact::Cancel,
    ) -> Self::Admission<'a> {
        NativeProbabilityAdmission::new(fsl_replay::ProbabilityKeyAdmission::new(
            meter,
            storage,
            storage_bound,
            cancel,
        ))
    }
}

/// Native operations on an existing probability admission. This adapter owns
/// neither a replacement meter nor a replacement cumulative storage count.
pub(crate) struct NativeProbabilityAdmission<'a>(fsl_replay::ProbabilityKeyAdmission<'a>);

impl<'a> NativeProbabilityAdmission<'a> {
    pub(crate) fn new(admission: fsl_replay::ProbabilityKeyAdmission<'a>) -> Self {
        Self(admission)
    }
}

impl filament_exact::Reservation for NativeProbabilityAdmission<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        filament_exact::Reservation::reserve(&mut self.0, bytes)
    }
}

impl filament_canonical::Reservation for NativeProbabilityAdmission<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        filament_canonical::Reservation::reserve(&mut self.0, bytes)
    }
}

impl filament_exact::IntegerDecimalBudget for NativeProbabilityAdmission<'_> {
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        filament_exact::IntegerDecimalBudget::work(&mut self.0, units)
    }
}

impl fsl_eval::simulation::model::ModelKeyBudget for NativeProbabilityAdmission<'_> {
    fn permit_key_allocation(
        &mut self,
        requested: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        fsl_eval::simulation::model::ModelKeyBudget::permit_key_allocation(&mut self.0, requested)
    }

    fn initialize_key_storage(
        &mut self,
        initialized_bytes: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        fsl_eval::simulation::model::ModelKeyBudget::initialize_key_storage(
            &mut self.0,
            initialized_bytes,
        )
    }

    fn preserve_key_failure(
        &mut self,
        original: fsl_eval::simulation::model::ModelKeyError,
    ) -> fsl_eval::simulation::model::ModelKeyError {
        fsl_eval::simulation::model::ModelKeyBudget::preserve_key_failure(&mut self.0, original)
    }

    fn integer(
        &mut self,
        value: &filament_exact::Integer,
    ) -> Result<(), filament_exact::ReservationDenied> {
        fsl_eval::simulation::model::ModelKeyBudget::integer(&mut self.0, value)
    }

    fn owned_storage(
        &mut self,
        units: u128,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        fsl_eval::simulation::model::ModelKeyBudget::owned_storage(&mut self.0, units)
    }
}

impl fsl_eval::simulation::model::ModelRestoreBudget for NativeProbabilityAdmission<'_> {
    fn meter(&mut self) -> &mut filament_exact::Meter {
        fsl_eval::simulation::model::ModelRestoreBudget::meter(&mut self.0)
    }
}

impl<'a> fsl_analyze::exact_probabilistic::route::ProbabilityFunding<'a>
    for NativeProbabilityAdmission<'a>
{
    fn cancel(&self) -> &'a filament_exact::Cancel {
        self.0.cancel()
    }

    fn check_storage(&mut self, bytes: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.0.check_storage(bytes)
    }

    fn reserve_storage(&mut self, bytes: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.0.reserve_storage(bytes)
    }

    fn read_identity(
        &mut self,
        bytes: &[u8],
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<filament_canonical::Document, fsl_eval::simulation::model::ModelKeyError> {
        self.0.read_identity(bytes, identity)
    }

    fn refusal(
        &mut self,
        error: fsl_eval::simulation::model::ModelKeyError,
    ) -> fsl_replay::ProbabilityDocumentError {
        self.0.refusal(error)
    }

    fn expansion_refusal(
        &mut self,
        error: fsl_eval::simulation::model::ModelKeyExpansionError,
    ) -> fsl_replay::ProbabilityDocumentError {
        self.0.expansion_refusal(error)
    }
}

impl<'a> fsl_analyze::exact_probabilistic::route::FundedProbability<'a>
    for NativeProbabilityAdmission<'a>
{
    fn encode_identity(
        &mut self,
        value: &impl filament_canonical::Encode,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<Vec<u8>, fsl_eval::simulation::model::ModelKeyError> {
        self.0.encode_identity(value, identity)
    }

    fn digital_key_with_delay(
        &mut self,
        input: fsl_replay::DigitalProductKeyInput,
        unit: &filament_exact::NodeKey,
        true_sum: &filament_exact::Rational,
        total_sum: &filament_exact::Rational,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<fsl_replay::ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        let cancel = self.0.cancel();
        fsl_replay::digital_probability_product_key_with_delay(
            input,
            unit,
            true_sum,
            total_sum,
            identity,
            &mut self.0,
            cancel,
        )
    }

    fn general_region_key(
        &mut self,
        key: &fsl_replay::RegionKey,
        control: &fsl_replay::GeneralLongRunControl,
        pending: Option<&[u8]>,
        model: &[u8],
        clocks: &[Vec<u8>],
        binding: Option<&filament_exact::ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<fsl_replay::ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        let cancel = self.0.cancel();
        key.encode_general_from_canonical_with_budget(
            control,
            pending,
            model,
            clocks,
            binding,
            unit,
            identity,
            &mut self.0,
            cancel,
        )
    }

    fn clone_general_control(
        &mut self,
        control: &fsl_replay::GeneralLongRunControl,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<fsl_replay::GeneralLongRunControl, fsl_eval::simulation::model::ModelKeyError> {
        let cancel = self.0.cancel();
        control.clone_with_budget(identity, &mut self.0, cancel)
    }
}

/// Cancel a request at its first dense elimination poll, after row conversion.
pub(crate) fn assert_dense_elimination_cancelled(request: ProductRequest<'_>) {
    use filament_exact::{Cancel, CancelCause};
    use fsl_analyze::analyze::settle_exact_engine_report;
    use fsl_analyze::exact_probabilistic::polling_dense_elimination;
    use fsl_replay::{IncompleteCause, TerminalValue};
    use std::sync::{Arc, OnceLock};

    let slot = Arc::new(OnceLock::<Cancel>::new());
    let observer = Arc::downgrade(&slot);
    let cancel = Cancel::observing(move || {
        if polling_dense_elimination() {
            if let Some(handle) = observer.upgrade().and_then(|slot| slot.get().cloned()) {
                handle.cancel(CancelCause::Requested);
            }
        }
    });
    slot.set(cancel.clone()).expect("the handle is set once");
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = settle_exact_engine_report(request, &mut output_owner, &cancel)
        .expect("the declared exact request admits terminal settlement");
    let terminal = record
        .terminal()
        .unwrap_or_else(|| panic!("cancellation must settle: {:?}", record.settlement));
    assert_eq!(cancel.tripped(), Some(CancelCause::Requested));
    assert!(matches!(
        terminal.value(),
        TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested,
        })
    ));
}

/// The native Boolean type reference.
pub(crate) const BOOLEAN: &str = "ix://filament/native/Boolean";

/// One operation: its name, its parameters as `(name, type reference)` and
/// the fields its frame lets it write.
pub(crate) struct Operation {
    pub(crate) name: &'static str,
    pub(crate) parameters: Vec<(&'static str, String)>,
    pub(crate) modifies: Vec<&'static str>,
    /// Whether the frame lets it delete the object.
    pub(crate) deletes: bool,
}

/// One fixture model.
pub(crate) struct Model {
    /// The domain package's identity, `test/<name>`.
    pub(crate) package: &'static str,
    /// The object type's name.
    pub(crate) object: &'static str,
    /// The population's name.
    pub(crate) population: &'static str,
    /// The one object's key.
    pub(crate) key: &'static str,
    /// Bounded integer types: name, lower, upper.
    pub(crate) integers: Vec<(&'static str, i64, i64)>,
    /// The object type's fields: name and type reference.
    pub(crate) fields: Vec<(&'static str, String)>,
    /// The object type's operations.
    pub(crate) operations: Vec<Operation>,
    /// The unit's declarations after the model selection.
    pub(crate) body: String,
    /// The initial object's field values, as snapshot JSON.
    pub(crate) initial: Json,
}

impl Model {
    fn time_profile(&self) -> &'static str {
        if self
            .fields
            .iter()
            .any(|(_, reference)| reference == "ix://filament/native/Clock")
        {
            "profile t = \"filament.temporal.complete/v1\";\n"
        } else {
            ""
        }
    }

    /// The unit that selects this model as `M` and the model's domain
    /// package document, as a compile request reads them from files.
    pub(crate) fn unit_and_document(&self) -> (String, Vec<u8>) {
        self.unit_and_document_with_frames(false, false)
    }

    /// The same unit with receiver-scoped operation frames and an explicitly
    /// non-symmetric population, for multi-object probabilistic fixtures.
    pub(crate) fn unit_and_receiver_scoped_document(&self) -> (String, Vec<u8>) {
        self.unit_and_document_with_frames(false, true)
    }

    fn unit_and_document_with_frames(
        &self,
        symmetric: bool,
        receiver_scoped: bool,
    ) -> (String, Vec<u8>) {
        let time_profile = self.time_profile();
        let unit = format!(
            "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\n\
             profile ev = \"filament.temporal.event-position.false-extension/v1\";\n\
             profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             {time_profile}model M = \"{}\";\n{}\n",
            self.package, self.body
        );
        (unit, self.document_with_frames(symmetric, receiver_scoped))
    }

    /// The identity of `suffix` in this package.
    pub(crate) fn ident(&self, suffix: &str) -> String {
        format!("ix://{}/{suffix}", self.package)
    }

    fn origin(identity: &str) -> Json {
        json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
            "inputIdentities": [identity]}})
    }

    fn definition(&self, name: &str, kind: &str, members: Json) -> Json {
        let identity = self.ident(name);
        let mut node = json!({
            "identity": identity, "displayName": identity,
            "kind": {"module": self.package, "name": kind}, "roles": [],
            "origin": Self::origin(&identity), "constraints": [], "extensions": [],
            "unknownPolicy": "reject",
        });
        for (key, value) in members.as_object().expect("members") {
            node[key] = value.clone();
        }
        node
    }

    fn integer_type(&self, name: &str, lower: i64, upper: i64) -> Json {
        let identity = self.ident(name);
        let constraint = |keyword: &str, value: i64| {
            json!({
                "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
                "operands": {"value": value.to_string()}, "appliesTo": "ix://filament/native/Integer",
                "diagnosticCode": format!("bound.{keyword}"), "origin": Self::origin(&identity),
            })
        };
        self.definition(
            name,
            "value_type",
            json!({"scalar": "integer",
                "constraints": [constraint("min", lower), constraint("max", upper)]}),
        )
    }

    fn typed(identity: String, name: &str, type_ref: &str) -> Json {
        json!({
            "identity": identity.clone(), "name": name, "typeRef": type_ref,
            "presence": "required", "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false,
                "unique": type_ref != "ix://filament/native/Clock"},
            "origin": Self::origin(&identity),
        })
    }

    fn operation(&self, operation: &Operation, receiver_scoped: bool) -> Json {
        let identity = self.ident(&format!("{}/{}", self.object, operation.name));
        let parameters: Vec<Json> = operation
            .parameters
            .iter()
            .map(|(name, type_ref)| Self::typed(format!("{identity}/{name}"), name, type_ref))
            .collect();
        let modifies: Vec<String> = operation
            .modifies
            .iter()
            .map(|field| self.ident(&format!("{}/{field}", self.object)))
            .collect();
        let deletes = if operation.deletes {
            vec![self.ident(self.object)]
        } else {
            vec![]
        };
        // A receiver-scoped frame lets the operation write its receiver's
        // fields only, so a population of several objects keeps the others.
        let frame = if receiver_scoped {
            json!({"modifies": [], "modifies_receiver": modifies, "creates": [],
                "deletes": deletes})
        } else {
            json!({"modifies": modifies, "creates": [], "deletes": deletes})
        };
        json!({
            "identity": identity, "name": operation.name, "params": parameters,
            "pre": [], "post": [],
            "origin": {"source": {"sourceIdentity": self.ident("spec"), "path": "spec.fspec",
                "startLine": 1, "startColumn": 1}},
            "frame": frame,
        })
    }

    /// The domain package document.
    pub(crate) fn document(&self, symmetric: bool) -> Vec<u8> {
        self.document_with_frames(symmetric, symmetric)
    }

    fn document_with_frames(&self, symmetric: bool, receiver_scoped: bool) -> Vec<u8> {
        let mut kinds = vec![
            ("object_type", meaning::OBJECT_TYPE),
            ("population", meaning::POPULATION),
        ];
        if !self.integers.is_empty() {
            kinds.push(("value_type", meaning::VALUE_TYPE));
        }
        let constructs: Vec<Json> = kinds
            .into_iter()
            .map(|(name, meaning)| {
                json!({"kind": {"module": self.package, "name": name}, "moduleVersion": "1.0.0",
                "construct": {"identity": "none", "shape": "record", "members": {},
                    "meaning": meaning}})
            })
            .collect();
        let fields: Vec<Json> = self
            .fields
            .iter()
            .map(|(name, type_ref)| {
                Self::typed(
                    self.ident(&format!("{}/{name}", self.object)),
                    name,
                    type_ref,
                )
            })
            .collect();
        let mut types: Vec<Json> = self
            .integers
            .iter()
            .map(|(name, lower, upper)| self.integer_type(name, *lower, *upper))
            .collect();
        types.push(self.definition(
            self.object,
            "object_type",
            json!({
                "supertypes": [], "fields": fields,
                "operations": self.operations.iter().map(|operation| self.operation(operation, receiver_scoped))
                    .collect::<Vec<_>>(),
                "relationships": [],
            }),
        ));
        let population = self.ident(self.population);
        json!({
            "contractVersion": "2.0.0",
            "canonicalization": {"algorithm": "rfc8785-v1"},
            "source": {"identity": self.ident("spec"), "version": "1.0.0",
                "dialect": "spec-bundle"},
            "package": {"identity": self.package, "version": "1.0.0",
                "mappingVersions": [], "profileVersions": []},
            "occurrences": [], "extensions": [],
            "constructs": constructs,
            "types": types,
            "populations": [{
                "identity": population, "displayName": population,
                "kind": {"module": self.package, "name": "population"},
                "members": [self.ident(self.object)], "extent": "closed",
                "symmetric": symmetric,
                "origin": Self::origin(&population),
            }],
        })
        .to_string()
        .into_bytes()
    }
}

/// What this file holds next to the shared world.
pub(crate) struct ProbExtra {
    pub(crate) provision: fsl_analyze::analyze::SourceProvision,
    universe: PopulationUniverse,
    source_universe: Option<PopulationUniverse>,
}

/// A checked fixture model with its initial snapshot.
pub(crate) type World = crate::shared_world::World<ProbExtra>;

/// The evaluation budget: ample for every fixture.
pub(crate) const UNLIMITED: ScalarLimits = ScalarLimits {
    integer_bits: 1 << 20,
    decimal_digits: 1 << 20,
    scale_expansion: 1 << 20,
    text_input_bytes: 1 << 20,
    text_scalars: 1 << 20,
    normalized_scalars: 1 << 20,
    unit_edges: 1 << 20,
    value_occurrences: 1 << 20,
    work_units: 1 << 30,
    result_units: 1 << 30,
    projection_bytes: 1 << 30,
};

/// Lets S3 assemble a deliberately unsafe reward graph so ModelSystem's
/// independent evaluator check can be exercised below.
pub(crate) struct ZeroRewardEvaluator;

impl RewardEvaluator for ZeroRewardEvaluator {
    fn evaluate(
        &self,
        _graph: &filament_checked::CheckedGraph,
        _reward: &CheckedReward,
        _arguments: Vec<Value>,
        _meter: &mut filament_exact::Meter,
    ) -> Result<Value, RewardEvaluationFailure> {
        Ok(Value::Integer(Integer::zero()))
    }
}

impl World {
    /// `model`, checked with a caller supplied evaluator for S3 boundary
    /// tests. Model admission still uses its real evaluator afterward.
    pub(crate) fn try_new_with_evaluator(
        model: &Model,
        evaluator: &dyn RewardEvaluator,
    ) -> Result<Self, Vec<SemanticCheckRefusal>> {
        Self::try_build_with_mode_and_evaluator(
            model,
            &[model.key],
            &[model.key],
            &[&model.initial],
            false,
            false,
            CheckMode::Linked,
            evaluator,
            false,
        )
    }

    /// `model`, checked.
    pub(crate) fn new(model: &Model) -> Self {
        Self::build(
            model,
            &[model.key],
            &[model.key],
            &[&model.initial],
            false,
            false,
        )
    }

    /// `model` with a workload selected from an independent package. The
    /// stochastic model, its selected workload and its initial binding are
    /// unchanged.
    pub(crate) fn with_mixed_workload(model: &Model) -> Self {
        Self::try_build_with_mode_and_evaluator(
            model,
            &[model.key],
            &[model.key],
            &[&model.initial],
            false,
            false,
            CheckMode::Linked,
            &S6aRewardEvaluator,
            true,
        )
        .unwrap_or_else(|refusals| panic!("the supplemented unit checks: {refusals:#?}"))
    }

    /// [`Self::new`] checked in `mode`, for runtime undefinedness fixtures.
    pub(crate) fn new_with_mode(model: &Model, mode: CheckMode) -> Self {
        Self::try_build_with_mode(
            model,
            &[model.key],
            &[model.key],
            &[&model.initial],
            false,
            true,
            mode,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:#?}"))
    }

    /// [`Self::new_with_mode`]'s S3 check result, for a declared clause
    /// that must refuse in every mode.
    pub(crate) fn try_new_with_mode(
        model: &Model,
        mode: CheckMode,
    ) -> Result<Self, Vec<SemanticCheckRefusal>> {
        Self::try_build_with_mode(
            model,
            &[model.key],
            &[model.key],
            &[&model.initial],
            false,
            true,
            mode,
        )
    }

    /// `model`'s S3 check result, exposed for acceptance tests of pre-sampling
    /// refusals.
    pub(crate) fn try_new(model: &Model) -> Result<Self, Vec<SemanticCheckRefusal>> {
        Self::try_build(
            model,
            &[model.key],
            &[model.key],
            &[&model.initial],
            false,
            false,
        )
    }

    /// `model`, checked, over a universe of `keys`, every one of them live in
    /// the initial snapshot.
    pub(crate) fn with_objects(model: &Model, keys: &[&str]) -> Self {
        Self::build(model, keys, keys, &[&model.initial], false, false)
    }

    /// `model`, checked, over a universe of `keys`; only the object under
    /// `model.key` is in the initial snapshot.
    pub(crate) fn with_universe(model: &Model, keys: &[&str]) -> Self {
        Self::build(model, keys, &[model.key], &[&model.initial], false, false)
    }

    /// `model`, checked, with one initial snapshot per field set of
    /// `initials`, in order.
    pub(crate) fn with_initials(model: &Model, initials: &[Json]) -> Self {
        let initials: Vec<&Json> = initials.iter().collect();
        Self::build(model, &[model.key], &[model.key], &initials, false, false)
    }

    /// `model`, over live `keys`, with one initial snapshot per field set of
    /// `initials`, in order. An entry `{"objects": {key: null}}` gives that
    /// snapshot no object at `key`; it then names every other key's fields.
    pub(crate) fn with_object_initials(model: &Model, keys: &[&str], initials: &[Json]) -> Self {
        let initials: Vec<&Json> = initials.iter().collect();
        Self::build(model, keys, keys, &initials, false, false)
    }

    /// `model`, checked, with its population declared `symmetric` and its
    /// operations scoped to their receivers, over a universe of `keys`,
    /// every one of them live in the initial snapshot.
    pub(crate) fn symmetric_objects(model: &Model, keys: &[&str]) -> Self {
        Self::build(model, keys, keys, &[&model.initial], true, false)
    }

    /// As [`Self::symmetric_objects`], with one initial snapshot per entry of
    /// `initials`; an entry `{"objects": {key: fields}}` gives each object
    /// its own field values.
    pub(crate) fn symmetric_with_initials(model: &Model, keys: &[&str], initials: &[Json]) -> Self {
        let initials: Vec<&Json> = initials.iter().collect();
        Self::build(model, keys, keys, &initials, true, false)
    }

    fn build(
        model: &Model,
        keys: &[&str],
        live: &[&str],
        initials: &[&Json],
        symmetric: bool,
        value_profile: bool,
    ) -> Self {
        Self::try_build(model, keys, live, initials, symmetric, value_profile)
            .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:#?}"))
    }

    fn try_build(
        model: &Model,
        keys: &[&str],
        live: &[&str],
        initials: &[&Json],
        symmetric: bool,
        value_profile: bool,
    ) -> Result<Self, Vec<SemanticCheckRefusal>> {
        Self::try_build_with_mode(
            model,
            keys,
            live,
            initials,
            symmetric,
            value_profile,
            CheckMode::Linked,
        )
    }

    fn try_build_with_mode(
        model: &Model,
        keys: &[&str],
        live: &[&str],
        initials: &[&Json],
        symmetric: bool,
        value_profile: bool,
        mode: CheckMode,
    ) -> Result<Self, Vec<SemanticCheckRefusal>> {
        Self::try_build_with_mode_and_evaluator(
            model,
            keys,
            live,
            initials,
            symmetric,
            value_profile,
            mode,
            &S6aRewardEvaluator,
            false,
        )
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "the fixture independently selects live objects, declarations, limits, checking mode, and reward evaluator"
    )]
    fn try_build_with_mode_and_evaluator(
        model: &Model,
        keys: &[&str],
        live: &[&str],
        initials: &[&Json],
        symmetric: bool,
        value_profile: bool,
        mode: CheckMode,
        evaluator: &dyn RewardEvaluator,
        mixed_workload: bool,
    ) -> Result<Self, Vec<SemanticCheckRefusal>> {
        let document = model.document(symmetric);
        let mut documents = vec![document.as_slice()];
        if mixed_workload {
            documents.push(
                include_bytes!("../../../fsl-conformance/cases/mixed-workload-package.json")
                    .as_slice(),
            );
        }
        let packages =
            fsl_model_intake::package_input(documents).expect("the fixture model packages admit");
        let (selection, supplement) = if mixed_workload {
            (
                "model Other = \"test/mixed-workload\";\n",
                "workload Both on Other { weight A::step = 1; weight B::step = 1; }\n",
            )
        } else {
            ("", "")
        };
        let time_profile = model.time_profile();
        let unit = format!(
            "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\n\
             profile ev = \"filament.temporal.event-position.false-extension/v1\";\n\
             profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             profile sup = \"filament.temporal.infinite-trace/v1\";\n\
             {time_profile}profile d = \"filament.value.integer-division.euclidean/v1\";\n{}\
             model M = \"{}\";\n{selection}{}\n{supplement}",
            if value_profile {
                "profile vc = \"filament.value.complete/v1\";\n"
            } else {
                ""
            },
            model.package,
            model.body
        );
        let graph = shared_world::declarations(
            &unit,
            &UnitSource {
                authority: "test",
                identity: "fr-188",
                path: "fr-188.native",
            },
            "package",
            &packages,
            OperationClauses::Parsed,
            Vec::new(),
        )
        .expect("the unit assembles")
        .check(mode, CheckingLimits::default(), evaluator)?;

        let mut snapshots = BTreeMap::new();
        let mut initial = Vec::new();
        for (index, fields) in initials.iter().enumerate() {
            let identity = format!("s{index}");
            let population = json!({"population": model.ident(model.population), "complete": true,
                "objects": live.iter().filter_map(|key| {
                    let fields = fields.get("objects").and_then(|each| each.get(key))
                        .unwrap_or(fields);
                    (!fields.is_null()).then(|| json!({"key": key,
                        "type": model.ident(model.object), "fields": fields}))
                })
                    .collect::<Vec<_>>()});
            initial.push(write_snapshot(
                &mut snapshots,
                &identity,
                model.package,
                vec![population],
            ));
        }
        let population = filament_checked::key::DeclarationKey {
            package: model.package.to_owned(),
            node: model.ident(model.population),
        };
        let provision =
            fsl_analyze::analyze::SourceProvision::single(graph.source(), unit.as_bytes());
        let document = model.document(false);
        Ok(Self {
            package: CheckedPackage::link(graph),
            documents: ModelDocuments {
                document,
                packages,
                snapshots,
            },
            initial,
            extra: ProbExtra {
                provision,
                universe: PopulationUniverse {
                    population,
                    keys: keys.iter().map(|key| (*key).to_owned()).collect(),
                },
                source_universe: None,
            },
        })
    }

    /// The world of `analyzed`, checked together with `other` as one package
    /// of two units: each unit binds the alias `M` to its own model's package
    /// and writes that model's declarations (FR-480 "Selections and
    /// imports"). The snapshot, universe and claims read are `analyzed`'s;
    /// `other` is the second package under the same alias.
    pub(crate) fn alongside(analyzed: &Model, other: &Model, analyzed_first: bool) -> Self {
        let mut world = Self::new(analyzed);
        // Two units of one package share its one document.
        let mut documents = vec![analyzed.document(false)];
        if other.package != analyzed.package {
            documents.push(other.document(false));
        }
        let packages = fsl_model_intake::package_input(documents.iter().map(Vec::as_slice))
            .expect("the fixture model packages admit");
        let texts = [analyzed.unit_and_document().0, other.unit_and_document().0];
        let order: [usize; 2] = if analyzed_first { [0, 1] } else { [1, 0] };
        let units: Vec<_> = order
            .iter()
            .map(|&at| {
                // Units sort by identity: the analyzed model's unit is the first
                // (primary) one when `analyzed_first`, and the second otherwise.
                let rank = usize::from((at == 0) != analyzed_first);
                let identity = format!("unit-{rank}");
                let (parsed, unit) = shared_world::parse_unit(
                    &fsl_cst::ParserContext::new(),
                    &texts[at],
                    &UnitSource {
                        authority: "test",
                        identity: &identity,
                        path: "unit.native",
                    },
                )
                .expect("S1 parses the unit");
                (parsed.source().reference().clone(), unit)
            })
            .collect();
        let sources: Vec<_> = units.iter().map(|(source, _)| source.clone()).collect();
        let selections: Vec<_> = units
            .iter()
            .map(|(_, unit)| unit.selections().models.as_slice())
            .collect();
        let models = fsl_semantics::model::intake::admit_units_with_cancel(
            &selections,
            &packages,
            ModelNormalizationLimits::default(),
            &filament_exact::Cancel::new(),
        )
        .expect("each unit's model selection admits");
        let graph = PackageDeclarations::assemble_units(
            "package".to_owned(),
            units,
            models,
            Vec::new(),
            fsl_semantics::check::AssemblyLimits::default(),
            &filament_exact::Cancel::new(),
        )
        .expect("the units assemble")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the units check: {refusals:#?}"));
        let mut provision = fsl_analyze::analyze::SourceProvision::default();
        for (&at, source) in order.iter().zip(&sources) {
            provision.insert(source, texts[at].as_bytes().to_vec());
        }
        world.extra.provision = provision;
        world.package = CheckedPackage::link(graph);
        world.documents.packages = packages;
        world
    }

    /// Adds the object `key` of the unit's own object type `object`, holding
    /// `fields`, to every initial snapshot in the unit's own population
    /// `population`, with that population's universe.
    pub(crate) fn add_source_object(
        &mut self,
        population: &str,
        object: &str,
        key: &str,
        fields: &Json,
    ) {
        let declared = source_population(&self.package, population);
        let row = json!({"population": population, "complete": true,
            "objects": [{"key": key, "type": object, "fields": fields}]});
        self.documents.snapshots = std::mem::take(&mut self.documents.snapshots)
            .into_values()
            .map(|bytes| {
                let mut snapshot: Json =
                    serde_json::from_slice(&bytes).expect("a snapshot is JSON");
                snapshot["populations"]
                    .as_array_mut()
                    .expect("a snapshot lists populations")
                    .push(row.clone());
                let bytes = snapshot.to_string().into_bytes();
                (
                    fsl_semantics::model::observation::document_reference(&bytes)
                        .expect("a document names itself"),
                    bytes,
                )
            })
            .collect();
        self.extra.source_universe = Some(PopulationUniverse {
            population: declared,
            keys: vec![key.to_owned()],
        });
    }

    fn universes(&self) -> Vec<PopulationUniverse> {
        std::iter::once(&self.extra.universe)
            .chain(&self.extra.source_universe)
            .cloned()
            .collect()
    }

    fn simulation(&self) -> ModelSimulationRequest<'_> {
        ModelSimulationRequest {
            emit: fsl_package::EmitLimits::fixture(),
            input: fsl_eval::simulation::model::ModelCheckInput::source(&self.package),
            packages: &self.documents.packages,
            normalization: ModelNormalizationLimits::default(),
            snapshots: &self.documents.snapshots,
            initial: self.initial.clone(),
            universes: self.universes(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            meter: UNLIMITED,
        }
    }

    /// The checker subject's input over this world's initial snapshot.
    pub(crate) fn subject_input(&self) -> fsl_replay::ProbabilitySubjectInput<'_> {
        fsl_replay::ProbabilitySubjectInput {
            packages: &self.documents.packages,
            normalization: ModelNormalizationLimits::default(),
            snapshots: &self.documents.snapshots,
            initial: self.initial.clone(),
            universes: self.universes(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            meter: UNLIMITED,
            emit: fsl_package::EmitLimits::fixture(),
        }
    }

    /// The checker subject of this world's checked package (the source
    /// route), over [`Self::subject_input`].
    pub(crate) fn checker(&self) -> fsl_replay::ProbabilityCheckSubject<'_> {
        self.checker_with(self.subject_input())
    }

    /// The checker subject of this world's checked package over `input`.
    pub(crate) fn checker_with<'w>(
        &'w self,
        input: fsl_replay::ProbabilitySubjectInput<'w>,
    ) -> fsl_replay::ProbabilityCheckSubject<'w> {
        fsl_replay::ProbabilityCheckSubject::from_checked(
            &self.package,
            input,
            &filament_exact::Cancel::new(),
        )
        .expect("the source subject admits")
    }

    /// Run `check` once over a checker subject of each route: the source
    /// route (`from_checked`) and the package route (`from_package`, over the
    /// package emitted, read back and rebuilt from its wire bytes). `check`
    /// gets the route's name, its subject and the claim list that subject's
    /// system was built from, which is the only list its entries take.
    pub(crate) fn on_both_routes(
        &self,
        mut check: impl FnMut(
            &str,
            &fsl_replay::ProbabilityCheckSubject<'_>,
            &[CheckedProbabilisticClaim],
            &[fsl_semantics::source::ClaimFacts],
        ),
    ) {
        let cancel = filament_exact::Cancel::new();
        let source = fsl_replay::ProbabilityCheckSubject::from_checked(
            &self.package,
            self.subject_input(),
            &cancel,
        )
        .expect("the source subject admits");
        check(
            "source",
            &source,
            self.package.checked().probabilistic_model().claims(),
            self.package.checker_record().probabilistic_facts().claims(),
        );
        let limits = fsl_package::V2ReadLimits::bounded(1 << 24);
        let emission = fsl_package::emit(
            &self.package,
            &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
        )
        .expect("the checked package emits");
        let admitted = fsl_package::admit_checked_package(
            emission.package().bytes(),
            &self.documents.packages,
            limits,
        )
        .expect("the emitted bytes admit");
        let mut budget = limits.native_join_limits().budget();
        let identities = fsl_package::identity_rows(&emission, &admitted, &mut budget)
            .expect("the identity rows join the package");
        let equality = fsl_package::equality_witness(&emission, &admitted, &mut budget)
            .expect("the equality rows join the package");
        let bare = fsl_package::BarePackage::new(&admitted)
            .with_supply(
                fsl_package::BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &mut budget,
            )
            .expect("the supply joins");
        let owner = fsl_eval::simulation::model::PackageModelInput::of(
            &bare,
            &self.documents.packages,
            ModelNormalizationLimits::default(),
        )
        .unwrap_or_else(|pending| panic!("the package input admits: {pending}"));
        let package = fsl_replay::ProbabilityCheckSubject::from_package(
            &owner,
            self.subject_input(),
            &cancel,
        )
        .expect("the package subject admits");
        let input = owner.input();
        let package_claims = input
            .source_probabilistic
            .expect("the package route keeps its source claims")
            .claims();
        let package_facts: Vec<_> = package_claims
            .iter()
            .map(|claim| {
                let occurrence = claim
                    .occurrence()
                    .expect("a package claim has its occurrence");
                let form = bare
                    .probability_claim_form(occurrence)
                    .expect("the claim's package form reads");
                fsl_semantics::check::package_claim(form).1
            })
            .collect();
        check("package", &package, package_claims, &package_facts);
    }

    /// The reference of the object `key` of `model`'s object type.
    pub(crate) fn reference(&self, model: &Model, key: &str) -> filament_exact::ObjectReference {
        let (effective, universe) = declared_type_universe_for(
            self.package.checked().model_selections(),
            &self.documents.packages,
            ModelNormalizationLimits::default(),
            &filament_checked::key::DeclarationKey {
                package: model.package.to_owned(),
                node: model.ident(model.object),
            },
        )
        .expect("the universe derives")
        .expect("the type is declared");
        filament_exact::ObjectReference::new(
            universe,
            effective,
            filament_exact::ObjectId::new(key).expect("an id"),
        )
    }

    /// The claim declared `name`.
    pub(crate) fn claim(&self, name: &str) -> fsl_replay::ClaimRef<'_> {
        crate::claims::claim_ref(self.package.checker_record(), name)
    }

    /// The model subject over the initial snapshot.
    pub(crate) fn subject(&self) -> ModelSubject<'_> {
        ModelSubject {
            simulation: self.simulation(),
            proof_bounds: Vec::new(),
        }
    }

    /// FR-280's subject binding for provider-entry tests.
    pub(crate) fn binding(&self) -> fsl_analyze::analyze::SubjectBinding<'_> {
        fsl_analyze::analyze::SubjectBinding {
            packages: &self.documents.packages,
            snapshots: &self.documents.snapshots,
            initial: self.initial.clone(),
            universes: self.universes(),
        }
    }

    /// The product request of the claim `name` under `limits`.
    pub(crate) fn request(&self, name: &str, limits: ModelCheckLimits) -> ProductRequest<'_> {
        ProductRequest {
            subject: self.subject(),
            claim: self.claim(name),
            limits: ExactProbLimits {
                model: limits,
                ..ExactProbLimits::default()
            },
        }
    }
}

/// The key of the population the unit's own `object` declarations name
/// `population`.
pub(crate) fn source_population(
    package: &CheckedPackage,
    population: &str,
) -> filament_checked::key::DeclarationKey {
    package
        .checker_record()
        .source_packages()
        .iter()
        .flat_map(|source| &source.records)
        .find_map(|record| match record {
            fsl_semantics::model::domain_package::DomainPackageRecord::Population(found)
                if found.key.node.rsplit('/').next() == Some(population) =>
            {
                Some(found.key.clone())
            }
            _ => None,
        })
        .unwrap_or_else(|| panic!("the unit declares the population {population}"))
}

fn int(package: &'static str, name: &str) -> String {
    format!("ix://{package}/{name}")
}

/// ADR-024 §7.2's `Service` as FR-187-AC-1 declares it, with `extra`
/// appended to its declarations. The object is `s`; `phase` is `0` Idle, `1`
/// Busy, `2` Done.
pub(crate) fn service(extra: &str) -> Model {
    const PACKAGE: &str = "test/service";
    Model {
        package: PACKAGE,
        object: "Server",
        population: "servers",
        key: "s",
        integers: vec![("Phase", 0, 2), ("Attempts", 0, 2), ("Millis", 1, 12)],
        fields: vec![
            ("phase", int(PACKAGE, "Phase")),
            ("attempts", int(PACKAGE, "Attempts")),
        ],
        operations: vec![
            Operation {
                name: "request",
                parameters: vec![],
                modifies: vec!["phase", "attempts"],
                deletes: false,
            },
            Operation {
                name: "attempt",
                parameters: vec![("d", int(PACKAGE, "Millis")), ("ok", BOOLEAN.to_owned())],
                modifies: vec!["phase", "attempts"],
                deletes: false,
            },
            Operation {
                name: "reset",
                parameters: vec![],
                modifies: vec!["phase"],
                deletes: false,
            },
        ],
        body: format!(
            "pre Idle using v on M::Server::request {{ self.phase = 0 }}\n\
             post Started using v on M::Server::request {{ self.phase = 1 and self.attempts = 0 }}\n\
             pre Busy using v on M::Server::attempt {{ self.phase = 1 }}\n\
             post Attempted using v on M::Server::attempt {{ \
                self.attempts - pre(self.attempts) = 1 and \
                ((ok and self.phase = 2) or \
                 (not ok and pre(self.attempts) = 1 and self.phase = 2) or \
                 (not ok and pre(self.attempts) = 0 and self.phase = 1)) }}\n\
             pre Done using v on M::Server::reset {{ self.phase = 2 }}\n\
             post Reset using v on M::Server::reset {{ self.phase = 0 }}\n\
             random Server::attempt(d) ~ {{ 1: 90, 3: 7, 12: 3 }};\n\
             random Server::attempt(ok) ~ {{ true: 98, false: 2 }};\n\
             reward duration on Server::attempt = d;\n\
             workload Steady on M {{ weight Server::request = 1; weight Server::attempt = 1; \
                weight Server::reset = 1; }}\n{extra}"
        ),
        initial: json!({"phase": {"integer": "0"}, "attempts": {"integer": "0"}}),
    }
}

/// `Service` with a quantity-typed `d` parameter and quantity support values.
/// `support` is inserted as the support map's value/weight pairs.
pub(crate) fn quantity_service(support: &str, extra: &str) -> Model {
    let mut model = service("");
    model.operations[1].parameters[0].1 = "ix://filament/unit/ms".to_owned();
    let integer_support = "random Server::attempt(d) ~ { 1: 90, 3: 7, 12: 3 };";
    let quantity_support = format!("random Server::attempt(d) ~ {{ {support} }};");
    assert!(
        model.body.contains(integer_support),
        "the service random clause exists"
    );
    model.body = model.body.replace(integer_support, &quantity_support);
    model.body = model.body.replace(
        "random Server::attempt(ok) ~ { true: 98, false: 2 };",
        "random Server::attempt(ok) ~ { true: 1 };",
    );
    model.body = format!(
        "dimension Time;\nunit ms : Time = rational(1, 1);\n\
         unit s : Time = rational(1000, 1) * ms;\n{}\n{extra}",
        model.body
    );
    model
}

/// ADR-028 §15.4's `Link`, with `extra` appended: two sends that lose with
/// probability `1/10` and `1/5`, a `cost` of 1 on each, terminal once
/// delivered or after two attempts.
pub(crate) fn link(extra: &str) -> Model {
    const PACKAGE: &str = "test/link";
    let send = |name| Operation {
        name,
        parameters: vec![("lost", BOOLEAN.to_owned())],
        modifies: vec!["delivered", "attempts"],
        deletes: false,
    };
    let contract = |name: &str| {
        format!(
            "pre Ready_{name} using v on M::Msg::{name} {{ not self.delivered and self.attempts < 2 }}\n\
             post Sent_{name} using v on M::Msg::{name} {{ \
                self.attempts - pre(self.attempts) = 1 and self.delivered = (not lost) }}\n"
        )
    };
    Model {
        package: PACKAGE,
        object: "Msg",
        population: "msgs",
        key: "m",
        integers: vec![("Attempts", 0, 2)],
        fields: vec![
            ("delivered", BOOLEAN.to_owned()),
            ("attempts", int(PACKAGE, "Attempts")),
        ],
        operations: vec![send("send_a"), send("send_b")],
        body: format!(
            "{}{}random Msg::send_a(lost) ~ {{ true: 1, false: 9 }};\n\
             random Msg::send_b(lost) ~ {{ true: 1, false: 4 }};\n\
             reward cost on Msg::send_a = 1;\n\
             reward cost on Msg::send_b = 1;\n\
             terminal Stop using v on M when {{ self.delivered or self.attempts = 2 }};\n\
             workload Even on M {{ weight Msg::send_a = 1; weight Msg::send_b = 1; }}\n{extra}",
            contract("send_a"),
            contract("send_b")
        ),
        initial: json!({"delivered": {"boolean": false}, "attempts": {"integer": "0"}}),
    }
}

/// ADR-024 §7.1's `Health`: `tick(fault)` writes `healthy` under the
/// postcondition `post` with `fault`'s weights `weights`, and, with `spare`,
/// a second Boolean `spare` that the FR-187-AC-3 variants leave loose or
/// pin. `extra` is appended to the declarations.
pub(crate) fn health(post: &str, weights: &str, spare: bool, extra: &str) -> Model {
    let mut fields = vec![("healthy", BOOLEAN.to_owned())];
    let mut modifies = vec!["healthy"];
    let mut initial = json!({"healthy": {"boolean": true}});
    if spare {
        fields.push(("spare", BOOLEAN.to_owned()));
        modifies.push("spare");
        initial["spare"] = json!({"boolean": false});
    }
    Model {
        package: "test/health",
        object: "Node",
        population: "nodes",
        key: "n",
        integers: vec![],
        fields,
        operations: vec![Operation {
            name: "tick",
            parameters: vec![("fault", BOOLEAN.to_owned())],
            modifies,
            deletes: false,
        }],
        body: format!(
            "post Tick using v on M::Node::tick {{ {post} }}\n\
             random Node::tick(fault) ~ {{ {weights} }};\n\
             workload Steady on M {{ weight Node::tick = 1; }}\n{extra}"
        ),
        initial,
    }
}

/// A cell whose `inc` postcondition divides by zero at a candidate post-state
/// (`v = 2`), so the contract conjunction is undecided at every state
/// (FR-189-AC-5's undecided successor, FR-120's `ContractUndetermined`).
pub(crate) fn undetermined(extra: &str) -> Model {
    const PACKAGE: &str = "test/undetermined";
    Model {
        package: PACKAGE,
        object: "Cell",
        population: "cells",
        key: "c",
        integers: vec![("Level", 0, 2)],
        fields: vec![("v", int(PACKAGE, "Level"))],
        operations: vec![Operation {
            name: "inc",
            parameters: vec![],
            modifies: vec!["v"],
            deletes: false,
        }],
        body: format!(
            "function undecided_remainder using vc(x: Integer): Integer pure {{ 6 mod (2 - x) }}\n\
             post Inc using vc on M::Cell::inc {{ \
                self.v - pre(self.v) = 1 and undecided_remainder(self.v) >= 0 }}\n\
             workload Even on M {{ weight Cell::inc = 1; }}\n{extra}"
        ),
        initial: json!({"v": {"integer": "0"}}),
    }
}

/// `Health` as ADR-024 §7.1 has it: one fault in `10^7` ticks ends health.
pub(crate) fn no_fault(extra: &str) -> Model {
    health(
        "self.healthy = (pre(self.healthy) and not fault)",
        "true: 1, false: 9999999",
        false,
        extra,
    )
}

/// Checks FR-196-AC-5's `Coin`, adapted to what S3 types today: one object `c` with
/// `v: Int[0, 1]`, initially 0, and `drop(b: Int[0, 1])`, which draws `b`
/// with equal weights and deletes the coin when `b = 0`. A claim bound to `c`
/// reads `c.v` as undefined (`absent-key`) once the coin is gone.
pub(crate) fn coin(extra: &str) -> Model {
    const PACKAGE: &str = "test/coin";
    Model {
        package: PACKAGE,
        object: "Coin",
        population: "coins",
        key: "c",
        integers: vec![("Bit", 0, 1)],
        fields: vec![("v", int(PACKAGE, "Bit"))],
        operations: vec![Operation {
            name: "drop",
            parameters: vec![("b", int(PACKAGE, "Bit"))],
            modifies: vec![],
            deletes: true,
        }],
        body: format!(
            "bound B on M::coins [1]\n\
             post Drop using v on M::Coin::drop {{ count(o in M::coins where true) = b }}\n\
             random Coin::drop(b) ~ {{ 0: 1, 1: 1 }};\n\
             workload Even on M {{ weight Coin::drop = 1; }}\n{extra}"
        ),
        initial: json!({"v": {"integer": "0"}}),
    }
}

/// A coin that is tossed with `toss(b: Int[0, 1])`: `b` is drawn with equal
/// weights and the frame may delete the coin, with no postcondition, so each
/// draw has two post-states, the coin kept and the coin gone.
pub(crate) fn tossed_coin(extra: &str) -> Model {
    const PACKAGE: &str = "test/tossed";
    Model {
        package: PACKAGE,
        object: "Coin",
        population: "coins",
        key: "c",
        integers: vec![("Bit", 0, 1)],
        fields: vec![("v", int(PACKAGE, "Bit"))],
        operations: vec![Operation {
            name: "toss",
            parameters: vec![("b", int(PACKAGE, "Bit"))],
            modifies: vec![],
            deletes: true,
        }],
        body: format!(
            "random Coin::toss(b) ~ {{ 0: 1, 1: 1 }};\n\
             workload Even on M {{ weight Coin::toss = 1; }}\n{extra}"
        ),
        initial: json!({"v": {"integer": "0"}}),
    }
}

/// A coin that must be armed before it can be dropped: `arm` sets `armed`,
/// and `drop(b: Int[0, 1])` then deletes the coin when `b = 0`. A claim
/// bound to `c` reads `c.armed` as undefined once the coin is gone, two
/// steps in.
pub(crate) fn armed_coin(extra: &str) -> Model {
    const PACKAGE: &str = "test/armed";
    Model {
        package: PACKAGE,
        object: "Coin",
        population: "coins",
        key: "c",
        integers: vec![("Bit", 0, 1)],
        fields: vec![("armed", BOOLEAN.to_owned())],
        operations: vec![
            Operation {
                name: "arm",
                parameters: vec![],
                modifies: vec!["armed"],
                deletes: false,
            },
            Operation {
                name: "drop",
                parameters: vec![("b", int(PACKAGE, "Bit"))],
                modifies: vec![],
                deletes: true,
            },
        ],
        body: format!(
            "bound B on M::coins [1]\n\
             pre Loose using v on M::Coin::arm {{ not self.armed }}\n\
             post Armed using v on M::Coin::arm {{ self.armed }}\n\
             pre Ready using v on M::Coin::drop {{ self.armed }}\n\
             post Drop using v on M::Coin::drop {{ count(o in M::coins where true) = b }}\n\
             random Coin::drop(b) ~ {{ 0: 1, 1: 1 }};\n\
             workload Even on M {{ weight Coin::arm = 1; weight Coin::drop = 1; }}\n{extra}"
        ),
        initial: json!({"armed": {"boolean": false}}),
    }
}

/// ADR-028 §15.6's `Coin` process: `flip(heads)` ends it with probability
/// one half, `wait` leaves it as it is, and it is terminal once `done`.
pub(crate) fn process(extra: &str) -> Model {
    Model {
        package: "test/proc",
        object: "Proc",
        population: "procs",
        key: "p",
        integers: vec![],
        fields: vec![("done", BOOLEAN.to_owned())],
        operations: vec![
            Operation {
                name: "flip",
                parameters: vec![("heads", BOOLEAN.to_owned())],
                modifies: vec!["done"],
                deletes: false,
            },
            Operation {
                name: "wait",
                parameters: vec![],
                modifies: vec!["done"],
                deletes: false,
            },
        ],
        body: format!(
            "pre Live_flip using v on M::Proc::flip {{ not self.done }}\n\
             post Flipped using v on M::Proc::flip {{ self.done = heads }}\n\
             pre Live_wait using v on M::Proc::wait {{ not self.done }}\n\
             post Waited using v on M::Proc::wait {{ self.done = pre(self.done) }}\n\
             random Proc::flip(heads) ~ {{ true: 1, false: 1 }};\n\
             terminal Done using v on M when {{ self.done }};\n\
             workload Even on M {{ weight Proc::flip = 1; weight Proc::wait = 1; }}\n{extra}"
        ),
        initial: json!({"done": {"boolean": false}}),
    }
}

/// Coin2: `stall` moves the process into a stuck state where it remains
/// enabled, while both `flip` and `wait` are disabled. The fair component at
/// `stuck` therefore witnesses strong fairness to `flip` vacuously.
pub(crate) fn process_coin2(extra: &str) -> Model {
    Model {
        package: "test/proc2",
        object: "Proc",
        population: "procs",
        key: "p",
        integers: vec![],
        fields: vec![("done", BOOLEAN.to_owned()), ("stuck", BOOLEAN.to_owned())],
        operations: vec![
            Operation {
                name: "flip",
                parameters: vec![("heads", BOOLEAN.to_owned())],
                modifies: vec!["done"],
                deletes: false,
            },
            Operation {
                name: "wait",
                parameters: vec![],
                modifies: vec!["done"],
                deletes: false,
            },
            Operation {
                name: "stall",
                parameters: vec![],
                modifies: vec!["stuck"],
                deletes: false,
            },
        ],
        body: format!(
            "pre Live_flip using v on M::Proc::flip {{ not self.stuck and not self.done }}\n\
             post Flipped using v on M::Proc::flip {{ self.done = heads }}\n\
             pre Live_wait using v on M::Proc::wait {{ not self.stuck and not self.done }}\n\
             post Waited using v on M::Proc::wait {{ self.done = pre(self.done) }}\n\
             pre Stuck_stall using v on M::Proc::stall {{ not self.done }}\n\
             post Stalled using v on M::Proc::stall {{ self.stuck = true }}\n\
             random Proc::flip(heads) ~ {{ true: 1, false: 1 }};\n\
             terminal Done using v on M when {{ self.done }};\n\
             reward cost on Proc::stall = 1;\n\
             workload Even on M {{ weight Proc::flip = 1; weight Proc::wait = 1; weight Proc::stall = 1; }}\n{extra}"
        ),
        initial: json!({"done": {"boolean": false}, "stuck": {"boolean": false}}),
    }
}

/// `s` and `u` form one SCC; `z_go` is enabled at `s` only and may leave it
/// for the target `g`. Strong fairness to `z_go` removes `s`, leaving the fair
/// non-target end component `{u}`.
pub(crate) fn fair_mec_refinement(extra: &str) -> Model {
    Model {
        package: "test/fair-mec-refinement",
        object: "W",
        population: "ws",
        key: "w",
        integers: vec![],
        fields: vec![
            ("s", BOOLEAN.to_owned()),
            ("u", BOOLEAN.to_owned()),
            ("g", BOOLEAN.to_owned()),
        ],
        operations: vec![
            Operation { name: "a_wait", parameters: vec![], modifies: vec!["s"], deletes: false },
            Operation { name: "z_go", parameters: vec![("success", BOOLEAN.to_owned())], modifies: vec!["s", "u", "g"], deletes: false },
            Operation { name: "drift", parameters: vec![], modifies: vec!["s", "u"], deletes: false },
            Operation { name: "loop", parameters: vec![], modifies: vec!["u"], deletes: false },
            Operation { name: "return", parameters: vec![], modifies: vec!["s", "u"], deletes: false },
        ],
        body: format!(concat!(
            "pre WaitAtS using v on M::W::a_wait {{ self.s }}\n",
            "post Waited using v on M::W::a_wait {{ self.s = true }}\n",
            "pre GoAtS using v on M::W::z_go {{ self.s }}\n",
            "post Went using v on M::W::z_go {{ self.s = false and self.u = not success and self.g = success }}\n",
            "pre DriftAtS using v on M::W::drift {{ self.s }}\n",
            "post Drifted using v on M::W::drift {{ self.s = false and self.u = true }}\n",
            "pre LoopAtU using v on M::W::loop {{ self.u }}\n",
            "post Looped using v on M::W::loop {{ self.u = true }}\n",
            "pre ReturnAtU using v on M::W::return {{ self.u }}\n",
            "post Returned using v on M::W::return {{ self.u = false and self.s = true }}\n",
            "random W::z_go(success) ~ {{ true: 1, false: 1 }};\n",
            "terminal Done using v on M when {{ self.g }};\n",
            "workload Equal on M {{ weight W::a_wait = 1; weight W::z_go = 1; weight W::drift = 1; weight W::loop = 1; weight W::return = 1; }}\n",
            "{}"
        ), extra),
        initial: json!({"s": {"boolean": true}, "u": {"boolean": false}, "g": {"boolean": false}}),
    }
}

/// `go` takes `s` to the target `g` and `back` returns, so `s` and `g` form one
/// SCC of the whole product that no non-target component lies in.
pub(crate) fn fair_returning_target(extra: &str) -> Model {
    Model {
        package: "test/fair-returning-target",
        object: "W",
        population: "ws",
        key: "w",
        integers: vec![],
        fields: vec![("s", BOOLEAN.to_owned()), ("g", BOOLEAN.to_owned())],
        operations: vec![
            Operation {
                name: "go",
                parameters: vec![],
                modifies: vec!["s", "g"],
                deletes: false,
            },
            Operation {
                name: "back",
                parameters: vec![],
                modifies: vec!["s", "g"],
                deletes: false,
            },
        ],
        body: format!(
            concat!(
                "pre GoAtS using v on M::W::go {{ self.s }}\n",
                "post Went using v on M::W::go {{ self.s = false and self.g = true }}\n",
                "pre BackAtG using v on M::W::back {{ self.g }}\n",
                "post Returned using v on M::W::back {{ self.s = true and self.g = false }}\n",
                "{}"
            ),
            extra
        ),
        initial: json!({"s": {"boolean": true}, "g": {"boolean": false}}),
    }
}

/// FR-1041/FR-412 fair-minimum witness model: `drift` reaches `u`, where the
/// only action loops and `go` is disabled; `wait` instead exposes an unfair
/// live cycle at `s`.
pub(crate) fn fair_bounds_w(extra: &str) -> Model {
    Model {
        package: "test/fair-bounds-w",
        object: "W",
        population: "ws",
        key: "w",
        integers: vec![],
        fields: vec![
            ("s", BOOLEAN.to_owned()),
            ("g", BOOLEAN.to_owned()),
            ("f", BOOLEAN.to_owned()),
        ],
        operations: vec![
            Operation { name: "wait", parameters: vec![], modifies: vec!["s"], deletes: false },
            Operation { name: "go", parameters: vec![("success", BOOLEAN.to_owned())], modifies: vec!["s", "g", "f"], deletes: false },
        ],
        body: format!(concat!(
            "pre WaitAtS using v on M::W::wait {{ self.s }}\n",
            "post Waited using v on M::W::wait {{ self.s = true }}\n",
            "pre GoAtS using v on M::W::go {{ self.s }}\n",
            "post Went using v on M::W::go {{ self.s = false and self.g = success and self.f = not success }}\n",
            "random W::go(success) ~ {{ true: 1, false: 1 }};\n",
            "terminal Stop using v on M when {{ self.g or self.f }};\n",
            "workload Equal on M {{ weight W::wait = 1; weight W::go = 1; }}\n",
            "{}"
        ), extra),
        initial: json!({"s": {"boolean": true}, "g": {"boolean": false}, "f": {"boolean": false}}),
    }
}

/// Low-level fair-product fixture for FR-200's FreeDelays evaluator tests:
/// `draw` supplies a distinct given-delay identity, while `wait` and `go` are
/// the free scheduler choices. The focused tests rewrite its product into the
/// row-factored form because checked-source workloads do not carry fairness.
pub(crate) fn fair_free_delays(extra: &str) -> Model {
    Model {
        package: "test/fair-free-delays",
        object: "W",
        population: "ws",
        key: "w",
        integers: vec![],
        fields: vec![
            ("s", BOOLEAN.to_owned()),
            ("g", BOOLEAN.to_owned()),
            ("f", BOOLEAN.to_owned()),
        ],
        operations: vec![
            Operation { name: "wait", parameters: vec![], modifies: vec!["s"], deletes: false },
            Operation { name: "draw", parameters: vec![], modifies: vec!["s"], deletes: false },
            Operation { name: "go", parameters: vec![("success", BOOLEAN.to_owned())], modifies: vec!["s", "g", "f"], deletes: false },
        ],
        body: format!(concat!(
            "pre WaitAtS using v on M::W::wait {{ self.s }}\n",
            "post Waited using v on M::W::wait {{ self.s = true }}\n",
            "pre DrawAtS using v on M::W::draw {{ self.s }}\n",
            "post Drew using v on M::W::draw {{ self.s = true }}\n",
            "pre GoAtS using v on M::W::go {{ self.s }}\n",
            "post Went using v on M::W::go {{ self.s = false and self.g = success and self.f = not success }}\n",
            "random W::go(success) ~ {{ true: 1, false: 1 }};\n",
            "terminal Stop using v on M when {{ self.g or self.f }};\n",
            "{}"
        ), extra),
        initial: json!({"s": {"boolean": true}, "g": {"boolean": false}, "f": {"boolean": false}}),
    }
}

/// FR-1041/FR-412 fair-minimum witness model: `drift` reaches `u`, where the
/// only action loops and `go` is disabled; `wait` instead exposes an unfair
/// live cycle at `s`.
pub(crate) fn fair_drift(extra: &str) -> Model {
    Model {
        package: "test/fair-drift",
        object: "W",
        population: "ws",
        key: "w",
        integers: vec![],
        fields: vec![
            ("s", BOOLEAN.to_owned()),
            ("u", BOOLEAN.to_owned()),
            ("g", BOOLEAN.to_owned()),
            ("f", BOOLEAN.to_owned()),
        ],
        operations: vec![
            Operation { name: "wait", parameters: vec![], modifies: vec!["s"], deletes: false },
            Operation { name: "go", parameters: vec![], modifies: vec!["s", "g"], deletes: false },
            Operation { name: "drift", parameters: vec![], modifies: vec!["s", "u"], deletes: false },
            Operation { name: "loop", parameters: vec![], modifies: vec!["u"], deletes: false },
            Operation { name: "fail", parameters: vec![], modifies: vec!["s", "f"], deletes: false },
        ],
        body: format!(
            "pre WaitAtS using v on M::W::wait {{ self.s }}\n\
             post Waited using v on M::W::wait {{ self.s = true }}\n\
             pre GoAtS using v on M::W::go {{ self.s }}\n\
             post Good using v on M::W::go {{ self.s = false and self.g = true }}\n\
             pre DriftAtS using v on M::W::drift {{ self.s }}\n\
             post Drifted using v on M::W::drift {{ self.s = false and self.u = true }}\n\
             pre LoopAtU using v on M::W::loop {{ self.u }}\n\
             post Looped using v on M::W::loop {{ self.u = true }}\n\
             pre FailAtS using v on M::W::fail {{ self.s }}\n\
             post Failed using v on M::W::fail {{ self.s = false and self.f = true }}\n\
             terminal Good using v on M when {{ self.g }};\n\
             workload Equal on M {{ weight W::wait = 1; weight W::go = 1; weight W::drift = 1; weight W::loop = 1; weight W::fail = 1; }}\n\
             {extra}"
        ),
        initial: json!({
            "s": {"boolean": true},
            "u": {"boolean": false},
            "g": {"boolean": false},
            "f": {"boolean": false},
        }),
    }
}

/// FR-1041-AC-9's `W`: `wait` loops at `s` and `go` reaches the delivered `g`
/// with weight `hit` or the undelivered terminal `f` with weight `miss`.
pub(crate) fn fair_weighted_w(hit: u32, miss: u32, extra: &str) -> Model {
    const EVEN: &str = "random W::go(success) ~ { true: 1, false: 1 };";
    let mut model = fair_bounds_w(extra);
    assert!(model.body.contains(EVEN), "fair_bounds_w draws go evenly");
    model.body = model.body.replace(
        EVEN,
        &format!("random W::go(success) ~ {{ true: {hit}, false: {miss} }};"),
    );
    model
}

/// FR-1041-AC-8's `R`: from `s`, `wait` loops and `go` draws `d`, reaching
/// the undelivered terminal `f` with 3/4, the delivered `g` with 1/8 or the
/// retry state `t` with 1/8; `t`'s only action `back` returns to `s` with
/// 1/3 or ends at `f` with 2/3. The fair minimum at `s` is 3/23.
pub(crate) fn fair_retry(extra: &str) -> Model {
    fair_retry_weighted(6, 1, 1, extra)
}

/// `R` with `go`'s weights to `f` (`miss`), `g` (`hit`) and `t` (`retry`).
pub(crate) fn fair_retry_weighted(miss: u32, hit: u32, retry: u32, extra: &str) -> Model {
    const PACKAGE: &str = "test/fair-retry";
    Model {
        package: PACKAGE,
        object: "W",
        population: "ws",
        key: "w",
        integers: vec![("Outcome", 0, 2)],
        fields: vec![
            ("s", BOOLEAN.to_owned()),
            ("t", BOOLEAN.to_owned()),
            ("g", BOOLEAN.to_owned()),
            ("f", BOOLEAN.to_owned()),
        ],
        operations: vec![
            Operation { name: "wait", parameters: vec![], modifies: vec!["s"], deletes: false },
            Operation { name: "go", parameters: vec![("d", int(PACKAGE, "Outcome"))], modifies: vec!["s", "t", "g", "f"], deletes: false },
            Operation { name: "back", parameters: vec![("ok", BOOLEAN.to_owned())], modifies: vec!["s", "t", "f"], deletes: false },
        ],
        body: format!(
            "pre WaitAtS using v on M::W::wait {{ self.s }}\n\
             post Waited using v on M::W::wait {{ self.s = true }}\n\
             pre GoAtS using v on M::W::go {{ self.s }}\n\
             post Went using v on M::W::go {{ self.s = false and self.f = (d = 0) and self.g = (d = 1) and self.t = (d = 2) }}\n\
             pre BackAtT using v on M::W::back {{ self.t }}\n\
             post Backed using v on M::W::back {{ self.t = false and self.s = ok and self.f = not ok }}\n\
             random W::go(d) ~ {{ 0: {miss}, 1: {hit}, 2: {retry} }};\n\
             random W::back(ok) ~ {{ true: 1, false: 2 }};\n\
             terminal Stop using v on M when {{ self.g or self.f }};\n\
             workload Equal on M {{ weight W::wait = 1; weight W::go = 1; weight W::back = 1; }}\n\
             {extra}"
        ),
        initial: json!({
            "s": {"boolean": true},
            "t": {"boolean": false},
            "g": {"boolean": false},
            "f": {"boolean": false},
        }),
    }
}

/// Availability process used by FR-199/FR-200: `tick` occasionally takes the
/// system down, and fast/slow repairs return it to `up` with different odds.
pub(crate) fn avail2(extra: &str) -> Model {
    const PACKAGE: &str = "test/avail2";
    Model {
        package: PACKAGE,
        object: "Server",
        population: "servers",
        key: "s",
        integers: vec![],
        fields: vec![("up", BOOLEAN.to_owned())],
        operations: vec![
            Operation {
                name: "tick",
                parameters: vec![("to_down", BOOLEAN.to_owned())],
                modifies: vec!["up"],
                deletes: false,
            },
            Operation {
                name: "repair_fast",
                parameters: vec![("ok", BOOLEAN.to_owned())],
                modifies: vec!["up"],
                deletes: false,
            },
            Operation {
                name: "repair_slow",
                parameters: vec![("ok", BOOLEAN.to_owned())],
                modifies: vec!["up"],
                deletes: false,
            },
        ],
        body: format!(
            "pre Up_tick using v on M::Server::tick {{ self.up }}\n\
             post Ticked using v on M::Server::tick {{ self.up = not to_down }}\n\
             pre Down_fast using v on M::Server::repair_fast {{ not self.up }}\n\
             post Fast using v on M::Server::repair_fast {{ self.up = ok }}\n\
             pre Down_slow using v on M::Server::repair_slow {{ not self.up }}\n\
             post Slow using v on M::Server::repair_slow {{ self.up = ok }}\n\
             random Server::tick(to_down) ~ {{ true: 1, false: 1999 }};\n\
             random Server::repair_fast(ok) ~ {{ true: 9, false: 1 }};\n\
             random Server::repair_slow(ok) ~ {{ true: 1, false: 1 }};\n\
             workload Steady on M {{ weight Server::tick = 1; weight Server::repair_fast = 1; weight Server::repair_slow = 1; }}\n{extra}"
        ),
        initial: json!({"up": {"boolean": true}}),
    }
}

/// A zero-reward wait MEC with a positive-reward exit to the target. Strong
/// fairness to `exit` makes the fair expected maximum finite and requires the
/// collapse to retain its leaving action.
pub(crate) fn zero_reward_exit(extra: &str) -> Model {
    Model {
        package: "test/exit",
        object: "Proc",
        population: "procs",
        key: "p",
        integers: vec![],
        fields: vec![("done", BOOLEAN.to_owned())],
        operations: vec![
            Operation {
                name: "wait",
                parameters: vec![],
                modifies: vec![],
                deletes: false,
            },
            Operation {
                name: "exit",
                parameters: vec![],
                modifies: vec!["done"],
                deletes: false,
            },
        ],
        body: format!(
            "pre Live_wait using v on M::Proc::wait {{ not self.done }}\n\
             post Waited using v on M::Proc::wait {{ self.done = pre(self.done) }}\n\
             pre Live_exit using v on M::Proc::exit {{ not self.done }}\n\
             post Exited using v on M::Proc::exit {{ self.done = true }}\n\
             reward cost on Proc::exit = 5;\n\
             terminal Done using v on M when {{ self.done }};\n{extra}"
        ),
        initial: json!({"done": {"boolean": false}}),
    }
}

/// `proceed` reaches the target `done`; `abandon` reaches the non-target
/// terminal `stopped`, whose only subsequent edge is terminal stutter.
pub(crate) fn fair_terminal_stutter(extra: &str) -> Model {
    Model {
        package: "test/terminal-fair",
        object: "TerminalFair",
        population: "terminals",
        key: "t",
        integers: vec![],
        fields: vec![
            ("done", BOOLEAN.to_owned()),
            ("stopped", BOOLEAN.to_owned()),
        ],
        operations: vec![
            Operation {
                name: "proceed",
                parameters: vec![],
                modifies: vec!["done"],
                deletes: false,
            },
            Operation {
                name: "abandon",
                parameters: vec![],
                modifies: vec!["stopped"],
                deletes: false,
            },
        ],
        body: format!(
            "pre Live_proceed using v on M::TerminalFair::proceed {{ not self.done and not self.stopped }}\n\
             post Proceeded using v on M::TerminalFair::proceed {{ self.done = true and self.stopped = pre(self.stopped) }}\n\
             pre Live_abandon using v on M::TerminalFair::abandon {{ not self.done and not self.stopped }}\n\
             post Abandoned using v on M::TerminalFair::abandon {{ self.stopped = true and self.done = pre(self.done) }}\n\
             terminal End using v on M when {{ self.done or self.stopped }};\n{extra}"
        ),
        initial: json!({"done": {"boolean": false}, "stopped": {"boolean": false}}),
    }
}

/// A zero-reward self-loop and a unit-reward target action used to check fair
/// expected-reward minimization.
pub(crate) fn fair_min_reward(extra: &str) -> Model {
    Model {
        package: "test/fair-min-reward",
        object: "Proc",
        population: "procs",
        key: "p",
        integers: vec![],
        fields: vec![("done", BOOLEAN.to_owned())],
        operations: vec![
            Operation {
                name: "free",
                parameters: vec![],
                modifies: vec![],
                deletes: false,
            },
            Operation {
                name: "costly",
                parameters: vec![],
                modifies: vec!["done"],
                deletes: false,
            },
        ],
        body: format!(
            "pre Live_free using v on M::Proc::free {{ not self.done }}\n\
             post Free using v on M::Proc::free {{ self.done = pre(self.done) }}\n\
             pre Live_costly using v on M::Proc::costly {{ not self.done }}\n\
             post Costly using v on M::Proc::costly {{ self.done = true }}\n\
             reward cost on Proc::costly = 1;\n\
             terminal Done using v on M when {{ self.done }};\n{extra}"
        ),
        initial: json!({"done": {"boolean": false}}),
    }
}

/// A probabilistic split into two disjoint fair bottom components.
pub(crate) fn fair_two_bottoms(extra: &str) -> Model {
    Model {
        package: "test/split",
        object: "Split",
        population: "splits",
        key: "s",
        integers: vec![],
        fields: vec![
            ("selected", BOOLEAN.to_owned()),
            ("right", BOOLEAN.to_owned()),
        ],
        operations: vec![
            Operation {
                name: "split",
                parameters: vec![("right", BOOLEAN.to_owned())],
                modifies: vec!["selected", "right"],
                deletes: false,
            },
            Operation {
                name: "step",
                parameters: vec![],
                modifies: vec![],
                deletes: false,
            },
        ],
        body: format!(
            "pre At_start using v on M::Split::split {{ not self.selected }}\n\
             post Split using v on M::Split::split {{ self.selected = true and self.right = right }}\n\
             pre At_step using v on M::Split::step {{ self.selected }}\n\
             post Stepped using v on M::Split::step {{ self.selected = pre(self.selected) and self.right = pre(self.right) }}\n\
             random Split::split(right) ~ {{ true: 1, false: 1 }};\n{extra}"
        ),
        initial: json!({"selected": {"boolean": false}, "right": {"boolean": false}}),
    }
}

/// Two receivers each have a continuously enabled `tick` self-loop.
pub(crate) fn pair_tick(extra: &str) -> Model {
    Model {
        package: "test/pair",
        object: "Pair",
        population: "pairs",
        key: "a",
        integers: vec![],
        fields: vec![("live", BOOLEAN.to_owned())],
        operations: vec![Operation {
            name: "tick",
            parameters: vec![],
            modifies: vec![],
            deletes: false,
        }],
        body: format!(
            "pre Live_tick using v on M::Pair::tick {{ self.live }}\n\
             post Ticked using v on M::Pair::tick {{ self.live = pre(self.live) }}\n{extra}"
        ),
        initial: json!({"live": {"boolean": true}}),
    }
}

/// A non-fair wait MEC that strong fairness forces to route into a fair
/// recurrent component.
pub(crate) fn fair_longrun_escape(extra: &str) -> Model {
    Model {
        package: "test/fair-escape",
        object: "Proc",
        population: "procs",
        key: "p",
        integers: vec![],
        fields: vec![("fair", BOOLEAN.to_owned())],
        operations: vec![
            Operation {
                name: "wait",
                parameters: vec![],
                modifies: vec![],
                deletes: false,
            },
            Operation {
                name: "go_fair",
                parameters: vec![],
                modifies: vec!["fair"],
                deletes: false,
            },
            Operation {
                name: "continue_fair",
                parameters: vec![],
                modifies: vec![],
                deletes: false,
            },
        ],
        body: format!(
            "pre Before_wait using v on M::Proc::wait {{ not self.fair }}\n\
             post Waiting using v on M::Proc::wait {{ self.fair = false }}\n\
             pre Before_go using v on M::Proc::go_fair {{ not self.fair }}\n\
             post Went using v on M::Proc::go_fair {{ self.fair = true }}\n\
             pre Fair_continue using v on M::Proc::continue_fair {{ self.fair }}\n\
             post Continued using v on M::Proc::continue_fair {{ self.fair = true }}\n{extra}"
        ),
        initial: json!({"fair": {"boolean": false}}),
    }
}

/// FR-189-AC-7's `Wide`: `spin(x: Boolean)` writes `v = x`, with `x` drawn
/// by weights whose total, `2^256 + 1`, is above the draw range.
pub(crate) fn wide(extra: &str) -> Model {
    Model {
        package: "test/wide",
        object: "Wide",
        population: "wides",
        key: "w",
        integers: vec![],
        fields: vec![("v", BOOLEAN.to_owned())],
        operations: vec![Operation {
            name: "spin",
            parameters: vec![("x", BOOLEAN.to_owned())],
            modifies: vec!["v"],
            deletes: false,
        }],
        body: format!(
            "post Spun using v on M::Wide::spin {{ self.v = x }}\n\
             random Wide::spin(x) ~ {{ true: 1, false: \
             115792089237316195423570985008687907853269984665640564039457584007913129639936 }};\n\
             workload Unit on M {{ weight Wide::spin = 1; }}\n{extra}"
        ),
        initial: json!({"v": {"boolean": false}}),
    }
}

/// FR-189-AC-4's activation variant of `Service`: `request(go: Boolean)`
/// starts the server (`phase = 1`) when `go` and leaves it `Idle`
/// otherwise, with `go ~ {true: 1, false: 1}`.
pub(crate) fn activated_service(extra: &str) -> Model {
    let mut model = service("");
    model.package = "test/activated";
    for operation in &mut model.operations {
        if operation.name == "request" {
            operation.parameters = vec![("go", BOOLEAN.to_owned())];
        }
        for (_, type_ref) in &mut operation.parameters {
            *type_ref = type_ref.replace("test/service", "test/activated");
        }
    }
    model.integers = vec![("Phase", 0, 2), ("Attempts", 0, 2), ("Millis", 1, 12)];
    model.fields = vec![
        ("phase", int("test/activated", "Phase")),
        ("attempts", int("test/activated", "Attempts")),
    ];
    model.body = model
        .body
        .replace(
            "post Started using v on M::Server::request { self.phase = 1 and self.attempts = 0 }",
            "post Started using v on M::Server::request { \
                (go and self.phase = 1 and self.attempts = 0) or \
                (not go and self.phase = 0 and self.attempts = pre(self.attempts)) }",
        )
        .replace(
            "random Server::attempt(d)",
            "random Server::request(go) ~ { true: 1, false: 1 };\nrandom Server::attempt(d)",
        );
    model.body.push_str(extra);
    model
}
