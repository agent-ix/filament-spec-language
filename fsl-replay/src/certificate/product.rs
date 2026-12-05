// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hyper product closure evidence and independent core checking (FR-163).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_exact::{Cancel, ScalarLimits};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::automaton::PropertyAutomaton;
use fsl_eval::fairness::{Analysis, Constraint, EdgeLabel, Graph, Identity, Outcome, Strength};
use fsl_eval::hyper::{
    BodySense, CheckedStepMatch, ComponentStep, CopySwapInputs, HyperFinding, HyperInputs,
    HyperKey, HyperProduct, HyperState, HyperTransition, ParameterBinding, ProjectedInputs,
    ProjectedProduct, Property, WitnessInputs, WitnessProduct,
};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{
    CheckedHyperLetters, ModelEvaluator, ModelRelationDescriptor, ModelSystem,
};
use fsl_eval::simulation::{IdentityMap, IdentitySet, StateKey, SymmetryGroup, TransitionSystem};
use fsl_package::CheckedPackage;
use fsl_semantics::check::{CheckedHyperClause, CheckedModelRelation, CopyGroup, HyperForm};
use fsl_semantics::model::state::StateModel;
use ix_trace_rs::implements;

mod relation;
pub use relation::{
    HyperExecutionEdges, HyperSubjectClosure, HyperTransitionEdge, HyperTransitionTuple,
    HyperTupleStop,
};

use super::closure::{CertificateRejection, TemporalCertificateCheck};
use super::scc::{check_partition, CertificateState, Component, ComponentWitness, ProductGraph};
use super::subject::{CheckedSubject, SubjectBinding, SubjectPackage, SubjectRunLimits};
use super::{CertificateLocus, CertificateRule};
use crate::shared_wire::state_key_text;
use crate::{IncompleteCause, ModelCheckLimit, ModelCheckLimits};

/// The full canonical tuple and property key, including HP-3 witness members.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ProductStateKey(pub StateKey);

impl serde::Serialize for ProductStateKey {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        product_key_wire(&self.0)
            .map_err(serde::ser::Error::custom)?
            .serialize(serializer)
    }
}

pub(super) fn product_key_wire(key: &StateKey) -> Result<serde_json::Value, ProductClosureRefusal> {
    use serde_json::json;
    let encode = |bytes: &[u8]| state_key_text(&StateKey::from_canonical_bytes(bytes.to_vec()));
    let value: serde_json::Value = serde_json::from_slice(key.as_bytes())
        .map_err(|_| ProductClosureRefusal::Input("product-key"))?;
    let pair = value
        .as_array()
        .filter(|pair| pair.len() == 2)
        .ok_or(ProductClosureRefusal::Input("product-key"))?;
    let states = |values: &serde_json::Value| -> Result<Vec<String>, ProductClosureRefusal> {
        values
            .as_array()
            .ok_or(ProductClosureRefusal::Input("component-keys"))?
            .iter()
            .map(|value| {
                serde_json::to_vec(value)
                    .map(|bytes| encode(&bytes))
                    .map_err(|_| ProductClosureRefusal::Input("component-key"))
            })
            .collect()
    };
    let property = pair[1]
        .as_array()
        .ok_or(ProductClosureRefusal::Input("property-key"))?;
    let mut written = json!({"states": states(&pair[0])?});
    if property.first().and_then(serde_json::Value::as_str) == Some("witnesses") {
        let mut witnesses = Vec::new();
        for member in property.iter().skip(1) {
            let tuple = member
                .as_array()
                .filter(|tuple| !tuple.is_empty())
                .ok_or(ProductClosureRefusal::Input("witness-key"))?;
            let automaton = tuple
                .last()
                .and_then(serde_json::Value::as_str)
                .ok_or(ProductClosureRefusal::Input("witness-automaton"))?;
            let components = serde_json::Value::Array(tuple[..tuple.len() - 1].to_vec());
            witnesses.push(json!({"states": states(&components)?, "automaton_state": encode(automaton.as_bytes())}));
        }
        written["witness_set"] = json!(witnesses);
    } else {
        let bytes = if property.first().and_then(serde_json::Value::as_str) == Some("after") {
            property
                .get(1)
                .and_then(serde_json::Value::as_str)
                .ok_or(ProductClosureRefusal::Input("automaton-key"))?
                .as_bytes()
                .to_vec()
        } else {
            serde_json::to_vec(&pair[1])
                .map_err(|_| ProductClosureRefusal::Input("property-key"))?
        };
        written["automaton_state"] = json!(encode(&bytes));
    }
    Ok(written)
}

impl CertificateState for ProductStateKey {
    fn locus(self) -> CertificateLocus {
        CertificateLocus::HyperProductState(self.0)
    }
}

/// One binding's closed product and its component witnesses.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProductClosureCertificate {
    /// The classified hyperproperty form.
    pub form: HyperForm,
    /// Parameters and admitted universe keys, in declaration order.
    pub instance: Vec<(String, String)>,
    /// The copy group used to canonicalize members, if one was applied.
    pub reduction: Option<CopyGroup>,
    /// Sorted, duplicate-free canonical product members.
    pub closure: ProductClosure,
    /// HP-2/HP-3 component partition and its independently checked witnesses.
    pub components: Option<Vec<Component<ProductStateKey>>>,
}

impl ProductClosureCertificate {
    /// Serialize an HP-1 certificate as RFC 8785 JSON, without granting a verdict.
    ///
    /// # Errors
    /// Refuses a non-HP-1 certificate or an unencodable labelled edge.
    pub fn relation_bytes(&self) -> Result<Vec<u8>, ProductClosureRefusal> {
        #[derive(serde::Serialize)]
        struct RelationCertificate<'a> {
            form: &'static str,
            instance: &'a [(String, String)],
            closure: &'a [HyperSubjectClosure],
        }
        let ProductClosure::Relation(closure) = &self.closure else {
            return Err(ProductClosureRefusal::Input("relation-closure"));
        };
        if self.form != HyperForm::StepRelation
            || !self.instance.is_empty()
            || self.reduction.is_some()
            || self.components.is_some()
        {
            return Err(ProductClosureRefusal::Input("relation-certificate"));
        }
        fsl_foundation::canonical_json::encode(&RelationCertificate {
            form: "HP-1",
            instance: &self.instance,
            closure,
        })
        .map_err(|_| ProductClosureRefusal::Input("relation-certificate-encoding"))
    }
}

/// The closed members of a temporal product or of an HP-1 relation's subjects.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
#[serde(untagged)]
pub enum ProductClosure {
    /// Temporal product keys retain their existing wire shape.
    Product(Vec<ProductStateKey>),
    /// HP-1 subjects in model alias declaration order.
    Relation(Vec<HyperSubjectClosure>),
}

/// The checked declaration whose original inputs a certificate proves.
#[derive(Clone, Copy)]
pub enum ProductClosureClause<'a> {
    /// A temporal hyper clause.
    Hyper(&'a CheckedHyperClause),
    /// A relation over labelled model transitions.
    Relation(&'a CheckedModelRelation),
}

/// An independent product certificate check, with HP-1 tuple stop detail.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProductClosureCheck {
    /// Every required check passed.
    Accepted,
    /// A certificate rule failed at its actual member or tuple.
    Rejected(CertificateRejection),
    /// A request budget or cancellation stopped recomputation.
    Stopped {
        /// The existing settled incomplete cause.
        cause: IncompleteCause,
        /// The first unpaid tuple, only for an HP-1 tuple-budget stop.
        tuple: Option<HyperTupleStop>,
    },
    /// A clause evaluation stopped on a semantic family incomplete result.
    FamilyIncomplete(fsl_foundation::semantic_incomplete::SemanticIncomplete),
}

/// The original checked inputs that the core uses to reconstruct the product.
pub struct ProductClosureRequest<'a> {
    /// The checked program that owns every atom and match.
    pub package: &'a CheckedPackage,
    /// The clause being proved.
    pub clause: ProductClosureClause<'a>,
    /// One subject binding per distinct alias, in clause alias order.
    /// A unit that selects several models carries, per alias, the snapshot
    /// provision reduced to that alias's model. The checker reads each
    /// alias's model input from `package` itself (FR-1051 "No producer
    /// objects").
    pub subjects: &'a [SubjectBinding<'a>],
    /// The limits every alias's model system runs under.
    pub limits: SubjectRunLimits,
    /// Atom and match accounting limits.
    pub meter: ScalarLimits,
}

/// Source-free original inputs for the existing independent HP-1 checker.
pub struct ModelRelationClosureRequest<'a> {
    /// The admitted relation's ordered subject and execution facts.
    pub relation: &'a ModelRelationDescriptor,
    /// The evaluator that owns its claim occurrence.
    pub evaluator: &'a dyn ModelEvaluator,
    /// Original model subjects, independent of the engine's retained graph.
    pub subjects: &'a [ModelSubject<'a>],
    /// A fresh evaluation meter for each reconstructed tuple.
    pub meter: ScalarLimits,
}

/// Check HP-1 evidence without requiring a source package.
///
/// # Errors
///
/// Refuses invalid original inputs or a reconstruction invariant failure.
#[implements("FR-163-AC-6")]
pub fn check_model_relation_closure(
    request: &ModelRelationClosureRequest<'_>,
    certificate: &ProductClosureCertificate,
    limits: &ModelCheckLimits,
    cancel: &Cancel,
) -> Result<ProductClosureCheck, ProductClosureRefusal> {
    match relation::check(request, request.relation, certificate, limits, cancel) {
        Err(ProductClosureRefusal::Stopped(cause)) => {
            Ok(ProductClosureCheck::Stopped { cause, tuple: None })
        }
        result => result,
    }
}

impl<'a> ProductClosureRequest<'a> {
    /// The checker's own model subject of each alias: its binding over the
    /// model input the checker reads from `package`.
    pub(crate) fn model_subjects(&self) -> Vec<ModelSubject<'a>> {
        self.subjects
            .iter()
            .map(|binding| {
                CheckedSubject {
                    package: SubjectPackage::Source {
                        package: self.package,
                        read: None,
                    },
                    binding: binding.clone(),
                    limits: self.limits,
                    proof_bounds: Vec::new(),
                }
                .model_subject()
            })
            .collect()
    }

    /// Read the temporal owner, refusing a relation passed to a temporal operation.
    pub(crate) fn hyper_clause(&self) -> Result<&'a CheckedHyperClause, ProductClosureRefusal> {
        match self.clause {
            ProductClosureClause::Hyper(clause) => Ok(clause),
            ProductClosureClause::Relation(_) => {
                Err(ProductClosureRefusal::Input("temporal-clause"))
            }
        }
    }
}

/// Authenticated package originals for independent universal hyper checking.
/// The clause is rebuilt from the admitted package, never supplied by the engine.
pub struct PackageHyperClosureRequest<'a> {
    clause: CheckedHyperClause,
    evaluator: &'a dyn ModelEvaluator,
    subjects: &'a [ModelSubject<'a>],
    meter: ScalarLimits,
}

impl<'a> PackageHyperClosureRequest<'a> {
    /// Re-read the selected admitted universal clause and bind its original subjects.
    ///
    /// # Errors
    /// Refuses unsupported forms or a malformed occurrence or subject-model join.
    pub fn new(
        package: &'a fsl_package::BarePackage<'_>,
        occurrence: &filament_semantic_value::provenance::OccurrenceKey,
        subjects: &'a [ModelSubject<'a>],
        meter: ScalarLimits,
        position_limit: u64,
    ) -> Result<Self, ProductClosureRefusal> {
        let mut form = package
            .hyper_clause_form(occurrence)
            .map_err(|_| ProductClosureRefusal::Input("package-hyper-form"))?;
        let world = package
            .world()
            .map_err(|_| ProductClosureRefusal::Input("package-world"))?;
        if !form.parameters.is_empty() {
            // Every subject of a package clause names the package's one set
            // of model selections.
            let simulation = &subjects
                .first()
                .ok_or(ProductClosureRefusal::Input("package-hyper-subject"))?
                .simulation;
            let selections = simulation.input.model_inputs();
            let selections = match simulation.input.clock_declarations {
                Some(table) => selections.with_clock_declaration_table(table),
                None => selections,
            };
            let model = StateModel::new(
                selections,
                simulation.input.types,
                simulation.packages,
                simulation.normalization,
            )
            .map_err(|failure| ProductClosureRefusal::Admission(Box::new(failure)))?;
            form.bind_populations(&model);
        }
        let clause = CheckedHyperClause::of_package_form(form, world.types(), position_limit)
            .map_err(|_| ProductClosureRefusal::Input("package-hyper-clause"))?;
        let evaluator_clause = clause.evaluator_view();
        package
            .hyper_reference_literals(&evaluator_clause)
            .map_err(|_| ProductClosureRefusal::Input("package-hyper-reference-bindings"))?;
        Ok(Self {
            clause,
            evaluator: package,
            subjects,
            meter,
        })
    }

    /// The independently reconstructed clause.
    pub fn clause(&self) -> &CheckedHyperClause {
        &self.clause
    }

    pub(crate) fn evaluator(&self) -> &'a dyn ModelEvaluator {
        self.evaluator
    }

    pub(crate) fn subjects(&self) -> &'a [ModelSubject<'a>] {
        self.subjects
    }

    pub(crate) fn meter(&self) -> ScalarLimits {
        self.meter
    }

    pub(crate) fn check_certificate(
        &self,
        certificate: &ProductClosureCertificate,
        limits: &ModelCheckLimits,
        cancel: &Cancel,
    ) -> Result<ProductClosureCheck, ProductClosureRefusal> {
        check_package_hyper_closure(self, certificate, limits, cancel)
    }

    fn originals(&self) -> HyperOriginals<'_, 'a> {
        HyperOriginals {
            clause: &self.clause,
            evaluator_clause: self.clause.evaluator_view(),
            evaluator: self.evaluator,
            subjects: self.subjects,
            meter: self.meter,
        }
    }
}

struct HyperOriginals<'c, 'a> {
    clause: &'c CheckedHyperClause,
    evaluator_clause: filament_checked::model::hyper::CheckedHyperClause,
    evaluator: &'a dyn ModelEvaluator,
    subjects: &'a [ModelSubject<'a>],
    meter: ScalarLimits,
}

impl HyperOriginals<'_, '_> {
    fn hyper_clause(&self) -> Result<&CheckedHyperClause, ProductClosureRefusal> {
        Ok(self.clause)
    }
}

/// Independently reconstruct a package hyper proof through the shared checker.
///
/// # Errors
/// Preserves original-input and product reconstruction refusals.
#[implements("FR-163-AC-1")]
pub fn check_package_hyper_closure(
    request: &PackageHyperClosureRequest<'_>,
    certificate: &ProductClosureCertificate,
    limits: &ModelCheckLimits,
    cancel: &Cancel,
) -> Result<ProductClosureCheck, ProductClosureRefusal> {
    checked_hyper(&request.originals(), certificate, limits, cancel)
}

pub(crate) fn complete_package_hyper_scope(
    request: &PackageHyperClosureRequest<'_>,
    certificates: &[ProductClosureCertificate],
) -> Result<(), ProductClosureRefusal> {
    complete_hyper_scope(&request.originals(), certificates)
}

/// A malformed original input or an invariant failure while reconstructing.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ProductClosureRefusal {
    /// The original native construction failed physically during reconstruction.
    #[error("native construction failed: {0:?}")]
    NativeConstruction(fsl_eval::simulation::ExpansionStop),
    /// A budget or cancellation stopped product reconstruction.
    #[error("hyper product certificate recomputation stopped")]
    Stopped(IncompleteCause),
    /// The product's clause evaluation produced a semantic incomplete result.
    #[error("hyper product clause evaluation is semantically incomplete")]
    FamilyIncomplete(fsl_foundation::semantic_incomplete::SemanticIncomplete),
    /// The supplied subject or binding does not admit.
    #[error("hyper certificate input does not admit: {0}")]
    Input(&'static str),
    /// A subject's model does not admit.
    #[error("hyper certificate model does not admit: {0}")]
    Admission(Box<fsl_semantics::model::observation::AdmissionFailure>),
    /// The product could not be constructed or expanded.
    #[error("hyper certificate recomputation failed: {0}")]
    Recompute(&'static str),
}

impl ProductClosureRefusal {
    /// The original physical request retained by product reconstruction.
    #[implements("FR-262-AC-14")]
    pub fn allocation_requested(&self) -> Option<usize> {
        match self {
            Self::NativeConstruction(stop) => stop.allocation_requested,
            Self::Admission(failure) => failure.allocation_requested(),
            Self::Stopped(_) | Self::FamilyIncomplete(_) | Self::Input(_) | Self::Recompute(_) => {
                None
            }
        }
    }
}

impl From<fsl_eval::simulation::ExpansionStop> for ProductClosureRefusal {
    fn from(stop: fsl_eval::simulation::ExpansionStop) -> Self {
        Self::NativeConstruction(stop)
    }
}

/// Canonicalize a product key without a digest or search-location identity.
///
/// # Errors
///
/// Refuses a key that has no bounded canonical encoding.
pub fn product_state_key(key: &HyperKey) -> Result<ProductStateKey, ProductClosureRefusal> {
    let bytes = filament_canonical::to_vec(
        key,
        filament_canonical::Limits::new(IdentityLimits::default().input_bytes),
    )
    .map_err(|_| ProductClosureRefusal::Recompute("product-key"))?;
    Ok(ProductStateKey(StateKey::from_canonical_bytes(bytes)))
}

fn rejected(rule: CertificateRule, key: ProductStateKey) -> TemporalCertificateCheck {
    TemporalCertificateCheck::Rejected(CertificateRejection {
        rule,
        at: key.locus(),
    })
}

/// The system of each alias over its own model (FR-173 "Event-position form"),
/// as the engine built it: a subject whose simulation selects several models
/// carries the snapshot provision reduced to that alias's model.
///
/// # Errors
///
/// A subject that does not admit.
#[implements("FR-173-AC-6")]
fn alias_systems<'a>(
    request: &HyperOriginals<'_, 'a>,
) -> Result<Vec<ModelSystem<'a>>, ProductClosureRefusal> {
    let clause = request.hyper_clause()?;
    let evaluator_clause = &request.evaluator_clause;
    request
        .subjects
        .iter()
        .zip(clause.aliases())
        .map(|(subject, alias)| {
            let system = match clause.package_subject_models() {
                Some(models) => ModelSystem::for_hyper_alias_with_package_models(
                    subject.simulation.clone(),
                    evaluator_clause,
                    alias.as_str(),
                    models,
                ),
                None => ModelSystem::for_hyper_alias(
                    subject.simulation.clone(),
                    evaluator_clause,
                    alias.as_str(),
                ),
            };
            system.map_err(|_| ProductClosureRefusal::Input("model-subject"))
        })
        .collect()
}

/// Require one certificate for every admitted parameter binding, in order.
pub(crate) fn complete_scope(
    request: &ProductClosureRequest<'_>,
    certificates: &[ProductClosureCertificate],
) -> Result<(), ProductClosureRefusal> {
    if let ProductClosureClause::Relation(_) = request.clause {
        return if certificates.len() == 1 && certificates[0].instance.is_empty() {
            Ok(())
        } else {
            Err(ProductClosureRefusal::Input("certificate-scope"))
        };
    }
    let subjects = request.model_subjects();
    complete_hyper_scope(
        &HyperOriginals {
            clause: request.hyper_clause()?,
            evaluator_clause: request.hyper_clause()?.evaluator_view(),
            evaluator: request.package,
            subjects: &subjects,
            meter: request.meter,
        },
        certificates,
    )
}

/// One object parameter of a hyper clause: its name, its object type and the
/// model system of its alias.
type ParameterSubject<'r, 'm> = (
    &'r str,
    &'r filament_exact::EffectiveId,
    &'r ModelSystem<'m>,
);

/// FR-125 "Instancing" over a clause's object parameters (ADR-023 HS-3),
/// re-derived by the checker (FR-1051: `fsl-analyze` derives the producer's
/// tuples with its own code): the product of the parameters' admitted
/// instances, the first parameter varying slowest. The refusals come in
/// FR-125's order across all parameters: a required bound of any parameter,
/// then a subject with no initial state, then a conflicting identity, then no
/// instance when any parameter has none.
#[implements("FR-125-AC-13", "FR-125-AC-21", "FR-125-AC-22")]
fn instance_tuples(
    subjects: &[&ModelSystem<'_>],
    parameters: &[ParameterSubject<'_, '_>],
) -> Result<Vec<Vec<ParameterBinding>>, fsl_eval::simulation::model::NoClaimInstances> {
    use fsl_eval::simulation::model::NoClaimInstances;
    for (_, object, system) in parameters {
        system
            .check_parameter_bound(object)
            .map_err(NoClaimInstances::NotSimulated)?;
    }
    if subjects.iter().any(|subject| !subject.has_initial_state()) {
        return Err(NoClaimInstances::NoInitialState);
    }
    if let Some(conflict) = parameters
        .iter()
        .find_map(|(_, object, system)| system.identity_conflict(object))
    {
        return Err(NoClaimInstances::NotSimulated(
            fsl_eval::simulation::NotSimulated::ConflictingIdentity(Box::new(conflict)),
        ));
    }
    let mut tuples = vec![Vec::new()];
    for (name, object, system) in parameters {
        let instances = system
            .instances(&filament_exact::ValueType::Reference((*object).clone()))
            .map_err(NoClaimInstances::NotSimulated)?;
        if instances.is_empty() {
            return Err(NoClaimInstances::NoInstance);
        }
        let mut next = Vec::with_capacity(tuples.len() * instances.len());
        for tuple in &tuples {
            for instance in &instances {
                let mut extended = tuple.clone();
                extended.push(ParameterBinding {
                    parameter: (*name).to_owned(),
                    instance: instance.clone(),
                });
                next.push(extended);
            }
        }
        tuples = next;
    }
    Ok(tuples)
}

fn complete_hyper_scope(
    request: &HyperOriginals<'_, '_>,
    certificates: &[ProductClosureCertificate],
) -> Result<(), ProductClosureRefusal> {
    let clause = request.hyper_clause()?;
    let systems = alias_systems(request)?;
    let mut requests = Vec::with_capacity(clause.parameters().len());
    for parameter in clause.parameters() {
        let slot = clause
            .aliases()
            .iter()
            .position(|alias| alias.as_str() == parameter.alias.as_str())
            .ok_or(ProductClosureRefusal::Input("parameter-alias"))?;
        let system = systems
            .get(slot)
            .ok_or(ProductClosureRefusal::Input("parameter-subject"))?;
        requests.push((parameter.name.as_str(), &parameter.object, system));
    }
    let subjects: Vec<_> = systems.iter().collect();
    let tuples = instance_tuples(&subjects, &requests)
        .map_err(|_| ProductClosureRefusal::Input("parameter-universe"))?;
    if tuples.len() != certificates.len() {
        return Err(ProductClosureRefusal::Input("certificate-scope"));
    }
    for (tuple, certificate) in tuples.iter().zip(certificates) {
        let expected: Vec<(String, String)> = tuple
            .iter()
            .map(|binding| (binding.parameter.clone(), binding.instance.key.clone()))
            .collect();
        if expected != certificate.instance {
            return Err(ProductClosureRefusal::Input("certificate-scope"));
        }
    }
    Ok(())
}

/// Independently reconstruct initial members, successors and fairness witnesses.
///
/// # Errors
///
/// Returns a refusal when the original program or its model inputs do not admit.
#[implements("FR-163-AC-1", "FR-090-AC-27")]
pub fn check_product_closure(
    request: &ProductClosureRequest<'_>,
    certificate: &ProductClosureCertificate,
    limits: &ModelCheckLimits,
    cancel: &Cancel,
) -> Result<ProductClosureCheck, ProductClosureRefusal> {
    let subjects = request.model_subjects();
    let result = match request.clause {
        ProductClosureClause::Relation(clause) => {
            let relation = ModelRelationDescriptor::of_source(request.package, clause)
                .map_err(|_| ProductClosureRefusal::Input("relation-descriptor"))?;
            check_model_relation_closure(
                &ModelRelationClosureRequest {
                    relation: &relation,
                    evaluator: request.package,
                    subjects: &subjects,
                    meter: request.meter,
                },
                certificate,
                limits,
                cancel,
            )
        }
        ProductClosureClause::Hyper(clause) => checked_hyper(
            &HyperOriginals {
                clause,
                evaluator_clause: clause.evaluator_view(),
                evaluator: request.package,
                subjects: &subjects,
                meter: request.meter,
            },
            certificate,
            limits,
            cancel,
        ),
    };
    match result {
        Err(ProductClosureRefusal::Stopped(cause)) => {
            Ok(ProductClosureCheck::Stopped { cause, tuple: None })
        }
        Err(ProductClosureRefusal::FamilyIncomplete(cause)) => {
            Ok(ProductClosureCheck::FamilyIncomplete(cause))
        }
        other => other,
    }
}

#[implements("FR-090-AC-27")]
fn checked_hyper(
    request: &HyperOriginals<'_, '_>,
    certificate: &ProductClosureCertificate,
    limits: &ModelCheckLimits,
    cancel: &Cancel,
) -> Result<ProductClosureCheck, ProductClosureRefusal> {
    match check(request, certificate, limits, cancel) {
        Ok(TemporalCertificateCheck::Accepted) => Ok(ProductClosureCheck::Accepted),
        Ok(TemporalCertificateCheck::Rejected(rejection)) => {
            Ok(ProductClosureCheck::Rejected(rejection))
        }
        Ok(TemporalCertificateCheck::Stopped(cause))
        | Err(ProductClosureRefusal::Stopped(cause)) => {
            Ok(ProductClosureCheck::Stopped { cause, tuple: None })
        }
        Ok(TemporalCertificateCheck::FamilyIncomplete(cause))
        | Err(ProductClosureRefusal::FamilyIncomplete(cause)) => {
            Ok(ProductClosureCheck::FamilyIncomplete(cause))
        }
        Ok(
            TemporalCertificateCheck::MemoryBoundReached { .. }
            | TemporalCertificateCheck::InstanceBoundReached { .. },
        ) => Err(ProductClosureRefusal::Recompute("unexpected-product-check")),
        Err(failure) => Err(failure),
    }
}

fn check(
    request: &HyperOriginals<'_, '_>,
    certificate: &ProductClosureCertificate,
    limits: &ModelCheckLimits,
    cancel: &Cancel,
) -> Result<TemporalCertificateCheck, ProductClosureRefusal> {
    let clause = request.hyper_clause()?;
    let ProductClosure::Product(closure) = &certificate.closure else {
        return Err(ProductClosureRefusal::Input("product-closure"));
    };
    for pair in closure.windows(2) {
        if pair[0] >= pair[1] {
            return Ok(rejected(CertificateRule::Malformed, pair[1].clone()));
        }
    }
    let needs_components = matches!(
        certificate.form,
        HyperForm::Universal | HyperForm::ForallExistsSafety
    );
    if needs_components && certificate.components.is_none() {
        return Ok(TemporalCertificateCheck::Rejected(CertificateRejection {
            rule: CertificateRule::Malformed,
            at: CertificateLocus::CertificateMember(super::CertificateMember::Components),
        }));
    }
    if clause.form() != Some(&certificate.form) || request.subjects.len() != clause.aliases().len()
    {
        return Err(ProductClosureRefusal::Input("clause-or-subjects"));
    }
    let systems = alias_systems(request)?;
    let slot = |alias: &str| {
        clause
            .aliases()
            .iter()
            .position(|known| known.as_str() == alias)
            .ok_or(ProductClosureRefusal::Input("model-alias"))
    };
    let variable_systems = clause
        .quantifiers()
        .iter()
        .map(|quantifier| {
            systems
                .get(slot(quantifier.alias.as_str())?)
                .ok_or(ProductClosureRefusal::Input("model-alias"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut instance = Vec::new();
    if certificate.instance.len() != clause.parameters().len() {
        return Err(ProductClosureRefusal::Input("instance"));
    }
    // FR-125 "Instancing" orders the refusals once for every parameter: the
    // bound, no initial state, a conflicting identity, then no instance. Over
    // an empty `initial` list the declared universe keys are bindable, so the
    // item reaches `no-initial-state` instead of refusing the key.
    let mut requests = Vec::with_capacity(clause.parameters().len());
    for parameter in clause.parameters() {
        requests.push((
            parameter.name.as_str(),
            &parameter.object,
            systems
                .get(slot(parameter.alias.as_str())?)
                .ok_or(ProductClosureRefusal::Input("parameter-alias"))?,
        ));
    }
    let subjects: Vec<&ModelSystem<'_>> = systems.iter().collect();
    let tuples = instance_tuples(&subjects, &requests).map_err(|refusal| match refusal {
        fsl_eval::simulation::model::NoClaimInstances::NoInitialState => {
            ProductClosureRefusal::Input("no-initial-state")
        }
        fsl_eval::simulation::model::NoClaimInstances::NoInstance => {
            ProductClosureRefusal::Input("instance-key")
        }
        fsl_eval::simulation::model::NoClaimInstances::NotSimulated(_) => {
            ProductClosureRefusal::Input("parameter-universe")
        }
    })?;
    for (parameter, (name, key)) in clause.parameters().iter().zip(&certificate.instance) {
        if name != &parameter.name {
            return Err(ProductClosureRefusal::Input("parameter"));
        }
        let found = tuples
            .iter()
            .flatten()
            .find(|binding| &binding.parameter == name && &binding.instance.key == key)
            .ok_or(ProductClosureRefusal::Input("instance-key"))?;
        instance.push(found.clone());
    }
    let evaluator_clause = &request.evaluator_clause;
    let letters = CheckedHyperLetters::for_evaluator(
        request.evaluator,
        evaluator_clause,
        variable_systems.clone(),
    )
    .map_err(|_| ProductClosureRefusal::Input("letters"))?;
    let matcher = CheckedStepMatch::for_evaluator(request.evaluator, evaluator_clause);
    let copy = certificate.reduction.as_ref();
    let evaluator_copy = fsl_eval::hyper::fairness_preserving_copy_group(evaluator_clause);
    if let Some(copy) = copy {
        let generators_match = copy.generators.len() == evaluator_copy.generators().len()
            && copy.generators.iter().zip(evaluator_copy.generators()).all(
                |(source, evaluator)| {
                    source.first == evaluator.first()
                        && source.second == evaluator.second()
                        && source.atoms == evaluator.atoms()
                },
            );
        if copy.classes != evaluator_copy.classes() || !generators_match {
            return Err(ProductClosureRefusal::Input("copy-group"));
        }
    }
    let group = copy.map(|_| fsl_eval::hyper::copy_symmetry(&evaluator_copy));
    let variables: Vec<&str> = clause
        .quantifiers()
        .iter()
        .map(|q| q.variable.as_str())
        .collect();
    let mut product = Product::build(ProductBuild {
        clause,
        evaluator_clause,
        instance: &instance,
        systems: variable_systems.clone(),
        letters: &letters,
        matcher: &matcher,
        copy_swap: copy.map(|_| CopySwapInputs {
            variables: variables.clone(),
            group: &evaluator_copy,
        }),
        limits: *limits,
        meter: request.meter,
        cancel,
    })?;
    if product.start().is_err() {
        return Err(product_stop(&product, request, limits)?);
    }
    let mut members = IdentitySet::default();
    for key in closure.iter().cloned() {
        members.insert(key);
    }
    let mut pending = VecDeque::new();
    let mut seen = IdentityMap::default();
    for state in product.initial() {
        let state = canonical(&product, state, group.as_ref())?;
        let key = product_state_key(&product.key(&state))?;
        if !members.contains(&key) {
            return Ok(rejected(CertificateRule::InitialMissing, key));
        }
        if !seen.contains_key(&key) {
            seen.insert(key.clone(), seen.len());
            pending.push_back((key, state));
        }
    }
    if seen.is_empty() {
        return Err(ProductClosureRefusal::Input("no-initial-state"));
    }
    let mut retained = Vec::new();
    let mut edges = Vec::new();
    let mut undefined = None;
    let mut violating = None;
    while let Some((key, state)) = pending.pop_front() {
        if cancel.poll() {
            if let Some(source) = cancel.cause() {
                return Ok(TemporalCertificateCheck::Stopped(
                    IncompleteCause::Cancelled { source },
                ));
            }
        }
        if retained.len() >= limits.limits.max_states {
            return Ok(stopped(
                ModelCheckLimit::MaxStates,
                u64::try_from(limits.limits.max_states)
                    .map_err(|_| ProductClosureRefusal::Input("max-states"))?,
            ));
        }
        if matches!(
            state.property,
            Property::Undefined { .. } | Property::MatchUndefined { .. }
        ) {
            undefined.get_or_insert_with(|| key.clone());
        }
        if matches!(state.property, Property::Rejected) {
            violating.get_or_insert_with(|| key.clone());
        }
        let expansion = match product.successors(&state) {
            Ok(expansion) => expansion,
            Err(_) => return Err(product_stop(&product, request, limits)?),
        };
        if expansion
            .findings
            .iter()
            .any(|finding| !matches!(finding, HyperFinding::Enabled { .. }))
        {
            undefined.get_or_insert_with(|| key.clone());
        }
        let source = *seen
            .get(&key)
            .ok_or(ProductClosureRefusal::Recompute("source-key"))?;
        for (transition, next) in expansion.successors {
            if edges.len() >= limits.limits.max_transitions {
                return Ok(stopped(
                    ModelCheckLimit::MaxTransitions,
                    u64::try_from(limits.limits.max_transitions)
                        .map_err(|_| ProductClosureRefusal::Input("max-transitions"))?,
                ));
            }
            let next = canonical(&product, next, group.as_ref())?;
            let target_key = product_state_key(&product.key(&next))?;
            if !members.contains(&target_key) {
                return Ok(rejected(CertificateRule::SuccessorMissing, target_key));
            }
            let target = if let Some(target) = seen.get(&target_key) {
                *target
            } else {
                let target = seen.len();
                seen.insert(target_key.clone(), target);
                pending.push_back((target_key, next));
                target
            };
            edges.push((source, target, transition));
        }
        retained.push((key, state.property, expansion.findings));
    }
    // FR-163 checks the complete closure before letters, then the component
    // partition and witnesses before the form-specific violation rule.
    if let Some(key) = undefined {
        return Ok(rejected(CertificateRule::UndefinedMember, key));
    }
    let refs = retained
        .iter()
        .map(|(key, _, _)| key.clone())
        .collect::<Vec<_>>();
    let (graph, constraints) = fairness_graph(
        clause,
        &variable_systems,
        &retained,
        &edges,
        &product.automaton(),
    )?;
    let mut checked = ProductGraph::new();
    for (key, vertex) in refs.iter().zip(graph.vertices()) {
        let enabled = graph
            .enabled(vertex)
            .ok_or(ProductClosureRefusal::Recompute("checker-enabled"))?;
        checked
            .add_state(key.clone(), enabled.iter().copied())
            .map_err(|_| ProductClosureRefusal::Recompute("checker-vertex"))?;
    }
    for source in graph.vertices() {
        for edge in graph.edges_from(source) {
            checked
                .add_edge(source, edge.target, edge.label)
                .map_err(|_| ProductClosureRefusal::Recompute("checker-edge"))?;
        }
    }
    for accepting in graph.acceptance_sets() {
        checked
            .add_acceptance_set(accepting.iter().copied())
            .map_err(|_| ProductClosureRefusal::Recompute("checker-acceptance"))?;
    }
    if let Some(components) = &certificate.components {
        let result = check_partition(&checked, components, &constraints, cancel)
            .map_err(|_| ProductClosureRefusal::Recompute("empty-product"))?;
        if result != TemporalCertificateCheck::Accepted {
            return Ok(result);
        }
    }
    if let Some(key) = violating {
        return Ok(rejected(CertificateRule::ViolatingMember, key));
    }
    Ok(TemporalCertificateCheck::Accepted)
}

fn stopped(limit: ModelCheckLimit, value: u64) -> TemporalCertificateCheck {
    TemporalCertificateCheck::Stopped(IncompleteCause::LimitReached {
        limit,
        value,
        required: None,
    })
}

fn canonical(
    product: &Product<'_, '_>,
    state: HyperState,
    group: Option<&SymmetryGroup>,
) -> Result<HyperState, ProductClosureRefusal> {
    match group.and_then(|group| product.canonical(&state, group)) {
        Some(Ok((state, _))) => Ok(state),
        Some(Err(_)) => Err(ProductClosureRefusal::Recompute("canonicalization")),
        None => Ok(state),
    }
}

enum Product<'r, 's> {
    Universal(HyperProduct<'r, 's>),
    Witness(WitnessProduct<'r, 's>),
    Projected(ProjectedProduct<'r, 's>),
}

struct ProductBuild<'r, 's> {
    clause: &'r CheckedHyperClause,
    evaluator_clause: &'r filament_checked::model::hyper::CheckedHyperClause,
    instance: &'r [ParameterBinding],
    systems: Vec<&'r ModelSystem<'s>>,
    letters: &'r CheckedHyperLetters<'r, 's>,
    matcher: &'r CheckedStepMatch<'r>,
    copy_swap: Option<CopySwapInputs<'r>>,
    limits: ModelCheckLimits,
    meter: ScalarLimits,
    cancel: &'r Cancel,
}

impl<'r, 's> Product<'r, 's> {
    fn build(inputs: ProductBuild<'r, 's>) -> Result<Self, ProductClosureRefusal> {
        let ProductBuild {
            clause,
            evaluator_clause,
            instance,
            systems,
            letters,
            matcher,
            copy_swap,
            limits,
            meter,
            cancel,
        } = inputs;
        let result = match clause.form() {
            Some(HyperForm::Universal | HyperForm::SingleExistential) => {
                HyperProduct::new(HyperInputs {
                    systems,
                    instance,
                    body: evaluator_clause.formula(),
                    profile: evaluator_clause.profile(),
                    sense: if matches!(clause.form(), Some(HyperForm::SingleExistential)) {
                        BodySense::Itself
                    } else {
                        BodySense::Negated
                    },
                    letters,
                    matcher: fsl_eval::hyper::has_universal_match(evaluator_clause)
                        .then_some(matcher),
                    max_automaton_states: limits.max_automaton_states,
                    meter,
                    cancel,
                    copy_swap,
                    key_generators: Vec::new(),
                    constraint: None,
                })
                .map(Self::Universal)
            }
            Some(HyperForm::ForallExistsSafety) => WitnessProduct::new(WitnessInputs {
                systems,
                instance,
                body: evaluator_clause.formula(),
                profile: evaluator_clause.profile(),
                universal: evaluator_clause
                    .quantifiers()
                    .iter()
                    .filter(|quantifier| {
                        quantifier.kind() == filament_checked::model::hyper::QuantifierKind::Forall
                    })
                    .count(),
                letters,
                universal_match: fsl_eval::hyper::has_universal_match(evaluator_clause)
                    .then_some(matcher),
                existential_match: fsl_eval::hyper::has_existential_match(evaluator_clause)
                    .then_some(matcher),
                max_automaton_states: limits.max_automaton_states,
                max_witness_set: limits.max_witness_set,
                meter,
                cancel,
            })
            .map(Self::Witness),
            Some(HyperForm::ProjectionAligned) => ProjectedProduct::new(ProjectedInputs {
                systems,
                instance,
                body: evaluator_clause.formula(),
                profile: evaluator_clause.profile(),
                align_skip: evaluator_clause.align_skip(),
                letters,
                matcher: fsl_eval::hyper::has_universal_match(evaluator_clause).then_some(matcher),
                max_automaton_states: limits.max_automaton_states,
                meter,
                cancel,
            })
            .map(Self::Projected),
            _ => return Err(ProductClosureRefusal::Input("form")),
        };
        result.map_err(|error| match error {
            fsl_eval::automaton::AutomatonError::StateLimit { limit } => {
                ProductClosureRefusal::Stopped(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::MaxAutomatonStates,
                    value: limit,
                    required: None,
                })
            }
            _ => ProductClosureRefusal::Recompute("automaton"),
        })
    }

    fn start(&mut self) -> Result<(), ProductClosureRefusal> {
        let result = match self {
            Self::Universal(product) => product.start(),
            Self::Witness(product) => product.start(),
            Self::Projected(product) => product.start(),
        };
        result.map_err(|stop| {
            if stop.allocation_requested.is_some() {
                ProductClosureRefusal::NativeConstruction(stop)
            } else {
                ProductClosureRefusal::Recompute("initial-product")
            }
        })
    }

    fn automaton(&self) -> std::cell::Ref<'_, PropertyAutomaton> {
        match self {
            Self::Universal(product) => product.automaton(),
            Self::Witness(product) => product.automaton(),
            Self::Projected(product) => product.automaton(),
        }
    }

    fn take_halt(&self) -> Option<fsl_eval::hyper::Halt> {
        match self {
            Self::Universal(product) => product.take_halt(),
            Self::Witness(product) => product.take_halt(),
            Self::Projected(product) => product.take_halt(),
        }
    }
}

#[implements("FR-090-AC-27")]
fn product_stop(
    product: &Product<'_, '_>,
    request: &HyperOriginals<'_, '_>,
    limits: &ModelCheckLimits,
) -> Result<ProductClosureRefusal, ProductClosureRefusal> {
    use fsl_eval::hyper::Halt;
    let clause = request.hyper_clause()?;
    let stopped = |limit, value| {
        ProductClosureRefusal::Stopped(IncompleteCause::LimitReached {
            limit,
            value,
            required: None,
        })
    };
    Ok(
        match product
            .take_halt()
            .ok_or(ProductClosureRefusal::Recompute("product-halt"))?
        {
            Halt::Expansion { stop, .. } if stop.allocation_requested.is_some() => {
                ProductClosureRefusal::NativeConstruction(stop)
            }
            Halt::Encoding(fsl_eval::simulation::EncodingRefusal::Allocation { requested }) => {
                ProductClosureRefusal::NativeConstruction(
                    fsl_eval::simulation::ExpansionStop::allocation(requested),
                )
            }
            Halt::Atom(fsl_eval::model_subject::AtomStop::Refused(
                fsl_eval::simulation::model::ClauseOutcome::Allocation { requested, .. },
            )) => ProductClosureRefusal::NativeConstruction(
                fsl_eval::simulation::ExpansionStop::allocation(requested),
            ),
            Halt::Atom(fsl_eval::model_subject::AtomStop::Unobservable(stop))
                if stop.allocation_requested.is_some() =>
            {
                ProductClosureRefusal::NativeConstruction(stop)
            }
            Halt::Automaton(value) => stopped(ModelCheckLimit::MaxAutomatonStates, value),
            Halt::WitnessSet(_) => stopped(ModelCheckLimit::MaxWitnessSet, limits.max_witness_set),
            Halt::Meter(counter) => stopped(
                ModelCheckLimit::EvaluationMeter { counter },
                crate::meter_bound(&request.meter, counter),
            ),
            Halt::Cancelled(source) => {
                ProductClosureRefusal::Stopped(IncompleteCause::Cancelled { source })
            }
            Halt::Expansion { component, stop } => match stop.limit {
                Some(fsl_eval::simulation::ExpansionLimit::EvaluationMeter(counter)) => stopped(
                    ModelCheckLimit::EvaluationMeter { counter },
                    crate::meter_bound(&request.meter, counter),
                ),
                Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates) => {
                    let quantifier = clause
                        .quantifiers()
                        .get(component)
                        .ok_or(ProductClosureRefusal::Recompute("halt-component"))?;
                    let slot = clause
                        .aliases()
                        .iter()
                        .position(|alias| alias == &quantifier.alias)
                        .ok_or(ProductClosureRefusal::Recompute("halt-alias"))?;
                    let subject = request
                        .subjects
                        .get(slot)
                        .ok_or(ProductClosureRefusal::Recompute("halt-subject"))?;
                    stopped(
                        ModelCheckLimit::MaxCandidates,
                        subject.simulation.expansion.max_candidates,
                    )
                }
                None => ProductClosureRefusal::Recompute("expansion"),
            },
            Halt::ConstraintUndefined(_) => {
                // Core products apply no selected state constraint. A halt
                // here refuses reconstruction; it can never accept a proof.
                ProductClosureRefusal::Recompute("constraint-undefined")
            }
            Halt::Atom(fsl_eval::model_subject::AtomStop::FamilyIncomplete(cause))
            | Halt::ConstraintFamilyIncomplete(cause) => {
                ProductClosureRefusal::FamilyIncomplete(cause)
            }
            Halt::AutomatonKey(_) | Halt::Atom(_) | Halt::Encoding(_) | Halt::Fault(_) => {
                ProductClosureRefusal::Recompute("product-halt")
            }
        },
    )
}

impl TransitionSystem for Product<'_, '_> {
    type State = HyperState;
    type TransitionId = HyperTransition;
    type Key = HyperKey;
    type Finding = HyperFinding;

    type InitialError = std::convert::Infallible;

    fn initial_iter(&self) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_ {
        (match self {
            Self::Universal(product) => product.initial(),
            Self::Witness(product) => product.initial(),
            Self::Projected(product) => product.initial(),
        })
        .into_iter()
        .map(Ok)
    }

    fn key(&self, state: &HyperState) -> HyperKey {
        match self {
            Self::Universal(product) => product.key(state),
            Self::Witness(product) => product.key(state),
            Self::Projected(product) => product.key(state),
        }
    }

    fn canonical(
        &self,
        state: &HyperState,
        group: &SymmetryGroup,
    ) -> Option<
        Result<
            (HyperState, fsl_eval::simulation::Permutation),
            fsl_eval::simulation::ExpansionStop,
        >,
    > {
        match self {
            Self::Universal(product) => product.canonical(state, group),
            Self::Witness(_) | Self::Projected(_) => None,
        }
    }

    fn successors(
        &self,
        state: &HyperState,
    ) -> Result<
        fsl_eval::simulation::Expansion<HyperTransition, HyperState, HyperFinding>,
        fsl_eval::simulation::ExpansionStop,
    > {
        match self {
            Self::Universal(product) => product.successors(state),
            Self::Witness(product) => product.successors(state),
            Self::Projected(product) => product.successors(state),
        }
    }
}

/// One retained product member, its canonical key, property summary and findings.
pub type HyperProductMember = (ProductStateKey, Property, Vec<HyperFinding>);

/// The retained graph and checked inputs from which the engine writes evidence.
pub struct ProductEvidence<'a, 's> {
    /// The hyper clause whose product was explored.
    pub clause: &'a CheckedHyperClause,
    /// One admitted model system for each trace variable.
    pub systems: &'a [&'a ModelSystem<'s>],
    /// The object parameter binding of this product.
    pub instance: &'a [ParameterBinding],
    /// Product states and findings, in canonical discovery order.
    pub members: &'a [HyperProductMember],
    /// Retained edges by source and target discovery index.
    pub edges: &'a [(usize, usize, HyperTransition)],
    /// The product's already translated property automaton.
    pub automaton: &'a PropertyAutomaton,
    /// The applied copy group, if any.
    pub reduction: Option<CopyGroup>,
    /// Cancellation of certificate production.
    pub cancel: &'a Cancel,
}

/// Produce a certificate from the engine's retained graph, without searching.
/// The result is only evidence to submit to `check_product_closure`.
///
/// # Errors
///
/// Refuses graphs that contain a fair accepting component or invalid edges.
pub fn product_certificate(
    evidence: ProductEvidence<'_, '_>,
) -> Result<ProductClosureCertificate, ProductClosureRefusal> {
    let ProductEvidence {
        clause,
        systems,
        instance,
        members,
        edges,
        automaton,
        reduction,
        cancel,
    } = evidence;
    let mut closure: Vec<_> = members.iter().map(|(key, _, _)| key.clone()).collect();
    closure.sort();
    if closure.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(ProductClosureRefusal::Recompute("duplicate-member"));
    }
    let components = if matches!(
        clause.form(),
        Some(HyperForm::Universal | HyperForm::ForallExistsSafety)
    ) {
        let (graph, constraints) = fairness_graph(clause, systems, members, edges, automaton)?;
        let all = graph.vertices().collect();
        let analyses = fsl_eval::fairness::analyze(&graph, &all, &constraints, cancel)
            .map_err(|_| ProductClosureRefusal::Recompute("fairness"))?;
        let keys = members
            .iter()
            .map(|(key, _, _)| key.clone())
            .collect::<Vec<_>>();
        Some(components_of(&graph, &analyses, &keys)?)
    } else {
        None
    };
    Ok(ProductClosureCertificate {
        form: clause
            .form()
            .cloned()
            .ok_or(ProductClosureRefusal::Input("form"))?,
        instance: instance
            .iter()
            .map(|binding| (binding.parameter.clone(), binding.instance.key.clone()))
            .collect(),
        reduction,
        closure: ProductClosure::Product(closure),
        components,
    })
}

#[cfg(test)]
mod components_tests;

/// What the fairness analysis found for a component, with the analyses of
/// its refinement.
enum Shape<'a, A> {
    Trivial,
    MissingAcceptance(usize),
    UnfairWeak(usize),
    Strong(&'a [usize], &'a [A]),
    Visibility(&'a [usize], &'a [A]),
    Fair,
}

/// A fairness analysis of one component: its states, the edge identities
/// removed above it, and what was found.
trait Refined: Sized {
    fn vertices(&self) -> &[fsl_eval::fairness::Vertex];
    fn removed(&self) -> &BTreeSet<Identity>;
    fn outcome(&self) -> Shape<'_, Self>;
}

impl Refined for Analysis {
    fn vertices(&self) -> &[fsl_eval::fairness::Vertex] {
        self.vertices()
    }

    fn removed(&self) -> &BTreeSet<Identity> {
        self.removed()
    }

    fn outcome(&self) -> Shape<'_, Self> {
        match self.outcome() {
            Outcome::Trivial => Shape::Trivial,
            Outcome::MissingAcceptance { set } => Shape::MissingAcceptance(*set),
            Outcome::UnfairWeak { constraint } => Shape::UnfairWeak(*constraint),
            Outcome::UnfairStrong { constraints, sub } => Shape::Strong(constraints, sub),
            Outcome::UnfairVisibility { constraints, sub } => Shape::Visibility(constraints, sub),
            Outcome::Fair => Shape::Fair,
        }
    }
}

/// The components of one list of analyses, in the order their edges allow.
struct Pass<'a, A> {
    analyses: &'a [A],
    owner: BTreeMap<fsl_eval::fairness::Vertex, usize>,
    listed: BTreeSet<usize>,
    components: Vec<Component<ProductStateKey>>,
    /// The analysis whose nested components are being listed, and how its
    /// witness takes them.
    waiting: Option<(usize, Nested, Vec<u32>)>,
}

#[derive(Clone, Copy)]
enum Nested {
    Strong,
    Visibility,
}

impl<'a, A: Refined> Pass<'a, A> {
    fn new(analyses: &'a [A]) -> Self {
        let mut owner = BTreeMap::new();
        for (index, analysis) in analyses.iter().enumerate() {
            for vertex in analysis.vertices() {
                owner.insert(*vertex, index);
            }
        }
        Self {
            analyses,
            owner,
            listed: BTreeSet::new(),
            components: Vec::new(),
            waiting: None,
        }
    }

    /// The next analysis none of the unlisted ones must precede.
    fn ready(&self, graph: &Graph) -> Result<usize, ProductClosureRefusal> {
        let analyses = self.analyses;
        analyses
            .iter()
            .enumerate()
            .filter(|(index, _)| !self.listed.contains(index))
            .filter(|(index, _)| {
                self.owner.iter().all(|(source, source_owner)| {
                    source_owner == index
                        || self.listed.contains(source_owner)
                        || !graph.edges_from(*source).iter().any(|edge| {
                            fsl_eval::fairness::is_live(edge, analyses[*source_owner].removed())
                                && self.owner.get(&edge.target) == Some(index)
                        })
                })
            })
            .min_by_key(|(_, analysis)| analysis.vertices().first().map(|vertex| vertex.index()))
            .map(|(index, _)| index)
            .ok_or(ProductClosureRefusal::Recompute("component-order"))
    }

    /// List analysis `ready` with its `witness`.
    fn list(
        &mut self,
        ready: usize,
        witness: ComponentWitness<ProductStateKey>,
        keys: &[ProductStateKey],
    ) -> Result<(), ProductClosureRefusal> {
        let mut states = self.analyses[ready]
            .vertices()
            .iter()
            .map(|vertex| {
                keys.get(vertex.index())
                    .cloned()
                    .ok_or(ProductClosureRefusal::Recompute("component-member"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        states.sort();
        self.components.push(Component { states, witness });
        self.listed.insert(ready);
        Ok(())
    }
}

/// The components of `analyses`, nested components included, from an
/// explicit stack of passes so the nesting of the analyses never nests the
/// native stack (FR-356-AC-5).
#[implements("FR-356-AC-5")]
fn components_of<A: Refined>(
    graph: &Graph,
    analyses: &[A],
    keys: &[ProductStateKey],
) -> Result<Vec<Component<ProductStateKey>>, ProductClosureRefusal> {
    let mut stack = vec![Pass::new(analyses)];
    let mut returned: Option<Vec<Component<ProductStateKey>>> = None;
    loop {
        let Some(pass) = stack.last_mut() else {
            return Ok(returned.unwrap_or_default());
        };
        if let Some(sub) = returned.take() {
            let Some((ready, nested, constraints)) = pass.waiting.take() else {
                return Err(ProductClosureRefusal::Recompute("component-order"));
            };
            let witness = match nested {
                Nested::Strong => ComponentWitness::UnfairStrong { constraints, sub },
                Nested::Visibility => ComponentWitness::UnfairVisibility { constraints, sub },
            };
            pass.list(ready, witness, keys)?;
        }
        if pass.listed.len() >= pass.analyses.len() {
            returned = stack.pop().map(|done| done.components);
            if stack.is_empty() {
                return Ok(returned.unwrap_or_default());
            }
            continue;
        }
        let ready = pass.ready(graph)?;
        let analysis = &pass.analyses[ready];
        let index = |value| {
            u32::try_from(value).map_err(|_| ProductClosureRefusal::Recompute("component-index"))
        };
        let (nested, constraints, sub) = match analysis.outcome() {
            Shape::Strong(constraints, sub) => (Nested::Strong, constraints, sub),
            Shape::Visibility(constraints, sub) => (Nested::Visibility, constraints, sub),
            _ => (Nested::Strong, &[][..], &[][..]),
        };
        let witness = match analysis.outcome() {
            Shape::Trivial => ComponentWitness::Trivial,
            Shape::MissingAcceptance(set) => {
                ComponentWitness::MissingAcceptance { set: index(set)? }
            }
            Shape::UnfairWeak(constraint) => ComponentWitness::UnfairWeak {
                constraint: index(constraint)?,
            },
            Shape::Strong(..) | Shape::Visibility(..) => {
                let constraints = constraints
                    .iter()
                    .map(|value| index(*value))
                    .collect::<Result<_, _>>()?;
                pass.waiting = Some((ready, nested, constraints));
                stack.push(Pass::new(sub));
                continue;
            }
            Shape::Fair => {
                return Err(ProductClosureRefusal::Recompute("fair-accepting-component"));
            }
        };
        pass.list(ready, witness, keys)?;
    }
}

fn fairness_graph(
    clause: &CheckedHyperClause,
    systems: &[&ModelSystem<'_>],
    members: &[HyperProductMember],
    edges: &[(usize, usize, HyperTransition)],
    automaton: &PropertyAutomaton,
) -> Result<(Graph, Vec<Constraint>), ProductClosureRefusal> {
    use filament_semantic_value::fairness::FairnessGranularity;
    use filament_semantic_value::model_transition::ModelTransition;
    let joints: BTreeSet<&HyperTransition> = edges.iter().map(|(_, _, edge)| edge).collect();
    let joint_ids: BTreeMap<&HyperTransition, Identity> = joints
        .iter()
        .enumerate()
        .map(|(index, joint)| {
            Ok((
                *joint,
                Identity::new(
                    u64::try_from(index)
                        .map_err(|_| ProductClosureRefusal::Recompute("joint-count"))?,
                ),
            ))
        })
        .collect::<Result<_, ProductClosureRefusal>>()?;
    let mut enabled = BTreeSet::<(usize, &ModelTransition)>::new();
    for (_, _, findings) in members {
        for finding in findings {
            if let HyperFinding::Enabled {
                component,
                transitions,
            } = finding
            {
                enabled.extend(
                    transitions
                        .iter()
                        .map(|transition| (*component, transition)),
                );
            }
        }
    }
    let enabled_ids: BTreeMap<(usize, &ModelTransition), Identity> = enabled
        .iter()
        .enumerate()
        .map(|(index, key)| {
            Ok((
                *key,
                Identity::new(
                    u64::try_from(
                        index
                            .checked_add(joint_ids.len())
                            .ok_or(ProductClosureRefusal::Recompute("identity-count"))?,
                    )
                    .map_err(|_| ProductClosureRefusal::Recompute("identity-count"))?,
                ),
            ))
        })
        .collect::<Result<_, ProductClosureRefusal>>()?;
    let mut graph = Graph::new();
    let mut vertices = Vec::new();
    for (_, _, findings) in members {
        let mut enabled = Vec::new();
        for finding in findings {
            if let HyperFinding::Enabled {
                component,
                transitions,
            } = finding
            {
                for transition in transitions {
                    enabled.push(
                        *enabled_ids
                            .get(&(*component, transition))
                            .ok_or(ProductClosureRefusal::Recompute("enabled-identity"))?,
                    );
                }
            }
        }
        vertices.push(graph.add_vertex(enabled));
    }
    for (source, target, transition) in edges {
        let label = if !transition.0.is_empty()
            && transition
                .0
                .iter()
                .all(|step| matches!(step, ComponentStep::Stutter))
        {
            EdgeLabel::Stutter
        } else {
            EdgeLabel::Transition(
                *joint_ids
                    .get(transition)
                    .ok_or(ProductClosureRefusal::Recompute("joint-identity"))?,
            )
        };
        graph
            .add_edge(
                *vertices
                    .get(*source)
                    .ok_or(ProductClosureRefusal::Recompute("edge-source"))?,
                *vertices
                    .get(*target)
                    .ok_or(ProductClosureRefusal::Recompute("edge-target"))?,
                label,
            )
            .map_err(|_| ProductClosureRefusal::Recompute("edge"))?;
    }
    let mut constraints = Vec::new();
    for (component, quantifier) in clause.quantifiers().iter().enumerate() {
        let system = systems
            .get(component)
            .ok_or(ProductClosureRefusal::Input("component-system"))?;
        for constraint in &quantifier.fairness {
            let operation = constraint.operation();
            let text = system
                .operation_text(operation.declaring_type(), operation.name())
                .ok_or(ProductClosureRefusal::Input("fairness-operation"))?;
            let strength = Strength::from(constraint.kind());
            let mut covered = Vec::new();
            for ((owner, transition), identity) in &enabled_ids {
                if *owner != component || transition.operation() != text {
                    continue;
                }
                let mut identities = vec![*identity];
                identities.extend(joint_ids.iter().filter_map(|(joint, id)|
                    matches!(joint.0.get(component), Some(ComponentStep::Model(taken)) if taken == *transition)
                        .then_some(*id)));
                covered.push(identities);
            }
            match constraint.granularity() {
                FairnessGranularity::Whole => {
                    constraints.push(Constraint::new(strength, covered.into_iter().flatten()))
                }
                FairnessGranularity::Each => constraints.extend(
                    covered
                        .into_iter()
                        .map(|ids| Constraint::new(strength, ids)),
                ),
            }
        }
    }
    if matches!(clause.form(), Some(HyperForm::ForallExistsSafety)) {
        graph.add_acceptance_set(
            members
                .iter()
                .enumerate()
                .filter(|(_, (_, property, _))| {
                    matches!(property, Property::Witnesses(witnesses) if witnesses.members().is_empty())
                })
                .map(|(index, _)| vertices[index]),
        )
            .map_err(|_| ProductClosureRefusal::Recompute("witness-acceptance"))?;
    } else if matches!(clause.form(), Some(HyperForm::Universal)) {
        // Without an acceptance set of the automaton, every live member is
        // accepting.
        let sets = automaton.acceptance_set_count();
        for set in 0..sets.max(1) {
            graph.add_acceptance_set(
                members
                    .iter()
                    .enumerate()
                    .filter(|(_, (_, property, _))| {
                        matches!(property, Property::After(at) if sets == 0 || automaton.is_accepting_in(set, *at))
                    })
                    .map(|(index, _)| vertices[index]),
            )
                .map_err(|_| ProductClosureRefusal::Recompute(
                    if sets == 0 { "live-acceptance" } else { "automaton-acceptance" },
                ))?;
        }
    }
    Ok((graph, constraints))
}
