// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hyper product closure evidence and independent core checking (FR-163).

use crate::model_check::hyper_replay::matcher::{has_existential_match, has_universal_match};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::hyper::CopyGroup;
use filament_checked::model::hyper::HyperForm;
use filament_exact::{Cancel, ScalarLimits};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::automaton::PropertyAutomaton;
use fsl_eval::fairness::{Constraint, EdgeLabel, Identity};
use fsl_eval::hyper::{
    BodySense, CheckedStepMatch, ComponentStep, CopySwapInputs, HyperFinding, HyperInputs,
    HyperKey, HyperProduct, HyperState, HyperTransition, ParameterBinding, ProjectedInputs,
    ProjectedProduct, Property, WitnessInputs, WitnessProduct,
};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{CheckedHyperLetters, ModelEvaluator, ModelSystem};
use fsl_eval::simulation::{IdentityMap, IdentitySet, StateKey, SymmetryGroup, TransitionSystem};
use fsl_foundation::budget::OutputAdmissionFailure;
use ix_trace_rs::implements;

mod relation;
pub use relation::{
    HyperExecutionEdges, HyperSubjectClosure, HyperTransitionEdge, HyperTransitionTuple,
    HyperTupleStop,
};

use super::closure::{CertificateRejection, TemporalCertificateCheck};
use super::scc::{check_partition, CertificateState, Component, ProductGraph};
use super::subject::CheckedSubject;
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

/// An independent product certificate check, with HP-1 tuple stop detail.
#[derive(Debug)]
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

/// Original native bindings of the item whose product is independently reconstructed.
pub struct ProductClosureRequest<'a> {
    /// Authenticated checked owner, authored occurrence and original alias inputs.
    pub subject: super::subject::CheckedProductSubject<'a>,
    /// Original atom and match accounting limits.
    pub meter: ScalarLimits,
}

/// The same native input shape used by the HP-1 check entry.
pub type ModelRelationClosureRequest<'a> = ProductClosureRequest<'a>;
/// The same native input shape used by the admitted-package hyper check entry.
pub type PackageHyperClosureRequest<'a> = ProductClosureRequest<'a>;

impl<'a> ProductClosureRequest<'a> {
    #[implements("FR-1051-AC-4")]
    pub(crate) fn model_subjects(&self) -> Vec<ModelSubject<'a>> {
        self.subject
            .subjects
            .iter()
            .map(CheckedSubject::model_subject)
            .collect()
    }

    #[implements("FR-1051-AC-4")]
    pub(crate) fn hyper_clause(
        &self,
    ) -> Result<
        (
            std::borrow::Cow<'a, CheckedHyperClause>,
            std::borrow::Cow<'a, fsl_semantics::source::HyperClauseFacts>,
        ),
        ProductClosureRefusal,
    > {
        crate::model_check::hyper_replay::subject::hyper_clause(&self.subject)
            .map_err(|_| ProductClosureRefusal::Input("checked-hyper-clause"))
    }

    #[implements("FR-1051-AC-4", "FR-163-AC-1")]
    fn with_hyper<T>(
        &self,
        read: impl FnOnce(&HyperOriginals<'_, 'a>) -> Result<T, ProductClosureRefusal>,
    ) -> Result<T, ProductClosureRefusal> {
        let (clause, facts) = self.hyper_clause()?;
        let subjects = self.model_subjects();
        let first = self
            .subject
            .subjects
            .first()
            .ok_or(ProductClosureRefusal::Input("hyper-subject"))?;
        read(&HyperOriginals {
            clause: &clause,
            facts: &facts,
            evaluator: first.simulation().input.evaluator,
            subjects: &subjects,
            meter: self.meter,
        })
    }
}

struct RelationOriginals<'c, 'a> {
    evaluator: &'a dyn ModelEvaluator,
    subjects: &'c [ModelSubject<'a>],
    meter: ScalarLimits,
}

/// Check HP-1 evidence against the selected checked occurrence.
///
/// # Errors
/// Refuses invalid original inputs or a reconstruction invariant failure.
#[implements("FR-163-AC-6")]
pub fn check_model_relation_closure(
    request: &ModelRelationClosureRequest<'_>,
    certificate: &ProductClosureCertificate,
    limits: &ModelCheckLimits,
    cancel: &Cancel,
) -> Result<ProductClosureCheck, ProductClosureRefusal> {
    let descriptor =
        crate::model_check::hyper_replay::subject::relation_descriptor(&request.subject)
            .map_err(|_| ProductClosureRefusal::Input("checked-relation"))?;
    let subjects = request.model_subjects();
    let first = request
        .subject
        .subjects
        .first()
        .ok_or(ProductClosureRefusal::Input("relation-subject"))?;
    let originals = RelationOriginals {
        evaluator: first.simulation().input.evaluator,
        subjects: &subjects,
        meter: request.meter,
    };
    match relation::check(&originals, &descriptor, certificate, limits, cancel) {
        Err(ProductClosureRefusal::Stopped(cause)) => {
            Ok(ProductClosureCheck::Stopped { cause, tuple: None })
        }
        result => result,
    }
}

struct HyperOriginals<'c, 'a> {
    clause: &'c CheckedHyperClause,
    facts: &'c fsl_semantics::source::HyperClauseFacts,
    evaluator: &'a dyn ModelEvaluator,
    subjects: &'c [ModelSubject<'a>],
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
    request.with_hyper(|originals| checked_hyper(originals, certificate, limits, cancel))
}

#[implements("FR-163-AC-1")]
pub(crate) fn complete_package_hyper_scope(
    request: &PackageHyperClosureRequest<'_>,
    certificates: &[ProductClosureCertificate],
) -> Result<(), ProductClosureRefusal> {
    request.with_hyper(|originals| complete_hyper_scope(originals, certificates))
}

/// A malformed original input or an invariant failure while reconstructing.
#[derive(Debug, thiserror::Error)]
pub enum ProductClosureRefusal {
    /// The original native construction failed physically during reconstruction.
    #[error("native construction failed: {0:?}")]
    NativeConstruction(fsl_eval::simulation::ExpansionStop),
    /// A budget or cancellation stopped product reconstruction.
    #[error("hyper product certificate recomputation stopped")]
    Stopped(IncompleteCause),
    /// Model settlement preserved a source refusal from funded replay output.
    #[error(transparent)]
    Settlement(Box<super::settlement::ModelCheckSettlementError>),
    /// The product's clause evaluation produced a semantic incomplete result.
    #[error("hyper product clause evaluation is semantically incomplete")]
    FamilyIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The supplied subject or binding does not admit.
    #[error("hyper certificate input does not admit: {0}")]
    Input(&'static str),
    /// A subject's model does not admit.
    #[error("hyper certificate model does not admit: {0}")]
    Admission(Box<fsl_semantics::model::observation::AdmissionFailure>),
    /// Request-owned output storage refused retaining the original rejection.
    #[error("output admission refused certificate locus retention: {failure:?}")]
    OutputAdmission {
        /// The original rule and typed locus returned unchanged by the owner.
        rejection: CertificateRejection,
        /// The original typed owner denial.
        failure: OutputAdmissionFailure,
    },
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
            Self::Settlement(error) => error.native_allocation_requested(),
            Self::Stopped(_)
            | Self::FamilyIncomplete(_)
            | Self::Input(_)
            | Self::OutputAdmission { .. }
            | Self::Recompute(_) => None,
        }
    }
}

impl From<fsl_eval::simulation::ExpansionStop> for ProductClosureRefusal {
    fn from(stop: fsl_eval::simulation::ExpansionStop) -> Self {
        Self::NativeConstruction(stop)
    }
}

impl From<super::settlement::ModelCheckSettlementError> for ProductClosureRefusal {
    fn from(error: super::settlement::ModelCheckSettlementError) -> Self {
        Self::Settlement(Box::new(error))
    }
}

/// Canonicalize a product key without a digest or search-location identity.
///
/// # Errors
///
/// Refuses a key that has no bounded canonical encoding.
pub fn product_state_key(
    key: &HyperKey,
    identity: IdentityLimits,
) -> Result<ProductStateKey, ProductClosureRefusal> {
    let bytes =
        filament_canonical::to_vec(key, filament_canonical::Limits::new(identity.input_bytes))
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
    let evaluator_clause = request.clause;
    request
        .subjects
        .iter()
        .zip(clause.identity().aliases())
        .map(|(subject, alias)| {
            let system = match request.facts.package_subject_models() {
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
#[implements("FR-163-AC-1", "FR-163-AC-6")]
pub(crate) fn complete_scope(
    request: &ProductClosureRequest<'_>,
    certificates: &[ProductClosureCertificate],
) -> Result<(), ProductClosureRefusal> {
    if certificates
        .first()
        .is_some_and(|certificate| certificate.form == HyperForm::StepRelation)
    {
        crate::model_check::hyper_replay::subject::relation_descriptor(&request.subject)
            .map_err(|_| ProductClosureRefusal::Input("checked-relation"))?;
        return if certificates.len() == 1 && certificates[0].instance.is_empty() {
            Ok(())
        } else {
            Err(ProductClosureRefusal::Input("certificate-scope"))
        };
    }
    request.with_hyper(|originals| complete_hyper_scope(originals, certificates))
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
            .identity()
            .aliases()
            .iter()
            .position(|alias| alias.as_str() == parameter.alias())
            .ok_or(ProductClosureRefusal::Input("parameter-alias"))?;
        let system = systems
            .get(slot)
            .ok_or(ProductClosureRefusal::Input("parameter-subject"))?;
        requests.push((parameter.name(), parameter.object(), system));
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
    let result = if certificate.form == HyperForm::StepRelation {
        check_model_relation_closure(request, certificate, limits, cancel)
    } else {
        request.with_hyper(|originals| checked_hyper(originals, certificate, limits, cancel))
    };
    match result {
        Err(ProductClosureRefusal::Stopped(cause)) => {
            Ok(ProductClosureCheck::Stopped { cause, tuple: None })
        }
        Err(ProductClosureRefusal::FamilyIncomplete(cause)) => {
            Ok(ProductClosureCheck::FamilyIncomplete(*cause))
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
        Ok(TemporalCertificateCheck::FamilyIncomplete(cause)) => {
            Ok(ProductClosureCheck::FamilyIncomplete(*cause))
        }
        Err(ProductClosureRefusal::FamilyIncomplete(cause)) => {
            Ok(ProductClosureCheck::FamilyIncomplete(*cause))
        }
        Ok(
            TemporalCertificateCheck::MemoryBoundReached { .. }
            | TemporalCertificateCheck::InstanceBoundReached { .. },
        ) => Err(ProductClosureRefusal::Recompute("unexpected-product-check")),
        Err(failure) => Err(failure),
    }
}

#[implements("FR-163-AC-1", "FR-163-AC-2", "FR-163-AC-3", "FR-163-AC-4")]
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
    if clause.form() != Some(certificate.form)
        || request.subjects.len() != clause.identity().aliases().len()
    {
        return Err(ProductClosureRefusal::Input("clause-or-subjects"));
    }
    let systems = alias_systems(request)?;
    let slot = |alias: &str| {
        clause
            .identity()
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
                .get(slot(quantifier.model_alias())?)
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
            parameter.name(),
            parameter.object(),
            systems
                .get(slot(parameter.alias())?)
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
        if name != &parameter.name() {
            return Err(ProductClosureRefusal::Input("parameter"));
        }
        let found = tuples
            .iter()
            .flatten()
            .find(|binding| &binding.parameter == name && &binding.instance.key == key)
            .ok_or(ProductClosureRefusal::Input("instance-key"))?;
        instance.push(found.clone());
    }
    let evaluator_clause = request.clause;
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
        let generators_match = copy.generators().len() == evaluator_copy.generators().len()
            && copy
                .generators()
                .iter()
                .zip(evaluator_copy.generators())
                .all(|(source, evaluator)| {
                    source.first() == evaluator.first()
                        && source.second() == evaluator.second()
                        && source.atoms() == evaluator.atoms()
                });
        if copy.classes() != evaluator_copy.classes() || !generators_match {
            return Err(ProductClosureRefusal::Input("copy-group"));
        }
    }
    let group = copy.map(|_| fsl_eval::hyper::copy_symmetry(&evaluator_copy));
    let variables: Vec<&str> = clause.quantifiers().iter().map(|q| q.variable()).collect();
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
        let key = product_state_key(&product.key(&state), limits.identity)?;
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
            let target_key = product_state_key(&product.key(&next), limits.identity)?;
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
    let (checked, constraints) = fairness_graph(
        clause,
        &variable_systems,
        &retained,
        &edges,
        &product.automaton(),
    )?;
    if let Some(components) = &certificate.components {
        let result = check_partition(&checked, components, &constraints, cancel)
            .map_err(|_| ProductClosureRefusal::Recompute("empty-product"))?;
        if !matches!(result, TemporalCertificateCheck::Accepted) {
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
                    matcher: has_universal_match(evaluator_clause).then_some(matcher),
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
                universal_match: has_universal_match(evaluator_clause).then_some(matcher),
                existential_match: has_existential_match(evaluator_clause).then_some(matcher),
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
                matcher: has_universal_match(evaluator_clause).then_some(matcher),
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
            fsl_eval::automaton::AutomatonError::Cancelled(source) => {
                ProductClosureRefusal::Stopped(IncompleteCause::Cancelled { source })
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

    fn take_halt(&self) -> Option<fsl_eval::hyper::HyperProductHalt> {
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
    use fsl_eval::hyper::HyperProductHalt;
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
            HyperProductHalt::Expansion { stop, .. } if stop.allocation_requested.is_some() => {
                ProductClosureRefusal::NativeConstruction(stop)
            }
            HyperProductHalt::Encoding(fsl_eval::simulation::EncodingRefusal::Allocation {
                requested,
            }) => ProductClosureRefusal::NativeConstruction(
                fsl_eval::simulation::ExpansionStop::allocation(requested),
            ),
            HyperProductHalt::Atom(fsl_eval::model_subject::AtomStop::Refused(outcome)) => {
                match *outcome {
                    fsl_eval::simulation::model::ClauseOutcome::Allocation {
                        requested, ..
                    } => ProductClosureRefusal::NativeConstruction(
                        fsl_eval::simulation::ExpansionStop::allocation(requested),
                    ),
                    _ => ProductClosureRefusal::Recompute("product-halt"),
                }
            }
            HyperProductHalt::Atom(fsl_eval::model_subject::AtomStop::Unobservable(stop))
                if stop.allocation_requested.is_some() =>
            {
                ProductClosureRefusal::NativeConstruction(stop)
            }
            HyperProductHalt::Automaton(value) => {
                stopped(ModelCheckLimit::MaxAutomatonStates, value)
            }
            HyperProductHalt::WitnessSet(_) => {
                stopped(ModelCheckLimit::MaxWitnessSet, limits.max_witness_set)
            }
            HyperProductHalt::Meter(counter) => stopped(
                ModelCheckLimit::EvaluationMeter { counter },
                crate::meter_bound(&request.meter, counter),
            ),
            HyperProductHalt::Cancelled(source) => {
                ProductClosureRefusal::Stopped(IncompleteCause::Cancelled { source })
            }
            HyperProductHalt::Expansion { component, stop } => match stop.limit {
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
                        .identity()
                        .aliases()
                        .iter()
                        .position(|alias| alias == quantifier.model_alias())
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
            HyperProductHalt::ConstraintUndefined(_) => {
                // Core products apply no selected state constraint. A halt
                // here refuses reconstruction; it can never accept a proof.
                ProductClosureRefusal::Recompute("constraint-undefined")
            }
            HyperProductHalt::Atom(fsl_eval::model_subject::AtomStop::FamilyIncomplete(cause))
            | HyperProductHalt::ConstraintFamilyIncomplete(cause) => {
                ProductClosureRefusal::FamilyIncomplete(cause)
            }
            HyperProductHalt::AutomatonKey(_)
            | HyperProductHalt::Atom(_)
            | HyperProductHalt::Encoding(_)
            | HyperProductHalt::Fault(_) => ProductClosureRefusal::Recompute("product-halt"),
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

#[implements("FR-163-AC-1", "FR-163-AC-2")]
fn fairness_graph(
    clause: &CheckedHyperClause,
    systems: &[&ModelSystem<'_>],
    members: &[HyperProductMember],
    edges: &[(usize, usize, HyperTransition)],
    automaton: &PropertyAutomaton,
) -> Result<(ProductGraph<ProductStateKey>, Vec<Constraint>), ProductClosureRefusal> {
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
    let mut graph = ProductGraph::new();
    let mut vertices = Vec::new();
    for (key, _, findings) in members {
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
        vertices.push(
            graph
                .add_state(key.clone(), enabled)
                .map_err(|_| ProductClosureRefusal::Recompute("checker-vertex"))?,
        );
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
        for constraint in quantifier.fairness() {
            let operation = constraint.operation();
            let text = system
                .operation_text(operation.declaring_type(), operation.name())
                .ok_or(ProductClosureRefusal::Input("fairness-operation"))?;
            let kind = constraint.kind();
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
                FairnessGranularity::Whole => constraints.push(
                    super::fairness::enablement_constraint(kind, covered.into_iter().flatten()),
                ),
                FairnessGranularity::Each => constraints.extend(
                    covered
                        .into_iter()
                        .map(|ids| super::fairness::enablement_constraint(kind, ids)),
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
