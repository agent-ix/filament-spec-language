// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked bounded fairness, using the shared model-operation target identity.

use super::*;
use crate::certificate::scc::ComponentVisit;
use filament_canonical::{Encode, Error, Sink, Writer};
use filament_exact::{Identifier, NodeKey, NodePathIter};
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use fsl_foundation::node_wire::{project_node_key, NodeIdentitySink};
use ix_trace_rs::implements;

test_support_public!(pub(crate),
/// Actual bounded fair-proof checking stages, for default-off observation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum BoundedFairProbabilityPhase {
    /// Strict objective intake.
    Intake,
    /// Looking up an operation's actual declaring model identity.
    Declaration,
    /// Canonically encoding a resolved fairness record.
    Metadata,
    /// Independently reconstructing the bounded product and its keys.
    Graph,
    /// Checking offered values and remaining-horizon ranks.
    Equality,
});

pub(super) struct Control<'a> {
    cancel: &'a Cancel,
    #[cfg(feature = "test-support")]
    observe: std::cell::RefCell<Option<&'a mut dyn FnMut(BoundedFairProbabilityPhase)>>,
}
impl<'a> Control<'a> {
    pub(super) fn new(cancel: &'a Cancel) -> Self {
        Self {
            cancel,
            #[cfg(feature = "test-support")]
            observe: std::cell::RefCell::new(None),
        }
    }
    #[cfg(feature = "test-support")]
    pub(super) fn observing(
        cancel: &'a Cancel,
        observe: &'a mut dyn FnMut(BoundedFairProbabilityPhase),
    ) -> Self {
        Self {
            cancel,
            observe: std::cell::RefCell::new(Some(observe)),
        }
    }
    pub(super) fn phase(
        &self,
        phase: BoundedFairProbabilityPhase,
    ) -> Result<(), ProbabilityDocumentError> {
        #[cfg(feature = "test-support")]
        if let Some(observe) = self.observe.borrow_mut().as_mut() {
            observe(phase);
        }
        #[cfg(not(feature = "test-support"))]
        let _ = phase;
        poll(self.cancel)
    }
}

/// One checked fairness record: the closed model-operation target FR-201
/// writes into a fair profile's objective. It is shared data: the checker
/// reads it from the wire and the producer assembles it from the members it
/// derived, through [`Record::new`], so both sides hold one type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Record {
    kind: FairnessKind,
    granularity: FairnessGranularity,
    declaration: NodeKey,
    name: Identifier,
}

impl Encode for Record {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.begin_object()?;
        writer.name("fairness_kind")?;
        writer.string(match self.kind {
            FairnessKind::Weak => "weak",
            FairnessKind::Strong => "strong",
        })?;
        writer.name("granularity")?;
        writer.string(match self.granularity {
            FairnessGranularity::Whole => "whole",
            FairnessGranularity::Each => "each",
        })?;
        writer.name("target")?;
        writer.begin_object()?;
        writer.name("declaration")?;
        fsl_foundation::node_wire::encode_node_key(&self.declaration, writer)?;
        writer.name("kind")?;
        writer.string("operation")?;
        writer.name("name")?;
        writer.string(self.name.as_str())?;
        writer.end_object()?;
        writer.end_object()
    }
}

impl Record {
    /// The record of the members its caller derived: the constraint's
    /// fairness kind and granularity, and its operation's declaring model
    /// type and name. It derives and charges nothing.
    #[must_use]
    pub fn new(
        kind: FairnessKind,
        granularity: FairnessGranularity,
        declaration: NodeKey,
        name: Identifier,
    ) -> Self {
        Self {
            kind,
            granularity,
            declaration,
            name,
        }
    }

    /// The record the canonical octets `bytes` write, under the checker's own
    /// reading of a fairness record (the closed model-operation target and
    /// its identifier and key rules).
    ///
    /// # Errors
    /// `MalformedMember` for octets that are not one fairness record; the key
    /// owner's storage or work refusal; or the cancellation cause.
    pub fn from_canonical_bytes(
        bytes: &[u8],
        limits: ProbabilityDocumentLimits,
        cancel: &Cancel,
        meter: &ProbabilityCheck<'_>,
        storage: &mut u64,
    ) -> Result<Self, ProbabilityDocumentError> {
        let text = std::str::from_utf8(bytes)
            .map_err(|_| ProbabilityDocumentError::MalformedMember("objective"))?;
        let raw = serde_json::value::RawValue::from_string(text.to_owned())
            .map_err(|_| ProbabilityDocumentError::MalformedMember("objective"))?;
        let mut records = read(&[raw], limits, cancel, meter, storage)?;
        match (records.pop(), records.is_empty()) {
            (Some(record), true) => Ok(record),
            _ => Err(ProbabilityDocumentError::MalformedMember("objective")),
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WireRecord<'a> {
    fairness_kind: &'a str,
    granularity: &'a str,
    #[serde(borrow)]
    target: WireTarget<'a>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WireTarget<'a> {
    kind: &'a str,
    #[serde(borrow)]
    declaration: &'a serde_json::value::RawValue,
    name: &'a str,
}

#[implements("FR-1051-AC-25")]
pub(super) fn admit(claim: &CheckedProbabilisticClaim) -> Result<(), ProbabilityDocumentError> {
    if matches!(claim.form(), ProbForm::MeanTime { .. }) {
        return if !claim.fairness().is_empty()
            && matches!(claim.scheduler(), ProbScheduler::Every)
            && fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
                == Some(filament_checked::model::temporal::TemporalProfile::InfiniteTrace)
        {
            Ok(())
        } else {
            Err(ProbabilityDocumentError::Unsupported)
        };
    }
    if matches!(
        &claim.form(),
        ProbForm::Reach {
            target: ReachTarget::Eventually(_),
            ..
        }
    ) {
        return if !claim.fairness().is_empty()
            && matches!(claim.scheduler(), ProbScheduler::Every)
            && fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
                == Some(filament_checked::model::temporal::TemporalProfile::InfiniteTrace)
        {
            Ok(())
        } else {
            Err(ProbabilityDocumentError::Unsupported)
        };
    }
    if matches!(
        &claim.form(),
        ProbForm::Quantile { .. }
            | ProbForm::MeanOfFraction { .. }
            | ProbForm::Probability {
                event: filament_checked::model::probabilistic::Event::Compare { .. },
                ..
            }
    ) {
        return if !claim.fairness().is_empty()
            && matches!(claim.scheduler(), ProbScheduler::Every)
            && fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
                == Some(
                    filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension,
                )
        {
            Ok(())
        } else {
            Err(ProbabilityDocumentError::Unsupported)
        };
    }
    let ProbForm::Probability {
        event:
            filament_checked::model::probabilistic::Event::Formula {
                formula,
                timed_horizon: None,
                ..
            },
        ..
    } = &claim.form()
    else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let profile = fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    if claim.fairness().is_empty()
        || !matches!(claim.scheduler(), ProbScheduler::Every)
        || !super::super::bounded_monitor::BoundedMonitor::supports(formula.formula(), profile)
        || !matches!(
            formula
                .formula()
                .nodes()
                .get(formula.formula().root().index()),
            Some(filament_checked::model::temporal::FormulaNode::Unary {
                operator: filament_checked::model::temporal::UnaryTemporal::Eventually,
                ..
            })
        )
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    Ok(())
}

struct Admission<'a, 'c> {
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    meter: &'a ProbabilityCheck<'c>,
    storage: &'a mut u64,
}
impl Admission<'_, '_> {
    fn identifier(&self, text: &str) -> Result<Identifier, ProbabilityDocumentError> {
        Identifier::construct(text.to_owned(), self.meter.bounds(), self.meter.storage()).map_err(
            |stop| match stop {
                filament_exact::Stop::Semantic(_) => {
                    ProbabilityDocumentError::MalformedMember("objective")
                }
                other => self.meter.stop_error(other),
            },
        )
    }
    fn work(&mut self, amount: u64) -> Result<(), ProbabilityDocumentError> {
        poll(self.cancel)?;
        let mut admission = ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        crate::ProbabilityKeyAdmission::work(&mut admission, amount).map_err(|_| admission.denied())
    }
    fn reserve(&mut self, bytes: usize) -> Result<(), ProbabilityDocumentError> {
        let mut admission = ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        crate::ProbabilityKeyAdmission::reserve(&mut admission, bytes)
            .map_err(|_| admission.denied())
    }
    fn bytes(&mut self, record: &Record) -> Result<Vec<u8>, ProbabilityDocumentError> {
        project_node_key(&record.declaration, self)?;
        self.work(u64::try_from(record.name.as_str().len()).unwrap_or(u64::MAX))?;
        self.encoded(record)
    }
    fn declaration(&mut self, text: &str) -> Result<NodeKey, ProbabilityDocumentError> {
        let mut admission = ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        // The caller keeps the key, which holds the text's bytes.
        admission
            .reserve(text.len())
            .map_err(|_| admission.denied())?;
        let (bounds, storage) = admission.bounds();
        fsl_foundation::node_wire::node_key_from_text(text, bounds, storage).map_err(|stop| {
            match stop {
                filament_exact::Stop::Semantic(_) => {
                    ProbabilityDocumentError::MalformedMember("objective")
                }
                other => admission.stop_error(other),
            }
        })
    }
    fn grow<T>(&mut self, rows: &mut Vec<T>) -> Result<(), ProbabilityDocumentError> {
        if rows.len() == rows.capacity() {
            let capacity = rows.capacity().saturating_mul(2).max(4);
            self.reserve(
                capacity
                    .checked_mul(std::mem::size_of::<T>())
                    .ok_or(ProbabilityDocumentError::KeySizeOverflow)?,
            )?;
            rows.try_reserve_exact(capacity - rows.len())
                .map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?;
        }
        Ok(())
    }
    fn encoded(&mut self, value: &impl Encode) -> Result<Vec<u8>, ProbabilityDocumentError> {
        let mut admission = ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        struct Reserve<'a, 'b, 'c>(&'a mut ProbabilityKeyAdmission<'b, 'c>);
        impl filament_canonical::Reservation for Reserve<'_, '_, '_> {
            fn reserve(
                &mut self,
                bytes: usize,
            ) -> Result<(), filament_canonical::ReservationDenied> {
                crate::ProbabilityKeyAdmission::work(
                    self.0,
                    u64::try_from(bytes).unwrap_or(u64::MAX),
                )
                .map_err(|_| filament_canonical::ReservationDenied)?;
                crate::ProbabilityKeyAdmission::reserve(self.0, bytes)
                    .map_err(|_| filament_canonical::ReservationDenied)
            }
        }
        let result =
            writer::encode_admitted(value, self.limits.bytes, &mut Reserve(&mut admission));
        result.map_err(|error| match error {
            Error::ReservationDenied { .. } => admission.denied(),
            Error::Limit(limit) => {
                exceeded(ProbabilityDocumentLimit::Bytes, limit.bound, limit.required)
            }
            _ => ProbabilityDocumentError::MalformedMember("objective"),
        })
    }
}
impl NodeIdentitySink for Admission<'_, '_> {
    type Error = ProbabilityDocumentError;
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.work(1)
    }
    fn begin_object(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn name(&mut self, _: &'static str) -> Result<(), Self::Error> {
        Ok(())
    }
    fn ordinal(&mut self, _: u64) -> Result<(), Self::Error> {
        Ok(())
    }
    fn text(&mut self, text: &str) -> Result<(), Self::Error> {
        self.work(u64::try_from(text.len()).unwrap_or(u64::MAX))
    }
    fn begin_array(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn end_array(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn end_object(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn push_path<'a>(
        &mut self,
        stack: &mut Vec<NodePathIter<'a>>,
        path: NodePathIter<'a>,
    ) -> Result<(), Self::Error> {
        self.grow(stack)?;
        stack.push(path);
        Ok(())
    }
}

pub(super) fn checked(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<Vec<Record>, ProbabilityDocumentError> {
    checked_with_control(
        system,
        claim,
        limits,
        cancel,
        meter,
        storage,
        &Control::new(cancel),
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn checked_with_control(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    control: &Control<'_>,
) -> Result<Vec<Record>, ProbabilityDocumentError> {
    admit(claim)?;
    records(system, claim, limits, cancel, meter, storage, control)
}

/// The claim's fairness set as canonical, sorted and de-duplicated records,
/// for a form that has already been admitted by its own profile.
#[allow(clippy::too_many_arguments)]
pub(super) fn records(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    control: &Control<'_>,
) -> Result<Vec<Record>, ProbabilityDocumentError> {
    let mut cx = Admission {
        limits,
        cancel,
        meter,
        storage,
    };
    let mut rows: Vec<(Vec<u8>, Record)> = Vec::new();
    for constraint in claim.fairness() {
        cx.work(1)?;
        control.phase(BoundedFairProbabilityPhase::Declaration)?;
        let operation = constraint.operation();
        let key = system
            .declaration_key_with_work(&operation.declaring_type(), &mut |work| cx.work(work))?
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        cx.work(
            u64::try_from(
                key.package
                    .len()
                    .saturating_add(key.node.len())
                    .saturating_add(operation.name().len()),
            )
            .unwrap_or(u64::MAX),
        )?;
        let identity = fsl_semantics::model::key::ModelNodeIdentity::new(
            &key.package,
            "model",
            "object_type",
            &key.node,
        )
        .map_err(|_| ProbabilityDocumentError::MalformedMember("objective"))?;
        identity.project(&mut cx)?;
        let identity = cx.encoded(&identity)?;
        let declaration = cx.declaration(
            std::str::from_utf8(&identity)
                .map_err(|_| ProbabilityDocumentError::MalformedMember("objective"))?,
        )?;
        cx.reserve(operation.name().len())?;
        let record = Record {
            kind: constraint.kind(),
            granularity: constraint.granularity(),
            declaration,
            name: cx.identifier(operation.name())?,
        };
        control.phase(BoundedFairProbabilityPhase::Metadata)?;
        let bytes = cx.bytes(&record)?;
        cx.grow(&mut rows)?;
        let mut at = rows.len();
        while at > 0 {
            cx.work(
                u64::try_from(bytes.len().min(rows[at - 1].0.len()))
                    .unwrap_or(u64::MAX)
                    .saturating_add(1),
            )?;
            if rows[at - 1].0 <= bytes {
                break;
            }
            at -= 1;
        }
        if at > 0 && rows[at - 1].0 == bytes {
            continue;
        }
        rows.insert(at, (bytes, record));
    }
    cx.reserve(rows.len().saturating_mul(std::mem::size_of::<Record>()))?;
    let mut records = Vec::new();
    records
        .try_reserve_exact(rows.len())
        .map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?;
    records.extend(rows.into_iter().map(|(_, record)| record));
    Ok(records)
}

#[derive(Clone)]
pub(super) struct FairGraphAction<I = fsl_eval::simulation::model::ScheduledIdentity> {
    pub(super) identity: Option<I>,
    pub(super) successors: Vec<usize>,
}

pub(super) struct FairGraphState<I = fsl_eval::simulation::model::ScheduledIdentity> {
    pub(super) actions: Vec<FairGraphAction<I>>,
    pub(super) enabled: Vec<I>,
}

#[derive(Clone)]
pub(super) struct FairObligation<I = fsl_eval::simulation::model::ScheduledIdentity> {
    pub(super) operation: String,
    pub(super) kind: FairnessKind,
    pub(super) whole: bool,
    pub(super) identity: Option<I>,
}

/// Independently expand a fair eventuality's concrete model graph and return
/// every non-target state in a maximal fair end component.
#[allow(clippy::too_many_arguments)]
#[implements("FSpec-FR-412-AC-5")]
pub(super) fn non_target_fair_end_component_states(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    graph: &CheckerGraph,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    identity_limits: filament_semantic_value::identity_limits::IdentityLimits,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    expand: Option<&std::collections::BTreeSet<ProbabilityProductKey>>,
) -> Result<std::collections::BTreeSet<ProbabilityProductKey>, ProbabilityDocumentError> {
    let ProbForm::Reach {
        target: ReachTarget::Eventually(predicate),
        ..
    } = &claim.form()
    else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let binding = claim_binding(system, claim, meter.bounds(), meter.storage())?;
    let reference = binding.as_ref().map(|bound| &bound.reference);
    let workload = claim_workload(system, claim)?;
    Ok(fair_end_component_keys(
        system,
        graph,
        Some(predicate),
        reference,
        workload,
        claim.fairness(),
        true,
        limits,
        cancel,
        identity_limits,
        meter,
        storage,
        expand,
    )?
    .into_iter()
    .flatten()
    .collect())
}

/// Independently reconstruct fair maximal end components for an exact
/// checker graph. When `exclude_targets` is true, accepting reachability
/// states are omitted from the recurrent set.
#[allow(clippy::too_many_arguments)]
#[implements("FR-1041-AC-6", "FSpec-FR-412-AC-5", "FR-921-AC-33")]
pub(super) fn fair_end_component_keys(
    system: &ModelSystem<'_>,
    graph: &CheckerGraph,
    target: Option<&filament_checked::model::probabilistic::CheckedPredicate>,
    reference: Option<&ObjectReference>,
    workload: Option<&Workload>,
    constraints: &[filament_semantic_value::fairness::FairnessConstraint],
    exclude_targets: bool,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    identity_limits: filament_semantic_value::identity_limits::IdentityLimits,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    expand: Option<&std::collections::BTreeSet<ProbabilityProductKey>>,
) -> Result<Vec<Vec<ProbabilityProductKey>>, ProbabilityDocumentError> {
    use filament_semantic_value::fairness::FairnessGranularity;
    use fsl_eval::simulation::model::{ModelKeyExpansionError, ScheduledIdentity};
    use std::collections::{BTreeMap, BTreeSet};

    let captured = super::cyclic::CapturedStates::default();
    let expanded = super::cyclic::enumerate_graph_expanding::<
        filament_checked::model::probabilistic::CheckedPredicate,
    >(
        system,
        target,
        reference,
        workload,
        limits,
        cancel,
        identity_limits,
        meter,
        storage,
        exclude_targets,
        true,
        Some(&captured),
        expand,
    )?;
    if expanded.states.keys().ne(graph.states.keys()) {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    let keys: Vec<_> = graph.states.keys().cloned().collect();
    let indices: BTreeMap<_, _> = keys
        .iter()
        .cloned()
        .enumerate()
        .map(|(index, key)| (key, index))
        .collect();
    let mut nodes = Vec::new();
    nodes
        .try_reserve_exact(keys.len())
        .map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?;
    for key in &keys {
        poll(cancel)?;
        let checker_state = graph
            .states
            .get(key)
            .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
        if exclude_targets && checker_state.terminal == Some(true) {
            nodes.push(FairGraphState {
                actions: Vec::new(),
                enabled: Vec::new(),
            });
            continue;
        }
        if checker_state.choices.is_empty() {
            let index = *indices
                .get(key)
                .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
            nodes.push(FairGraphState {
                actions: vec![FairGraphAction {
                    identity: None,
                    successors: vec![index],
                }],
                enabled: Vec::new(),
            });
            continue;
        }
        let state = captured
            .borrow()
            .get(key)
            .cloned()
            .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
        let mut admission =
            ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
        let actions = match system.actions_with_budget(
            &state,
            identity_limits,
            &mut admission.meter().ctx_mut(),
        ) {
            Ok(Ok(actions)) => actions,
            Ok(Err(_)) => return Err(ProbabilityDocumentError::Unsupported),
            Err(error) => {
                return Err(match error {
                    ModelKeyExpansionError::Key(error) => admission.refusal(error),
                    ModelKeyExpansionError::Expansion(stop) => match cancel.tripped() {
                        Some(cause) => ProbabilityDocumentError::Cancelled(cause),
                        None => ProbabilityDocumentError::Build(Box::new(
                            crate::ExactProbBuildIssue::Expansion(stop),
                        )),
                    },
                });
            }
        };
        let mut rows = Vec::new();
        let mut enabled = Vec::new();
        for action in actions {
            let mut successors = BTreeSet::new();
            for draw in action.draws {
                if draw.probability.is_zero() {
                    continue;
                }
                for (_, successor) in draw.successors {
                    let mut admission =
                        ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
                    let bytes = system
                        .state_key_bytes_with_budget(
                            &successor,
                            identity_limits,
                            &admission.meter().ctx(),
                        )
                        .map_err(|error| admission.refusal(error))?;
                    let successor_key = model_product_key_with_budget(
                        reference,
                        &bytes,
                        identity_limits,
                        &admission.meter().ctx(),
                    )
                    .map_err(|error| admission.refusal(error))?;
                    successors.insert(
                        *indices
                            .get(&successor_key)
                            .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?,
                    );
                }
            }
            if successors.is_empty() {
                continue;
            }
            let identity = action.identity;
            if !enabled.contains(&identity) {
                enabled.push(
                    fsl_replay_base::product_action::copy_identity(
                        &identity,
                        meter.bounds(),
                        meter.storage(),
                    )
                    .map_err(|stop| meter.stop_error(stop))?,
                );
            }
            rows.push(FairGraphAction {
                identity: Some(identity),
                successors: successors.into_iter().collect(),
            });
        }
        nodes.push(FairGraphState {
            actions: rows,
            enabled,
        });
    }

    let mut obligations = Vec::new();
    for constraint in constraints {
        let operation = constraint.operation();
        let operation_text = system
            .operation_text(operation.declaring_type(), operation.name())
            .ok_or(ProbabilityDocumentError::Unsupported)?
            .to_owned();
        if constraint.granularity() == FairnessGranularity::Whole {
            obligations.push(FairObligation {
                operation: operation_text,
                kind: constraint.kind(),
                whole: true,
                identity: None,
            });
        } else {
            let mut identities: Vec<ScheduledIdentity> = Vec::new();
            for node in &nodes {
                for action in &node.enabled {
                    if action.operation == operation_text && !identities.contains(action) {
                        identities.push(
                            fsl_replay_base::product_action::copy_identity(
                                action,
                                meter.bounds(),
                                meter.storage(),
                            )
                            .map_err(|stop| meter.stop_error(stop))?,
                        );
                    }
                }
            }
            for identity in identities {
                obligations.push(FairObligation {
                    operation: operation_text.clone(),
                    kind: constraint.kind(),
                    whole: false,
                    identity: Some(identity),
                });
            }
        }
    }

    let universe: BTreeSet<_> = keys
        .iter()
        .enumerate()
        .filter_map(|(index, key)| {
            (!exclude_targets
                || graph
                    .states
                    .get(key)
                    .is_some_and(|state| state.terminal != Some(true)))
            .then_some(index)
        })
        .collect();
    let fair_components = reconstructed_components(
        &nodes,
        &obligations,
        universe,
        limits,
        cancel,
        meter,
        storage,
    )?;
    Ok(fair_components
        .into_iter()
        .map(|component| {
            component
                .into_iter()
                .map(|index| keys[index].clone())
                .collect()
        })
        .collect())
}

/// Refine source-reconstructed enabled/taken relations without enumerating
/// another model graph. Callers derive every region's enabled identities.
#[allow(clippy::too_many_arguments)]
#[implements("FR-1041-AC-6", "FR-921-AC-33", "FR-924-AC-10")]
pub(super) fn reconstructed_components(
    nodes: &[FairGraphState],
    obligations: &[FairObligation],
    universe: std::collections::BTreeSet<usize>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<Vec<std::collections::BTreeSet<usize>>, ProbabilityDocumentError> {
    reconstructed_components_by(
        nodes,
        obligations,
        universe,
        |identity, operation| identity.operation == operation,
        limits,
        cancel,
        meter,
        storage,
    )
}

/// The existing original fairness refinement with an authenticated identity
/// adapter. Timed source graphs retain complete Schedule selectors; legacy
/// graphs keep their original ScheduledIdentity wrapper and behavior.
#[allow(clippy::too_many_arguments)]
#[implements("FR-1041-AC-6", "FR-921-AC-33", "FR-924-AC-10")]
pub(super) fn reconstructed_components_by<I: PartialEq>(
    nodes: &[FairGraphState<I>],
    obligations: &[FairObligation<I>],
    universe: std::collections::BTreeSet<usize>,
    matches_operation: impl Fn(&I, &str) -> bool,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<Vec<std::collections::BTreeSet<usize>>, ProbabilityDocumentError> {
    use filament_semantic_value::fairness::FairnessKind;
    use std::collections::VecDeque;
    let mut refinement = Admission {
        limits,
        cancel,
        meter,
        storage,
    };
    refinement.work(1)?;
    for state in &universe {
        refinement.work(1)?;
        if *state >= nodes.len() {
            return Err(ProbabilityDocumentError::Malformed);
        }
    }
    for node in nodes {
        for action in &node.actions {
            for successor in &action.successors {
                refinement.work(1)?;
                if *successor >= nodes.len() {
                    return Err(ProbabilityDocumentError::Malformed);
                }
            }
        }
    }
    let mut pending: VecDeque<_> = maximal_mecs(nodes, universe, &mut refinement)?.into();
    let mut fair_components = Vec::new();
    while let Some(candidate) = pending.pop_front() {
        refinement.work(1)?;
        let mut rejected = false;
        let mut split = None;
        for obligation in obligations {
            refinement.work(1)?;
            let mut enabled = Vec::with_capacity(candidate.len());
            let mut any_enabled = false;
            let mut all_enabled = true;
            for state in &candidate {
                refinement.work(1)?;
                let mut enabled_at_state = false;
                for identity in &nodes[*state].enabled {
                    refinement.work(1)?;
                    enabled_at_state |= matches_operation(identity, &obligation.operation)
                        && (obligation.whole || obligation.identity.as_ref() == Some(identity));
                }
                any_enabled |= enabled_at_state;
                all_enabled &= enabled_at_state;
                enabled.push(enabled_at_state);
            }
            let mut taken = false;
            for state in &candidate {
                refinement.work(1)?;
                for action in &nodes[*state].actions {
                    refinement.work(1)?;
                    let matches_obligation = action.identity.as_ref().is_some_and(|identity| {
                        matches_operation(identity, &obligation.operation)
                            && (obligation.whole || obligation.identity.as_ref() == Some(identity))
                    });
                    if matches_obligation {
                        let mut internal = true;
                        for successor in &action.successors {
                            refinement.work(1)?;
                            internal &= candidate.contains(successor);
                        }
                        if !internal {
                            continue;
                        }
                        taken = true;
                        break;
                    }
                }
                if taken {
                    break;
                }
            }
            if taken {
                continue;
            }
            match obligation.kind {
                FairnessKind::Weak if !enabled.is_empty() && all_enabled => {
                    rejected = true;
                    break;
                }
                FairnessKind::Strong if any_enabled => {
                    let retained = retain_disabled_states(&candidate, &enabled, &mut refinement)?;
                    split = Some(maximal_mecs(nodes, retained, &mut refinement)?);
                    break;
                }
                _ => {}
            }
        }
        if rejected {
            continue;
        }
        if let Some(children) = split {
            pending.extend(children);
        } else {
            fair_components.push(candidate);
        }
    }

    Ok(fair_components)
}

#[implements("FR-1041-AC-6")]
fn retain_disabled_states(
    candidate: &std::collections::BTreeSet<usize>,
    enabled: &[bool],
    refinement: &mut Admission<'_, '_>,
) -> Result<std::collections::BTreeSet<usize>, ProbabilityDocumentError> {
    retain_disabled_states_observed(candidate, enabled, refinement, |_| {})
}

fn retain_disabled_states_observed(
    candidate: &std::collections::BTreeSet<usize>,
    enabled: &[bool],
    refinement: &mut Admission<'_, '_>,
    mut before_state: impl FnMut(usize),
) -> Result<std::collections::BTreeSet<usize>, ProbabilityDocumentError> {
    debug_assert_eq!(candidate.len(), enabled.len());
    let mut retained = std::collections::BTreeSet::new();
    for (state, is_enabled) in candidate.iter().copied().zip(enabled.iter().copied()) {
        before_state(state);
        refinement.work(1)?;
        if !is_enabled {
            retained.insert(state);
        }
    }
    Ok(retained)
}

#[implements("FR-1041-AC-6")]
fn maximal_mecs<I>(
    nodes: &[FairGraphState<I>],
    initial: std::collections::BTreeSet<usize>,
    refinement: &mut Admission<'_, '_>,
) -> Result<Vec<std::collections::BTreeSet<usize>>, ProbabilityDocumentError> {
    maximal_mecs_observed(nodes, initial, refinement, |_| {})
}

fn maximal_mecs_observed<I>(
    nodes: &[FairGraphState<I>],
    initial: std::collections::BTreeSet<usize>,
    refinement: &mut Admission<'_, '_>,
    mut before_state: impl FnMut(usize),
) -> Result<Vec<std::collections::BTreeSet<usize>>, ProbabilityDocumentError> {
    use std::collections::{BTreeSet, VecDeque};
    let mut pending = VecDeque::from([initial]);
    let mut result = Vec::new();
    while let Some(mut candidate) = pending.pop_front() {
        refinement.work(1)?;
        loop {
            let mut retained = BTreeSet::new();
            for state in candidate.iter().copied() {
                before_state(state);
                refinement.work(1)?;
                let mut closed = false;
                for action in &nodes[state].actions {
                    refinement.work(1)?;
                    let mut internal = true;
                    for successor in &action.successors {
                        refinement.work(1)?;
                        internal &= candidate.contains(successor);
                    }
                    closed |= internal;
                }
                if closed {
                    retained.insert(state);
                }
            }
            if retained == candidate {
                break;
            }
            candidate = retained;
            if candidate.is_empty() {
                break;
            }
        }
        if candidate.is_empty() {
            continue;
        }
        let mut adjacency = vec![Vec::new(); nodes.len()];
        for state in &candidate {
            refinement.work(1)?;
            for action in &nodes[*state].actions {
                refinement.work(1)?;
                let mut internal = true;
                for successor in &action.successors {
                    refinement.work(1)?;
                    internal &= candidate.contains(successor);
                }
                if internal {
                    adjacency[*state].extend(action.successors.iter().copied());
                }
            }
            adjacency[*state].sort_unstable();
            adjacency[*state].dedup();
        }
        let components = fair_sccs(&adjacency, &candidate, refinement)?;
        if components.len() == 1 && components[0] == candidate {
            result.push(candidate);
        } else {
            pending.extend(components);
        }
    }
    Ok(result)
}

#[implements("FR-1041-AC-6")]
fn fair_sccs(
    adjacency: &[Vec<usize>],
    states: &std::collections::BTreeSet<usize>,
    refinement: &mut Admission<'_, '_>,
) -> Result<Vec<std::collections::BTreeSet<usize>>, ProbabilityDocumentError> {
    let mut reverse = vec![Vec::new(); adjacency.len()];
    for from in states {
        refinement.work(1)?;
        for to in &adjacency[*from] {
            refinement.work(1)?;
            if states.contains(to) {
                reverse[*to].push(*from);
            }
        }
    }
    let selected: Vec<_> = (0..adjacency.len())
        .map(|state| states.contains(&state))
        .collect();
    let mut account = |event| match event {
        ComponentVisit::OrderRoot
        | ComponentVisit::OrderStep
        | ComponentVisit::AssignmentRoot
        | ComponentVisit::AssignmentNode
        | ComponentVisit::AssignmentEdge => refinement.work(1),
        ComponentVisit::OrderNode | ComponentVisit::TarjanStep => Ok(()),
    };
    let (_, components) = crate::certificate::scc::component_assignment_with_visits(
        adjacency,
        &reverse,
        Some(&selected),
        &mut account,
        || ProbabilityDocumentError::Malformed,
    )?;
    Ok(components
        .into_iter()
        .map(|component| component.into_iter().collect())
        .collect())
}

pub(super) fn same(
    expected: &[Record],
    offered: &[Record],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<bool, ProbabilityDocumentError> {
    let mut cx = Admission {
        limits,
        cancel,
        meter,
        storage,
    };
    cx.work(1)?;
    if expected.len() != offered.len() {
        return Ok(false);
    }
    for (expected, offered) in expected.iter().zip(offered) {
        let expected = cx.bytes(expected)?;
        let offered = cx.bytes(offered)?;
        cx.work(
            u64::try_from(expected.len().min(offered.len()))
                .unwrap_or(u64::MAX)
                .saturating_add(1),
        )?;
        if expected != offered {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn admit_encoding(
    records: &[Record],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<(), ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut cx = Admission {
        limits,
        cancel,
        meter,
        storage: &mut storage,
    };
    for record in records {
        cx.bytes(record)?;
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
pub(super) fn read(
    records: &[Box<serde_json::value::RawValue>],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<Vec<Record>, ProbabilityDocumentError> {
    let mut cx = Admission {
        limits,
        cancel,
        meter,
        storage,
    };
    let mut result = Vec::new();
    let mut previous: Option<Vec<u8>> = None;
    for raw in records {
        cx.work(u64::try_from(raw.get().len()).unwrap_or(u64::MAX))?;
        let wire: WireRecord<'_> = serde_json::from_str(raw.get())
            .map_err(|_| ProbabilityDocumentError::MalformedMember("objective"))?;
        cx.reserve(wire.target.name.len())?;
        let record = Record {
            kind: match wire.fairness_kind {
                "weak" => FairnessKind::Weak,
                "strong" => FairnessKind::Strong,
                _ => return Err(ProbabilityDocumentError::MalformedMember("objective")),
            },
            granularity: match wire.granularity {
                "whole" => FairnessGranularity::Whole,
                "each" => FairnessGranularity::Each,
                _ => return Err(ProbabilityDocumentError::MalformedMember("objective")),
            },
            declaration: cx.declaration(wire.target.declaration.get())?,
            name: cx.identifier(wire.target.name)?,
        };
        if wire.target.kind != "operation" {
            return Err(ProbabilityDocumentError::MalformedMember("objective"));
        }
        let bytes = cx.bytes(&record)?;
        if previous.as_ref().is_some_and(|previous| previous >= &bytes) {
            return Err(ProbabilityDocumentError::MalformedMember("objective"));
        }
        previous = Some(bytes);
        cx.grow(&mut result)?;
        result.push(record);
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    fn limits() -> ProbabilityDocumentLimits {
        ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 64_000_000,
            states: 128,
            edges: 1024,
            scalar_bits: 128,
            state_edge_visits: u64::MAX,
        }
    }

    #[trace("FR-1041-AC-6", "FR-921-AC-33")]
    #[test]
    fn general_fair_region_refinement_retains_weak_and_splits_strong_enabledness() {
        let identity = fsl_eval::simulation::model::ScheduledIdentity {
            operation: "B".into(),
            receiver: {
                let fixture = FixtureContext::new();
                let object = filament_exact::ObjectId::construct(
                    "receiver".to_owned(),
                    fixture.bounds(),
                    fixture.storage(),
                )
                .expect("the receiver identifier is admitted");
                filament_exact::ObjectReference::construct(
                    crate::fixture_universe(1),
                    crate::fixture_effective(2),
                    object,
                    fixture.bounds(),
                    fixture.storage(),
                )
                .expect("the scheduled receiver is admitted")
            },
            arguments: Vec::new(),
        };
        let nodes = vec![
            FairGraphState {
                actions: vec![FairGraphAction {
                    identity: None,
                    successors: vec![1],
                }],
                enabled: vec![identity],
            },
            FairGraphState {
                actions: vec![
                    FairGraphAction {
                        identity: None,
                        successors: vec![0],
                    },
                    FairGraphAction {
                        identity: None,
                        successors: vec![1],
                    },
                ],
                enabled: Vec::new(),
            },
        ];
        let cancel = Cancel::new();
        for (kind, expected) in [
            (
                FairnessKind::Weak,
                vec![[0, 1]
                    .into_iter()
                    .collect::<std::collections::BTreeSet<_>>()],
            ),
            (
                FairnessKind::Strong,
                vec![[1].into_iter().collect::<std::collections::BTreeSet<_>>()],
            ),
        ] {
            let obligation = FairObligation {
                operation: "B".into(),
                kind,
                whole: true,
                identity: None,
            };
            let own_bounds = ProbabilityBounds::new(&limits(), &Cancel::new());
            let own_check = ProbabilityCheck::start(&own_bounds);
            let meter = &own_check;
            let result = reconstructed_components(
                &nodes,
                &[obligation],
                [0, 1].into_iter().collect(),
                limits(),
                &cancel,
                meter,
                &mut 0,
            )
            .unwrap();
            assert_eq!(result, expected);
        }
    }

    /// Trace: FR-1041-AC-6. The independently reconstructed checker MEC walk
    /// spends work before processing its candidate.
    #[trace("TC-3150", "FR-1041-AC-6")]
    #[test]
    fn fair_checker_mec_refinement_stops_at_its_work_limit() {
        let nodes: Vec<FairGraphState> = vec![FairGraphState {
            actions: vec![FairGraphAction {
                identity: None,
                successors: vec![0],
            }],
            enabled: Vec::new(),
        }];
        let cancel = Cancel::new();
        let mut limits = limits();
        limits.state_edge_visits = 0;
        let own_bounds = ProbabilityBounds::new(&limits, &Cancel::new());
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut admission = Admission {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };

        assert!(matches!(
            maximal_mecs(&nodes, [0].into_iter().collect(), &mut admission),
            Err(ProbabilityDocumentError::Stopped(_))
        ));
    }

    /// Trace: FR-1041-AC-6. Checker MEC traversal observes cancellation while
    /// charging its refinement work.
    #[trace("TC-3150", "FR-1041-AC-6")]
    #[test]
    fn fair_checker_mec_refinement_polls_cancellation() {
        let nodes: Vec<FairGraphState<()>> = [1, 0].into_iter().map(|successor| FairGraphState {
            actions: vec![FairGraphAction { identity: None, successors: vec![successor] }],
            enabled: vec![],
        }).collect();
        assert_mid_component_cancel(|admission, stop| {
            maximal_mecs_observed(&nodes, [0, 1].into_iter().collect(), admission, stop)
                .map(|components| {
                    assert_eq!(components, [[0, 1].into_iter().collect::<std::collections::BTreeSet<_>>()]);
                })
        });
    }

    /// Trace: FR-1041-AC-6. Strong-fairness splitting charges each candidate
    /// state and stops promptly when its work budget or cancellation is reached.
    #[trace("TC-3150", "FR-1041-AC-6")]
    #[test]
    fn fair_checker_strong_split_stops_at_its_work_bound() {
        let candidate = [0, 1, 2].into_iter().collect();
        let enabled = [true, false, true];
        let cancel = Cancel::new();
        let mut bounded = limits();
        bounded.state_edge_visits = 2;
        let own_bounds = ProbabilityBounds::new(&bounded, &Cancel::new());
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut admission = Admission {
            limits: bounded,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        assert!(matches!(
            retain_disabled_states(&candidate, &enabled, &mut admission),
            Err(ProbabilityDocumentError::Stopped(_))
        ));
    }

    #[trace("TC-3150", "FR-1041-AC-6")]
    #[test]
    fn fair_checker_strong_split_polls_cancellation_at_an_exact_charge() {
        let candidate = [0, 1].into_iter().collect();
        assert_mid_component_cancel(|admission, stop| {
            retain_disabled_states_observed(&candidate, &[false, true], admission, stop)
                .map(|retained| assert_eq!(retained, [0].into_iter().collect::<std::collections::BTreeSet<_>>()))
        });
    }

    fn assert_mid_component_cancel(
        walk: impl Fn(&mut Admission<'_, '_>, &mut dyn FnMut(usize)) -> Result<(), ProbabilityDocumentError>,
    ) {
        use filament_exact::CancelCause;

        for expected in [None, Some(CancelCause::Requested), Some(CancelCause::Deadline)] {
            let cancel = Cancel::new();
            let limits = limits();
            let bounds = ProbabilityBounds::new(&limits, &cancel);
            let meter = ProbabilityCheck::start(&bounds);
            let mut storage = 0;
            let mut admission = Admission { limits, cancel: &cancel, meter: &meter, storage: &mut storage };
            let mut reached_first = false;
            let result = walk(&mut admission, &mut |state| {
                if state == 0 {
                    reached_first = true;
                } else if let Some(cause) = expected {
                    assert!(reached_first, "the first state completed before the second charge");
                    cancel.cancel(cause);
                }
            });
            assert!(reached_first);
            match expected {
                None => result.unwrap(),
                Some(cause) => assert!(matches!(result, Err(ProbabilityDocumentError::Cancelled(found)) if found == cause)),
            }
        }
    }

    #[trace("TC-1406", "FR-201-AC-50")]
    #[test]
    fn shared_structural_metadata_walk_admits_deep_nodes_and_text_before_writing() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let fixture = FixtureContext::new();
                let mut declaration = NodeKey::construct(
                    "pkg".to_owned(),
                    vec![filament_exact::PathSegment::Text("leaf".repeat(2048))],
                    0,
                    fixture.bounds(),
                    fixture.storage(),
                )
                .unwrap();
                for _ in 0..1024 {
                    declaration = NodeKey::construct(
                        "pkg".to_owned(),
                        vec![filament_exact::PathSegment::Node(declaration)],
                        0,
                        fixture.bounds(),
                        fixture.storage(),
                    )
                    .unwrap();
                }
                let record = Record {
                    kind: FairnessKind::Weak,
                    granularity: FairnessGranularity::Each,
                    declaration,
                    name: Identifier::construct(
                        "tick".to_owned(),
                        fixture.bounds(),
                        fixture.storage(),
                    )
                    .unwrap(),
                };
                let cancel = Cancel::new();
                let own_bounds = ProbabilityBounds::new(&limits(), &Cancel::new());
                let own_check = ProbabilityCheck::start(&own_bounds);
                let meter = &own_check;
                let mut storage = 0;
                let bytes = Admission {
                    limits: limits(),
                    cancel: &cancel,
                    meter,
                    storage: &mut storage,
                }
                .bytes(&record)
                .unwrap();
                let raw =
                    serde_json::value::RawValue::from_string(String::from_utf8(bytes).unwrap())
                        .unwrap();
                let records = read(&[raw], limits(), &cancel, meter, &mut storage).unwrap();
                assert!(same(
                    std::slice::from_ref(&record),
                    &records,
                    limits(),
                    &cancel,
                    meter,
                    &mut storage
                )
                .unwrap());
                for cap in 0..3 {
                    let mut bound = limits();
                    match cap {
                        0 => bound.bytes = 32,
                        1 => bound.storage_bytes = 0,
                        2 => bound.state_edge_visits = 10,
                        _ => unreachable!(),
                    }
                    let own_bounds = ProbabilityBounds::new(&bound, &Cancel::new());
                    let own_check = ProbabilityCheck::start(&own_bounds);
                    let meter = &own_check;
                    let mut storage = 0;
                    assert!(matches!(
                        Admission {
                            limits: bound,
                            cancel: &cancel,
                            meter,
                            storage: &mut storage
                        }
                        .bytes(&record),
                        Err(ProbabilityDocumentError::Limit { .. }
                            | ProbabilityDocumentError::Stopped(_))
                    ));
                }
                let text = fsl_foundation::node_wire::node_key_to_text(
                    &record.declaration,
                    meter.bounds(),
                    meter.storage(),
                )
                .unwrap();
                let mut bound = limits();
                bound.storage_bytes = 0;
                let own_bounds = ProbabilityBounds::new(&bound, &Cancel::new());
                let own_check = ProbabilityCheck::start(&own_bounds);
                let meter = &own_check;
                assert!(matches!(
                    Admission {
                        limits: bound,
                        cancel: &cancel,
                        meter,
                        storage: &mut 0
                    }
                    .declaration(&text),
                    Err(ProbabilityDocumentError::Limit {
                        limit: ProbabilityDocumentLimit::StorageBytes,
                        ..
                    })
                ));
                for cause in [CancelCause::Requested, CancelCause::Deadline] {
                    let cancel = Cancel::new();
                    cancel.cancel(cause);
                    let own_bounds = ProbabilityBounds::new(&limits(), &Cancel::new());
                    let own_check = ProbabilityCheck::start(&own_bounds);
                    let meter = &own_check;
                    assert!(matches!(Admission {
                            limits: limits(),
                            cancel: &cancel,
                            meter,
                            storage: &mut 0
                        }
                        .declaration(&text), Err(ProbabilityDocumentError::Cancelled(actual)) if actual == cause));
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
