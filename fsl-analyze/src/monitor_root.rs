// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-251 "Plan root" and FR-487: the public handoff from a timed clause of a
//! unit to its tick-monitor plan-root package.
//!
//! [`emit_plan_root`] compiles the unit, derives the plan for the named
//! clause and target, generates the four entries as source (FR-251
//! "Transitions"), appends them to the same unit so that the one checker
//! gives them their types, compiles that unit again, requires it to derive the
//! very same plan, and writes the plan-root node and the declaration-less
//! entry functions onto the emitted package. The caller reads the returned
//! bytes through Contract IR's strict reader; nothing here is read back or
//! admitted by a second scheme.
//!
//! The entries are checked beside the clause, in its unit, so the handoff
//! takes the authored unit rather than a checked package: a checked package
//! carries no source to append to. The unit imports no library: the base
//! package is read back for the writer, and a dependency's admitted package
//! is not part of this request.

use filament_exact::{Bounds, Cancel, Stop, StorageBudget};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::SourceIdentity;
use fsl_package::{emit_monitor_plan_over, CheckedPackage, Emission, EmitRefusal, MonitorPlanWire};
use fsl_replay::spine::{
    check, refusal_or_fault, select, CheckedUnit, DependencyInput, ParseRequest, SpineLimits,
};
use fsl_replay::{
    MonitorPlanRefusal, MonitorTarget, ReplayRefusal, TimedMonitorPlan, TimingObligation,
    TimingObligationSettings,
};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;

use crate::monitor_entries::{names, render, spec_from_plan, WIRE_FIELD_NAMES};
use crate::monitor_plan::produce;

mod order;
mod progress;
pub use order::{
    ModelStepOrder, ModelStepOrderError, ModelStepOrderRefusal, ModelStepOrderRefusalCode,
};
pub use progress::{
    admit_progress_view, AdmittedPlanAuthority, PlanAuthorityRefusal, PlanAuthorityRefusalCode,
    PlanAuthoritySelection, PlanAuthorityValidationCaps, ProgressSelectionRefusalCode,
};

/// The authored unit and the selection the plan root is written for.
#[derive(Clone, Copy, Debug)]
pub struct PlanRootRequest<'a> {
    /// The unit's source identity.
    pub source: &'a SourceIdentity,
    /// The path the unit is displayed as.
    pub path: &'a str,
    /// The unit's bytes as authored, with the model time source and
    /// temporal profile its clause needs to emit already declared.
    pub bytes: &'a [u8],
    /// The domain package documents the unit's `model` declarations select.
    pub packages: &'a ModelPackageInput,
    /// The manifest name of the emitted package.
    pub package_name: &'a LibraryName,
    /// The compile limits.
    pub limits: SpineLimits,
    /// The authored name of the temporal clause to monitor.
    pub clause: &'a str,
    /// The target premise (counter, unit, width, uncertainty, rate, gap,
    /// activation capacity).
    pub target: &'a MonitorTarget,
    /// The FR-252 timing-obligation settings.
    pub settings: &'a TimingObligationSettings,
    /// The caller's route bounds, shared by both checked-unit passes.
    pub bounds: &'a Bounds,
    /// The caller's route storage owner, shared by both checked-unit passes.
    pub storage: &'a StorageBudget,
}

/// The plan, its timing obligations and the package that carries it.
#[derive(Debug)]
pub struct PlanRoot {
    /// The derived plan.
    plan: TimedMonitorPlan,
    /// The FR-252 timing obligations of the plan.
    settings: TimingObligationSettings,
    /// The checked-package v2 bytes holding the one `temporal`/
    /// `monitor_plan` node and the four declaration-less entry functions.
    emission: Emission,
    checked_unit: CheckedUnit,
}

impl PlanRoot {
    /// The immutable plan derived beside this root's emission.
    pub fn plan(&self) -> &TimedMonitorPlan {
        &self.plan
    }

    /// The timing obligations derived with this root's plan.
    pub fn obligations(&self) -> [TimingObligation<'_>; 2] {
        fsl_replay::plan_obligations(&self.plan, &self.settings)
    }

    /// Lend only this plan's extracted timing obligations to its original
    /// checked clause occurrence. The agreement horizon and arithmetic
    /// premises stay attached to this root's derivation.
    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    pub fn timing_members(&self, occurrence: &OccurrenceKey) -> Option<[TimingObligation<'_>; 2]> {
        (self.plan.subject().occurrence() == occurrence).then(|| self.obligations())
    }

    /// The original final emission, including its retained witness rows.
    pub fn emission(&self) -> &Emission {
        &self.emission
    }

    /// The original checked unit, including generated entries, from which
    /// this root's final emission was written. This retains checked source
    /// facts; it does not admit event order or observation progress.
    /// Node keys are the checker's original keys, before final writer
    /// renames. Use the emission's retained rows for final-package joins.
    pub fn checked_unit(&self) -> &CheckedUnit {
        &self.checked_unit
    }
}

/// Why no plan root was produced.
#[derive(Debug, thiserror::Error)]
pub enum PlanRootRefusal {
    /// A front-end stage refused the unit, or the unit with its entries.
    #[error("the unit does not compile: {0}")]
    FrontEnd(Box<ReplayRefusal>),
    /// No temporal clause of the unit has this name.
    #[error("the unit has no temporal clause named {clause}")]
    UnknownClause {
        /// The requested authored clause name.
        clause: String,
    },
    /// Several temporal clauses of the unit have this name.
    #[error("the unit has several temporal clauses named {clause}")]
    AmbiguousClause {
        /// The requested authored clause name.
        clause: String,
    },
    /// The clause and target derive no complete program (FR-251 "Fault
    /// boundary").
    #[error("the clause derives no plan: {0}")]
    Plan(#[from] MonitorPlanRefusal),
    /// The unit with the entries appended derives a different plan than the
    /// unit alone, so the entries do not belong to the plan.
    #[error("the unit with its entries derives a different plan")]
    EntriesChangedThePlan,
    /// The plan-root writer refused.
    #[error("the plan root cannot be written: {0}")]
    Write(#[from] EmitRefusal),
    /// A bounded operation stopped while deriving or printing the plan.
    #[error("the plan root stopped: {0:?}")]
    Stopped(Stop),
}

fn front_end(failure: fsl_replay::spine::FrontEndFailure) -> PlanRootRefusal {
    PlanRootRefusal::FrontEnd(Box::new(match refusal_or_fault(failure) {
        Ok(refusal) => ReplayRefusal::Recompile {
            refusal,
            pointer: None,
        },
        Err(fsl_replay::spine::FrontEndStop::Cancelled(cause)) => {
            ReplayRefusal::ValueMaterialization(Stop::Cancelled { cause })
        }
        Err(fsl_replay::spine::FrontEndStop::Kernel(stop)) => {
            ReplayRefusal::ValueMaterialization(stop)
        }
        Err(fsl_replay::spine::FrontEndStop::Fault(fault)) => ReplayRefusal::Fault(fault),
    }))
}

#[ix_trace_rs::implements("NFR-141-AC-10")]
fn compile(
    parser: &fsl_cst::ParserContext,
    request: &PlanRootRequest<'_>,
    bytes: &[u8],
    cancel: &Cancel,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CheckedUnit, PlanRootRefusal> {
    let parsed = fsl_replay::spine::parse_with_context(
        &ParseRequest {
            source: request.source,
            path: request.path,
            bytes,
        },
        request.limits.source,
        cancel,
        parser,
    )
    .map_err(front_end)?
    .into_value();
    let admitted = select(
        &parsed,
        request.packages,
        request.limits.model,
        bounds,
        storage,
    )
    .map_err(front_end)?
    .into_value();
    let checked = check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            request.package_name.as_str().to_owned(),
            &admitted,
            &DependencyInput::default(),
            request.limits,
            bounds,
            storage,
        ),
    )
    .map_err(front_end)?
    .into_value();
    Ok(checked)
}

/// The one clause named `name` of `package`, by authored name.
fn clause_of<'p>(
    package: &'p CheckedPackage,
    name: &str,
) -> Result<&'p filament_checked::model::temporal::CheckedTemporalClauseNode, PlanRootRefusal> {
    let mut named = package
        .checked()
        .temporal_clauses()
        .iter()
        .filter(|node| node.clause().name() == name);
    let first = named.next().ok_or_else(|| PlanRootRefusal::UnknownClause {
        clause: name.to_owned(),
    })?;
    if named.next().is_some() {
        return Err(PlanRootRefusal::AmbiguousClause {
            clause: name.to_owned(),
        });
    }
    Ok(first)
}

/// Produce the plan-root package of `request`'s clause and target.
#[ix_trace_rs::implements("NFR-141-AC-10")]
pub fn emit_plan_root(
    request: &PlanRootRequest<'_>,
    cancel: &Cancel,
) -> Result<PlanRoot, PlanRootRefusal> {
    let parser = fsl_cst::ParserContext::new();
    let authored = compile(
        &parser,
        request,
        request.bytes,
        cancel,
        request.bounds,
        request.storage,
    )?;
    let node = clause_of(authored.package(), request.clause)?;
    let plan = produce(
        authored.package(),
        request.package_name.clone(),
        node.clause(),
        request.target,
        cancel,
    )
    .map_err(monitor_plan_failure)?;
    let entries =
        render(&spec_from_plan(&plan, request.bounds, request.storage).map_err(entry_failure)?);

    let mut with_entries = request.bytes.to_vec();
    with_entries.push(b'\n');
    with_entries.extend_from_slice(entries.as_bytes());
    let combined = compile(
        &parser,
        request,
        &with_entries,
        cancel,
        request.bounds,
        request.storage,
    )?;
    let node = clause_of(combined.package(), request.clause)?;
    let again = produce(
        combined.package(),
        request.package_name.clone(),
        node.clause(),
        request.target,
        cancel,
    )
    .map_err(monitor_plan_failure)?;
    if !again
        .id()
        .same(&plan.id(), request.bounds, request.storage)
        .map_err(PlanRootRefusal::Stopped)?
    {
        return Err(PlanRootRefusal::EntriesChangedThePlan);
    }

    let emitted =
        crate::provider::emit_selected(combined.package(), &[], request.limits.package.emit())?;
    let mut evidence = emitted.evidence().clone();
    for (identity, document) in request.packages {
        // A document the evidence already holds is the same document: the
        // reader refuses a conflicting one when the base is read back.
        let _ =
            evidence.insert_domain_package_document(identity.as_str(), document.to_json_bytes());
    }
    let premises = plan.root_premises();
    let buffers: Vec<(usize, u64)> = plan
        .buffers()
        .iter()
        .map(|(id, capacity)| (id.index(), *capacity))
        .collect();
    let key = node.identity();
    let wire = MonitorPlanWire {
        clause: key,
        clause_occurrence: node.claim().ordinal(),
        formula: plan.program().formula(),
        counter: &premises.counter,
        counter_width_bits: premises.counter_width_bits,
        max_reading_gap: premises.max_reading_gap,
        max_event_rate: &premises.max_event_rate,
        uncertainty: &premises.uncertainty,
        buffers: &buffers,
        tick_unit: plan.binding().unit(),
        activation_capacity: premises.activation_capacity,
        state: names::STATE,
        inputs: names::INPUTS,
        scope: names::SCOPE,
        result: names::RESULT,
        entries: [
            names::INIT,
            names::ON_EVENT,
            names::ON_WATERMARK,
            names::ON_GAP,
        ],
        renamed_records: &["Instance", "Activation", "LimitReached"],
        renames: &WIRE_FIELD_NAMES,
    };
    let emission = emit_monitor_plan_over(
        &emitted,
        request.package_name.clone(),
        &evidence,
        &wire,
        request.limits.imports,
        request.limits.package.emit(),
        request.bounds,
        request.storage,
    )
    .map_err(|error| match error {
        EmitRefusal::Stopped(stop) => PlanRootRefusal::Stopped(*stop),
        other => PlanRootRefusal::Write(other),
    })?;
    Ok(PlanRoot {
        plan,
        settings: request.settings.clone(),
        emission,
        checked_unit: combined,
    })
}

fn monitor_plan_failure(error: crate::monitor_plan::MonitorPlanError) -> PlanRootRefusal {
    match error {
        crate::monitor_plan::MonitorPlanError::Refused(refusal) => PlanRootRefusal::Plan(refusal),
        crate::monitor_plan::MonitorPlanError::Stopped(stop) => PlanRootRefusal::Stopped(stop),
    }
}

fn entry_failure(error: crate::monitor_entries::EntryError) -> PlanRootRefusal {
    match error {
        crate::monitor_entries::EntryError::Refused(refusal) => {
            PlanRootRefusal::Plan(refusal.into())
        }
        crate::monitor_entries::EntryError::Stopped(stop) => PlanRootRefusal::Stopped(stop),
    }
}

#[cfg(test)]
mod front_end_stop_adapter_tests {
    use super::{front_end, PlanRootRefusal};
    use filament_exact::{CancelCause, PhysicalStop, Stop};
    use filament_semantic_value::catalog::Category;
    use fsl_foundation::diagnostic::StageFailure;
    use fsl_replay::spine::FrontEndFailure;
    use ix_trace_rs::trace;

    fn refusal(failure: FrontEndFailure) -> Box<fsl_replay::ReplayRefusal> {
        let PlanRootRefusal::FrontEnd(refusal) = front_end(failure) else {
            panic!("a front-end failure remains a front-end refusal");
        };
        refusal
    }

    #[test]
    #[trace("FR-276-AC-5", "FR-286-AC-5")]
    fn cancelled_front_end_failure_is_an_incomplete_cancellation() {
        let failure: FrontEndFailure = StageFailure::Cancelled(CancelCause::Deadline);
        let refusal = refusal(failure);

        assert!(matches!(
            refusal.as_ref(),
            fsl_replay::ReplayRefusal::ValueMaterialization(Stop::Cancelled {
                cause: CancelCause::Deadline
            })
        ));
        assert_eq!(refusal.code().category(), Category::Incomplete);
    }

    #[test]
    #[trace("FR-277-AC-4")]
    fn unrecordable_physical_stop_is_an_incomplete_raw_stop() {
        let stop = Stop::Physical(PhysicalStop::Capacity {
            requested: filament_exact::Needed::Exact(37),
        });
        let failure: FrontEndFailure = StageFailure::Stopped(stop.clone());
        let refusal = refusal(failure);

        assert!(matches!(
            refusal.as_ref(),
            fsl_replay::ReplayRefusal::ValueMaterialization(actual) if actual == &stop
        ));
        assert_eq!(refusal.code().category(), Category::Incomplete);
    }

    #[test]
    fn front_end_fault_remains_a_fault() {
        let failure: FrontEndFailure = StageFailure::Fault(
            filament_semantic_value::catalog::InternalFault::new(
                "monitor-test",
                "front-end-fault",
            ),
        );
        let refusal = refusal(failure);

        assert!(matches!(
            refusal.as_ref(),
            fsl_replay::ReplayRefusal::Fault(fault)
                if fault.invariant() == "front-end-fault"
        ));
        assert_eq!(refusal.code().category(), Category::InternalFailure);
    }
}
