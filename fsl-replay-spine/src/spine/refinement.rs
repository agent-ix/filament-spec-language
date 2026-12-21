// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-341 and FR-342: the refinement class of a spine compile result and of a
//! clause-run disposition (ADR-017 RF-2), and [`CompileRefusal::causes`], the
//! all-causes accessor FR-341 reads.
//!
//! Both classifications are one exhaustive `match` with no wildcard arm, so a
//! new refusal or disposition variant does not compile until it is
//! classified. They read typed codes, causes and limits, never message text
//! (ADR-011 FB-02).

use fsl_replay_base::outcome::front_end_refusal::RefusalCauseExt as _;
use std::borrow::Borrow;

use fsl_foundation::diagnostic::StageFailure;
use fsl_foundation::Code;
use fsl_package_read::ImportViewRefusal;
use fsl_semantics::model::intake::UnitIntakeCause;

use super::{
    CallIncomplete, CallOutcome, CallRefusal, CallValue, ClauseRunStage, CompileRefusal,
    ImportRefusal,
};

pub use crate::outcome::front_end_refusal::{ReachedLimit, RefusalCause};

/// The refinement class of one gate observation (ADR-017 RF-2).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RefinementClass {
    /// The input compiled, or the clause held.
    Admitted,
    /// A typed refusal or a violated clause: the specification is wrong.
    Refused,
    /// The selected profile prohibits the form (FSpec AD-003).
    Prohibited,
    /// An FSL implementation gap.
    Unsupported,
    /// A limit or budget stopped the run.
    Incomplete,
    /// The case's own setup is broken.
    ToolFailure,
    /// The selected clause is not declared. Only a clause run gives it.
    Absent,
}

/// A classification: the class, and the codes and causes of every cause the
/// refusal or disposition holds, in order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Classification {
    /// The class.
    pub class: RefinementClass,
    /// Every cause, in the refusal's order. Empty for a disposition that
    /// holds none (a clause that held, a clause that evaluated `false`).
    pub causes: Vec<RefusalCause>,
}

impl Classification {

    /// For an `incomplete` class, the limit each limit cause names and that
    /// limit's value, in cause order; empty for every other class.
    pub fn limits(&self) -> Vec<ReachedLimit> {
        if self.class != RefinementClass::Incomplete {
            return Vec::new();
        }
        self.causes.iter().filter_map(|cause| cause.limit).collect()
    }
}

/// Internal operations on [`Classification`] used by higher replay layers.
#[doc(hidden)]
pub trait ClassificationExt: Sized {
    fn new(class: RefinementClass, causes: Vec<RefusalCause>) -> Self;
}

impl ClassificationExt for Classification {
    fn new(class: RefinementClass, causes: Vec<RefusalCause>) -> Self {
        Self { class, causes }
    }
}

/// What the refusal variant says before its causes are read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Group {
    /// `Source`, `Forms`, `OperationClause`, `TypeInvariant`, `Assembly` or `Check`: the
    /// unit's own content was refused, so a typed code is a defect of it.
    Content,
    /// The case's setup or the toolchain failed, not the unit's content.
    Setup,
    /// `Link` or `Emit`: setup, unless the emitter reports a projection it
    /// has no form for.
    Projection,
    /// I1's caller-budget ceiling on a `model` declaration.
    IntakeBudget,
    /// A stage limit or stop outside the content stages: `Limit` and an
    /// `Import` whose read limit, cancellation or kernel Stop interrupted it.
    Limit,
    /// The emitter would omit nodes.
    Omitted,
}

fn group(refusal: &CompileRefusal) -> Group {
    match refusal {
        CompileRefusal::Source(_)
        | CompileRefusal::SourceDiagnostics { .. }
        | CompileRefusal::Forms { .. }
        | CompileRefusal::OperationClause { .. }
        | CompileRefusal::TypeInvariant { .. }
        | CompileRefusal::Assembly { .. }
        | CompileRefusal::Check { .. } => Group::Content,
        CompileRefusal::Intake { refusal, .. } => match refusal.cause {
            UnitIntakeCause::Limit(_) => Group::IntakeBudget,
            // The caller's own bound or cancel stopped intake: a stop, never a
            // defect of the unit's content.
            UnitIntakeCause::Stopped(_) => Group::Limit,
            UnitIntakeCause::Refused(_) | UnitIntakeCause::Invariant => Group::Setup,
        },
        CompileRefusal::CheckerRefusalCustody { .. }
        | CompileRefusal::Profile { .. }
        | CompileRefusal::Extension(_)
        | CompileRefusal::UnitList(_)
        | CompileRefusal::DependencyInput(_)
        | CompileRefusal::Dependency { .. }
        | CompileRefusal::CanonicalIdentity(_) => Group::Setup,
        CompileRefusal::Import { refusal, .. } => match refusal {
            ImportRefusal::Limit(_) => Group::Limit,
            ImportRefusal::View { refusal, .. } => match refusal.as_ref() {
                ImportViewRefusal::Read { refusal, .. }
                    if matches!(
                        refusal.as_ref(),
                        StageFailure::Limit(_)
                            | StageFailure::LimitWithPayload(_, _)
                            | StageFailure::Cancelled(_)
                            | StageFailure::Stopped(_)
                    ) =>
                {
                    Group::Limit
                }
                ImportViewRefusal::Read { .. }
                | ImportViewRefusal::RootEmission { .. }
                | ImportViewRefusal::Emission { .. }
                | ImportViewRefusal::ArtifactIdentity { .. }
                | ImportViewRefusal::DependencyCycle { .. }
                | ImportViewRefusal::UnheldDependency { .. }
                | ImportViewRefusal::Evidence { .. } => Group::Setup,
            },
            ImportRefusal::Cycle { .. }
            | ImportRefusal::MissingSelection { .. }
            | ImportRefusal::UnnamedImport => Group::Setup,
        },
        CompileRefusal::Link(_) | CompileRefusal::Emit(..) => Group::Projection,
        CompileRefusal::Limit(_) => Group::Limit,
        CompileRefusal::Omitted(_) => Group::Omitted,
    }
}

/// Whether `code` records a reached stage limit or the caller's exhausted
/// budget (`resource_exhausted`, at I1 or S3): incomplete work, not a defect.
fn is_limit_code(code: Code) -> bool {
    matches!(code, Code::StageLimitExceeded | Code::ResourceExhausted)
}

/// Whether `code` is a typed refusal code of the unit's content: neither a
/// reached limit or budget nor a construct or projection the build or profile
/// does not admit.
fn is_typed_refusal(code: Code) -> bool {
    !is_limit_code(code)
        && !matches!(
            code,
            Code::UnsupportedConstruct | Code::UnsupportedProjection
        )
}

/// FR-341: classify a spine compile result into one refinement class.
pub fn classify_compile<T, E: Borrow<CompileRefusal>>(result: &Result<T, E>) -> Classification {
    match result {
        Ok(_) => Classification::new(RefinementClass::Admitted, Vec::new()),
        Err(refusal) => classify_refusal(refusal.borrow()),
    }
}

/// FR-341: classify one compile refusal. The rules apply in the table's
/// order and the first match gives the class.
pub fn classify_refusal(refusal: &CompileRefusal) -> Classification {
    let causes = refusal.causes();
    let group = group(refusal);
    let holds = |code: Code| causes.iter().any(|cause| cause.code == code);
    let unsupported_emit_or_link = group == Group::Projection
        && (holds(Code::UnsupportedProjection)
            || (holds(Code::UnsupportedConstruct)
                && causes.iter().any(|cause| {
                    cause.code == Code::UnsupportedConstruct
                        && cause.cause == Some("not-yet-implemented")
                })));
    let class = if holds(Code::RuntimeInvariant)
        || group == Group::Setup
        || (group == Group::Projection && !unsupported_emit_or_link)
    {
        RefinementClass::ToolFailure
    } else if group == Group::Content && causes.iter().any(|cause| is_typed_refusal(cause.code)) {
        RefinementClass::Refused
    } else if group == Group::IntakeBudget
        || group == Group::Limit
        || causes.iter().any(|cause| is_limit_code(cause.code))
    {
        RefinementClass::Incomplete
    } else if group == Group::Omitted
        || holds(Code::UnsupportedProjection)
        || causes.iter().any(|cause| {
            cause.code == Code::UnsupportedConstruct && cause.cause == Some("not-yet-implemented")
        })
    {
        RefinementClass::Unsupported
    } else {
        RefinementClass::Prohibited
    };
    Classification::new(class, causes)
}

/// FR-342: a clause run's classification and the stage it settled at.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RunClassification {
    /// The FR-109 stage of the disposition.
    pub stage: ClauseRunStage,
    /// The class and its causes.
    pub classification: Classification,
}

/// A clause run [`classify_clause_run`] reads. The clause rank implements it
/// for its report.
pub trait ClassifiableClauseRun {
    /// This run's classification and the stage it settled at.
    fn run_classification(&self) -> RunClassification;
}

/// FR-342: classify a clause-run report's disposition once, keeping its
/// stage beside the class.
pub fn classify_clause_run<R: ClassifiableClauseRun>(report: &R) -> RunClassification {
    report.run_classification()
}

#[doc(hidden)]
pub fn classify_outcome(outcome: &CallOutcome) -> Classification {
    use RefinementClass::{Admitted, Incomplete, Refused, ToolFailure};
    match outcome {
        CallOutcome::Completed(CallValue::Boolean(true)) => {
            Classification::new(Admitted, Vec::new())
        }
        CallOutcome::Completed(CallValue::Boolean(false)) => {
            Classification::new(Refused, Vec::new())
        }
        // FR-109 selects only `Boolean` functions, so neither completes.
        CallOutcome::Completed(
            CallValue::Integer(_) | CallValue::Reference(_) | CallValue::Written(_),
        ) => Classification::new(ToolFailure, vec![RefusalCause::INVARIANT]),
        CallOutcome::Refused(refusal) => {
            let (CallRefusal::Record { code, .. } | CallRefusal::Family { code, .. }) = refusal;
            let causes = Code::from_code(code.code())
                .map(|known| RefusalCause::new(known, Some(code.cause())))
                .into_iter()
                .collect();
            Classification::new(Refused, causes)
        }
        // An undefined evaluation settles refuted.
        CallOutcome::Undefined { reason, .. } => Classification::new(
            Refused,
            vec![RefusalCause::new(Code::UndefinedExpression, Some(reason))],
        ),
        CallOutcome::Incomplete(incomplete) => Classification::new(
            Incomplete,
            vec![RefusalCause::new(Code::ResourceExhausted, None)
                .reaching(Some(accounting_limit(incomplete)))],
        ),
        CallOutcome::FamilyIncomplete(_) => Classification::new(Incomplete, Vec::new()),
        CallOutcome::RelationshipIncomplete(_) | CallOutcome::RelationshipLimit(_) => {
            Classification::new(Incomplete, Vec::new())
        }
    }
}

fn accounting_limit(incomplete: &CallIncomplete) -> ReachedLimit {
    ReachedLimit {
        name: incomplete.stop.setting.unwrap_or(incomplete.stop.cause.as_str()),
        bound: incomplete.stop.bound.unwrap_or(0),
    }
}
