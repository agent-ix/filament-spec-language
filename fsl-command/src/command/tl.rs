// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-757, FR-931: decode and prepare the `tl_lowering` request. The
//! `fsl-analyze::tl_adapter` module owns temporal lowering and
//! cross-evaluation.

use fsl_replay::spine::{TemporalValuation, TlTarget};
use serde_json::{json, Map, Value};

use fsl_analyze::tl_lowering_result::{TlLoweringDocument, TlLoweringRecord};

use super::{Result, RunCause};

mod package_observed;
pub(super) use package_observed::PackageRun;

/// The four correspondence identities a request may name (FR-931).
const CORRESPONDENCES: [TlTarget; 4] = [
    TlTarget::ClosedTrace,
    TlTarget::OnlinePrefix,
    TlTarget::OriginCompleteHistory,
    TlTarget::InfiniteTrace,
];

/// A decoded `tl_lowering` member.
#[derive(Clone, Debug)]
pub(super) struct TlLowering {
    /// The temporal clause's declared name.
    pub(super) clause: String,
    /// The named correspondence, if any.
    correspondence: Option<TlTarget>,
    /// What to cross-evaluate over, if anything.
    pub(super) cross: Option<CrossEvaluate>,
}

/// The `cross_evaluate` member's form.
#[derive(Clone, Debug)]
pub(super) enum CrossEvaluate {
    /// A closed finite trace or a lasso, read as FR-312 reads a `temporal`
    /// selection's `trace` and `over`.
    Trace {
        /// The `trace` member.
        trace: Value,
        /// The `over` member, if any.
        over: Option<Value>,
        /// Whether the trace is a `lasso` (an infinite trace) rather than a
        /// `finite` one.
        lasso: bool,
    },
    /// Every finite behaviour of the subject's model from the snapshot
    /// `initial`, of 1 to `max_steps` steps.
    Initial {
        /// The snapshot file.
        initial: String,
        /// The longest behaviour, in steps.
        max_steps: u64,
    },
}

fn invalid(member: &str, reason: impl Into<String>) -> RunCause {
    RunCause::ClauseRequest {
        member: format!("tl_lowering.{member}"),
        reason: reason.into(),
    }
}

/// Decode `value`, the request's `tl_lowering` member, under FR-026's
/// closed-envelope rules (FR-931 "The member").
pub(super) fn decode(value: &Value) -> Result<TlLowering> {
    let Value::Object(members) = value else {
        return Err(RunCause::ClauseRequest {
            member: "tl_lowering".to_owned(),
            reason: "expected an object".to_owned(),
        });
    };
    if let Some(unknown) = members
        .keys()
        .find(|key| !matches!(key.as_str(), "clause" | "correspondence" | "cross_evaluate"))
    {
        return Err(invalid(unknown, "unknown member"));
    }
    let clause = match members.get("clause") {
        Some(Value::String(name)) => name.clone(),
        Some(_) => return Err(invalid("clause", "expected a string")),
        None => return Err(invalid("clause", "missing member")),
    };
    let correspondence = match members.get("correspondence") {
        None => None,
        Some(Value::String(identity)) => Some(
            CORRESPONDENCES
                .into_iter()
                .find(|target| target.identity() == identity)
                .ok_or_else(|| RunCause::TlCorrespondence {
                    value: identity.clone(),
                })?,
        ),
        Some(_) => return Err(invalid("correspondence", "expected a string")),
    };
    let cross = match members.get("cross_evaluate") {
        None => None,
        Some(Value::Object(cross)) => Some(decode_cross(cross)?),
        Some(_) => return Err(invalid("cross_evaluate", "expected an object")),
    };
    // FR-931 "Cross-evaluation": the trace form matches the correspondence
    // when one is named; an unnamed one is checked after classification.
    if let (Some(target), Some(cross)) = (correspondence, &cross) {
        if let Some(member) = TraceForm::of_request(cross).mismatch(target) {
            return Err(invalid(member, TraceForm::reason(target)));
        }
    }
    Ok(TlLowering {
        clause,
        correspondence,
        cross,
    })
}

/// The trace form a lowering cross-evaluates over.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TraceForm {
    /// A closed finite trace.
    Finite,
    /// A lasso.
    Lasso,
    /// Every finite behaviour of a model subject.
    Initial,
}

impl TraceForm {
    fn of_request(cross: &CrossEvaluate) -> Self {
        match cross {
            CrossEvaluate::Trace { lasso: true, .. } => Self::Lasso,
            CrossEvaluate::Trace { lasso: false, .. } => Self::Finite,
            CrossEvaluate::Initial { .. } => Self::Initial,
        }
    }

    /// The request member this form is refused at beside `target`, when the
    /// correspondence does not read it: `mltl.infinite-trace/v1` reads a
    /// lasso only, the other three a finite trace or the `initial` form.
    fn mismatch(self, target: TlTarget) -> Option<&'static str> {
        match (target, self) {
            (TlTarget::InfiniteTrace, Self::Lasso) => None,
            (TlTarget::InfiniteTrace, Self::Finite) => Some("cross_evaluate.trace"),
            (TlTarget::InfiniteTrace, Self::Initial) => Some("cross_evaluate.initial"),
            (_, Self::Lasso) => Some("cross_evaluate.trace"),
            (_, Self::Finite | Self::Initial) => None,
        }
    }

    fn reason(target: TlTarget) -> &'static str {
        match target {
            TlTarget::InfiniteTrace => "mltl.infinite-trace/v1 reads a lasso trace only",
            TlTarget::ClosedTrace | TlTarget::OnlinePrefix | TlTarget::OriginCompleteHistory => {
                "the correspondence reads a finite trace, not a lasso"
            }
        }
    }
}

fn decode_cross(cross: &Map<String, Value>) -> Result<CrossEvaluate> {
    if let Some(unknown) = cross
        .keys()
        .find(|key| !matches!(key.as_str(), "trace" | "over" | "initial" | "max_steps"))
    {
        return Err(invalid(
            &format!("cross_evaluate.{unknown}"),
            "unknown member",
        ));
    }
    match (cross.get("trace"), cross.get("initial")) {
        (Some(_), Some(_)) => Err(invalid(
            "cross_evaluate",
            "give exactly one of trace and initial, not both",
        )),
        (None, None) => Err(invalid(
            "cross_evaluate",
            "give exactly one of trace and initial",
        )),
        (Some(trace), None) => {
            if cross.contains_key("max_steps") {
                return Err(invalid(
                    "cross_evaluate.max_steps",
                    "max_steps is given with initial only",
                ));
            }
            let lasso = match trace {
                Value::Object(kinds) if kinds.len() == 1 && kinds.contains_key("finite") => false,
                Value::Object(kinds) if kinds.len() == 1 && kinds.contains_key("lasso") => true,
                _ => {
                    return Err(invalid(
                        "cross_evaluate.trace",
                        "only a finite trace or a lasso is cross-evaluated",
                    ));
                }
            };
            Ok(CrossEvaluate::Trace {
                trace: trace.clone(),
                over: cross.get("over").cloned(),
                lasso,
            })
        }
        (None, Some(initial)) => {
            if cross.contains_key("over") {
                return Err(invalid(
                    "cross_evaluate.over",
                    "over is given with trace only",
                ));
            }
            let Value::String(file) = initial.clone() else {
                return Err(invalid(
                    "cross_evaluate.initial",
                    "expected a snapshot file name",
                ));
            };
            if file.is_empty() {
                return Err(invalid(
                    "cross_evaluate.initial",
                    "expected a snapshot file name",
                ));
            }
            match cross.get("max_steps").and_then(Value::as_u64) {
                Some(steps) if steps >= 1 => Ok(CrossEvaluate::Initial {
                    initial: file,
                    max_steps: steps,
                }),
                _ => Err(invalid(
                    "cross_evaluate.max_steps",
                    "expected an integer of at least 1",
                )),
            }
        }
    }
}

/// The observations key the `initial` snapshot is read under.
pub(super) const INITIAL_KEY: &str = "initial";

/// The FR-312 clause selection a lowering reads its clause and valuation
/// through: the trace to cross-evaluate over, or an empty finite trace,
/// which asks for the checked clause alone.
pub(super) fn selection(lowering: &TlLowering) -> Value {
    let mut temporal = json!({"name": lowering.clause, "trace": {"finite": []}});
    if let Some(CrossEvaluate::Trace { trace, over, .. }) = &lowering.cross {
        temporal["trace"] = trace.clone();
        if let Some(over) = over {
            temporal["over"] = over.clone();
        }
    }
    let observations = match &lowering.cross {
        Some(CrossEvaluate::Initial { initial, .. }) => json!({INITIAL_KEY: initial}),
        _ => json!({}),
    };
    json!({"selection": {"temporal": temporal}, "observations": observations})
}

use fsl_analyze::tl_adapter::{AtomMapping, TlLoweringError, TlRecord};

fn trace_form(lowering: &TlLowering) -> fsl_analyze::tl_adapter::TraceForm {
    match lowering.cross.as_ref() {
        None => fsl_analyze::tl_adapter::TraceForm::Absent,
        Some(CrossEvaluate::Trace { lasso: true, .. }) => fsl_analyze::tl_adapter::TraceForm::Lasso,
        Some(CrossEvaluate::Trace { lasso: false, .. }) => {
            fsl_analyze::tl_adapter::TraceForm::Finite
        }
        Some(CrossEvaluate::Initial { .. }) => fsl_analyze::tl_adapter::TraceForm::Initial,
    }
}

fn tl_cause(error: TlLoweringError) -> RunCause {
    match error {
        TlLoweringError::Form { member, reason } => invalid(member, reason),
        other => RunCause::TlFault(other.to_string()),
    }
}

fn tl_cause_with_context(
    error: TlLoweringError,
    context: &fsl_eval::context::EvalContext<'_>,
) -> RunCause {
    match error {
        TlLoweringError::Atom(fsl_replay::canonical_atom::CanonicalAtomError::Stopped(stop)) => {
            super::ctx_stop(context, stop)
        }
        TlLoweringError::StageLimit(limit) => {
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Compile(Box::new(
                fsl_replay::spine::CompileRefusal::Limit(limit),
            ))))
        }
        other => tl_cause(other),
    }
}

/// The run result document of a lowering.
pub(super) fn document(record: TlLoweringRecord) -> TlLoweringDocument {
    TlLoweringDocument {
        format: fsl_replay::spine::Label::new(),
        tl_lowering: record,
    }
}

/// The record of the request path's lowering: each atom mapped to its own
/// leaf.
pub(super) fn lower(
    valuation: &TemporalValuation,
    _source: &str,
    lowering: &TlLowering,
    ctx: &fsl_eval::context::EvalContext<'_>,
    source_limits: fsl_cst::SyntaxLimits,
) -> Result<TlRecord> {
    fsl_analyze::tl_adapter::lower_valuation(
        valuation,
        lowering.correspondence,
        &AtomMapping::default(),
        trace_form(lowering),
        ctx.bounds(),
        ctx.builder(),
        source_limits,
    )
    .map_err(|error| tl_cause_with_context(error, ctx))
}

/// The record of the clause a selected checked package names (FR-931 "The
/// lowering input"): the declared name from the `temporal_clause_names` row,
/// the profile from the clause node's `temporal_profile` law, the formula
/// graph from FR-515's temporal subject view, and each atom text printed by
/// the one canonical printer over the leaf's reader projection.
pub(super) fn lower_over_package(
    bare: &fsl_package::BarePackage<'_>,
    lowering: &TlLowering,
    run: &mut package_observed::PackageRun<'_>,
) -> Result<PackageLowered> {
    use fsl_package::checked_views::temporal_subject;

    let fault = |message: &str| RunCause::TlFault(message.to_owned());
    // The snapshot is read and its universes checked before the clause is
    // resolved, as the source route's request preparation orders them.
    let initial = package_observed::initial(lowering, run)?;
    let package = bare.package();
    let row = package
        .temporal_clause_names()
        .unwrap_or_default()
        .iter()
        .find(|row| *row.name == *lowering.clause)
        .ok_or_else(|| RunCause::TlClause {
            name: lowering.clause.clone(),
        })?;
    let view = temporal_subject(
        package,
        &row.declaration,
        run.context.bounds(),
        run.context.builder(),
    )
    .map_err(|stop| super::ctx_stop(run.context, stop))?
    .map_err(|refusal| match refusal {
        fsl_package::checked_views::ViewRefusal::UnresolvedClause => {
            fault("a named clause reads as a temporal clause")
        }
        other => RunCause::ClauseRequest {
            member: "tl_lowering".to_owned(),
            reason: other.to_string(),
        },
    })?;
    // Preserve source-route refusal order: classify the checked profile before
    // doing package observation, which may read snapshots and build a world.
    let profile = filament_checked::model::temporal::TemporalProfile::ALL
        .into_iter()
        .find(|profile| profile.identity() == view.profile().definition.identity.as_ref())
        .ok_or_else(|| fault("an admitted clause selects a temporal profile"))?;
    let key = view
        .declaration_key(run.context.bounds(), run.context.builder())
        .map_err(|stop| super::ctx_stop(run.context, stop))?
        .ok_or_else(|| fault("an admitted clause node has a structural key"))?;
    // FR-931 "Cross-evaluation": the native valuation is read before the
    // lowering, as the source route reads it, and only a request that asks
    // for it builds the package's model world.
    let role = filament_exact::Role::construct(
        "claim".to_owned(),
        run.context.bounds(),
        run.context.builder(),
    )
    .map_err(|stop| super::ctx_stop(run.context, stop))?;
    let origin = filament_exact::Origin::construct(
        role,
        row.occurrence,
        run.context.bounds(),
        run.context.builder(),
    )
    .map_err(|stop| super::ctx_stop(run.context, stop))?;
    let claim = filament_semantic_value::provenance::OccurrenceKey::new(key, origin);
    let observed = match package_observed::observe(
        bare,
        &claim,
        claim.node(),
        lowering,
        run,
        initial.as_ref(),
    )? {
        package_observed::Observation::Valued(observed) => observed,
        package_observed::Observation::Reported(reported) => {
            return Ok(PackageLowered::Reported(reported));
        }
    };
    fsl_analyze::tl_adapter::lower_package_clause(
        fsl_analyze::tl_adapter::LowerPackageClauseRequest {
            bare,
            name: &lowering.clause,
            profile,
            positions: observed.positions.as_ref(),
            behaviours: observed.behaviours.as_ref(),
            named: lowering.correspondence,
            mapping: &AtomMapping::default(),
            form: trace_form(lowering),
            bounds: run.context.bounds(),
            storage: run.context.builder(),
            source_limits: fsl_cst::SyntaxLimits::default(),
        },
    )
    .map_err(|error| tl_cause_with_context(error, run.context))
    .map(PackageLowered::Record)
}

/// What lowering a package's clause came to.
pub(super) enum PackageLowered {
    /// The `tl_lowering` record.
    Record(TlRecord),
    /// A stop the source route reports as a clause report.
    Reported(Box<package_observed::Reported>),
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    /// FR-267-AC-8, FR-931-AC-20: the lowering document carries its own
    /// label, so the `native-run-result/2` reader refuses it at its format.
    #[trace("FR-267-AC-8")]
    #[test]
    fn the_lowering_document_is_refused_by_the_run_result_reader() {
        let value = serde_json::json!({
            "format": "native-tl-lowering-result/1",
            "tl_lowering": {"disposition": "unsupported", "clause": "Low"}
        });
        let bytes = fsl_foundation::canonical_json::encode(&value).expect("canonical bytes");
        assert!(matches!(
            fsl_replay::spine::read_native_run_result(&bytes),
            Err(fsl_replay::spine::NativeRunReadError::UnsupportedFormat(found))
                if found == "native-tl-lowering-result/1"
        ));
    }
}
