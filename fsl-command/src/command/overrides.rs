// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255 Behavior 13, 15 and 16: the limits a run executes under, from its
//! request and the caller's overrides, and the one table of the overrides
//! each run route applies. A route applies a caller value or refuses it by
//! name.

use std::fmt;

use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply};
use fsl_foundation::{Setting, SettingLimits, VALUE_SETTINGS};
use fsl_replay::spine::{RequestClocks, SpineLimits};
use fsl_replay::CallerLimits;
use fsl_replay_base::limits::{default_value_limits, ValueLimitsExt};
use fsl_semantics::model::observation::ObservationLimits;
use fsl_semantics::model::population::PopulationAdmissionLimits;
use ix_trace_rs::implements;

use super::{CommandLimits, LimitedOperation, RequestOverrides, Result, RunCause};

/// A command route, distinguishing source and package forms where their
/// [`accepted_settings`] differ.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RunRoute {
    /// A source `synthesis` run, before its selected declaration is read.
    Synthesis,
    /// A source synthesis of a value declaration.
    ValueSynthesis,
    /// A source synthesis of a plan declaration.
    PlanSynthesis,
    /// A value synthesis over a package, which compiles nothing.
    PackageSynthesis,
    /// A plan synthesis over a package and an admitted initial snapshot.
    PackagePlanSynthesis,
    /// A direct `model_based_test` member.
    ModelBasedTest,
    /// A `refinement_transfer` member.
    RefinementTransfer,
    /// A batch `native-monitor/1` run.
    Monitor,
    /// A `native-replay/1` run.
    Replay,
    /// A `call` run from source.
    Call,
    /// A `call` run over a selected package.
    PackageCall,
    /// A `clause` run from source.
    Clause,
    /// A `clause` run over a selected package.
    PackageClause,
    /// A `tl_lowering` run from source.
    TlLowering,
    /// A `tl_lowering` run over a selected package.
    PackageTlLowering,
    /// An `items` run, before its selections are read.
    Items,
    /// A `value_invariants` item selection.
    ValueInvariants,
    /// A `verification_plan` run.
    VerificationPlan,
    /// A compile.
    Compile,
    /// A compile of a model unit, which reads its own declarations only.
    ModelUnitCompile,
    /// An export from source.
    Export,
    /// An export over a selected package.
    PackageExport,
    /// An `export_evidence` run.
    ExportEvidence,
    /// A direct source check with [`super::CheckInputs`].
    Check,
    /// A `run` request containing `argv: ["check", ...]` takes no overrides.
    CheckArgv,
    /// An analysis with [`CommandLimits::analyze`].
    Analyze,
}

impl fmt::Display for RunRoute {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::Synthesis => "synthesis",
            Self::ValueSynthesis => "value synthesis",
            Self::PlanSynthesis => "plan synthesis",
            Self::PackageSynthesis => "package synthesis",
            Self::PackagePlanSynthesis => "package plan synthesis",
            Self::ModelBasedTest => "model_based_test",
            Self::RefinementTransfer => "refinement_transfer",
            Self::Monitor => "monitor",
            Self::Replay => "replay",
            Self::Call => "call",
            Self::PackageCall => "package call",
            Self::Clause => "clause",
            Self::PackageClause => "package clause",
            Self::TlLowering => "tl_lowering",
            Self::PackageTlLowering => "package tl_lowering",
            Self::Items => "items",
            Self::ValueInvariants => "value_invariants",
            Self::VerificationPlan => "verification_plan",
            Self::Compile => "compile",
            Self::ModelUnitCompile => "model unit compile",
            Self::Export => "export",
            Self::PackageExport => "package export",
            Self::ExportEvidence => "export_evidence",
            Self::Check | Self::CheckArgv => "check",
            Self::Analyze => "analyze",
        })
    }
}

/// The part of a run that holds a stage or observation setting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Family {
    /// Preparation of a compiled backend.
    Prepare,
    /// The S1, S3, assembly and source dependency settings of a compile.
    Compile,
    /// Model normalization.
    Model,
    /// The v2 package reader, `i2.*`.
    Imports,
    /// `emit.output_bytes`.
    Emit,
    /// The progress ledger.
    Progress,
    /// The `export.*` settings.
    Export,
    /// The `export_evidence.*` settings of a target-tool run.
    Evidence,
    /// Observation admission.
    Observation,
    /// Population binding admission for a call's snapshot arguments.
    Admission,
    /// The evaluator's live-occurrence ceiling.
    Evaluation,
    /// `expansion.max_candidates`.
    Expansion,
    /// The original model key input allowance.
    Identity,
}

/// The family that holds `setting`, or `None` for a setting no run route
/// holds: every route refuses it.
#[implements("FR-255-AC-59", "FR-296-AC-10")]
fn family(setting: Setting) -> Option<Family> {
    match setting {
        Setting::PrepareCompileSteps | Setting::PrepareCodeBytes => {
            return Some(Family::Prepare)
        }
        Setting::EmitOutputBytes
        | Setting::EmitUseLocationSteps
        | Setting::EmitUseLocationStorage => return Some(Family::Emit),
        Setting::ExpansionMaxCandidates => return Some(Family::Expansion),
        Setting::IdentityInputBytes => return Some(Family::Identity),
        Setting::EvaluationLiveOccurrences => return Some(Family::Evaluation),
        _ => {}
    }
    if ObservationLimits::default().set_bound(setting, 0) {
        return Some(Family::Observation);
    }
    if PopulationAdmissionLimits::default().set_bound(setting, 0) {
        return Some(Family::Admission);
    }
    // Every member of the spine limits is named, so a new one is placed here.
    let SpineLimits {
        source: _,
        mut model,
        checking: _,
        dependencies: _,
        assembly: _,
        mut imports,
        mut progress,
        package: _,
        mut export,
        mut evidence,
    } = SpineLimits::default();
    if model.set_bound(setting, 0) {
        Some(Family::Model)
    } else if imports.set_bound(setting, 0) {
        Some(Family::Imports)
    } else if progress.set_bound(setting, 0) {
        Some(Family::Progress)
    } else if export.set_bound(setting, 0) {
        Some(Family::Export)
    } else if evidence.set_bound(setting, 0) {
        Some(Family::Evidence)
    } else {
        SpineLimits::default()
            .set_bound(setting, 0)
            .then_some(Family::Compile)
    }
}

/// The override members a route applies.
#[derive(Clone, Copy, Debug)]
struct Reads {
    value_limits: bool,
    clocks: bool,
    output: bool,
    settings: StageSettings,
}

#[derive(Clone, Copy, Debug)]
enum StageSettings {
    Families(&'static [Family]),
    Operation(LimitedOperation),
    Spine,
}

impl Reads {
    #[implements("FR-255-AC-24", "FR-255-AC-37", "FR-255-AC-59")]
    fn accepts(self, setting: Setting) -> bool {
        if setting == Setting::S1WorkUnits {
            return false;
        }
        if VALUE_SETTINGS.contains(&setting) {
            return self.value_limits;
        }
        if setting == Setting::EvaluationDeadlineMs {
            return true;
        }
        match self.settings {
            StageSettings::Families(held) => family(setting).is_some_and(|f| held.contains(&f)),
            StageSettings::Operation(operation) => {
                CommandLimits::operation_exposes(operation, setting)
            }
            StageSettings::Spine => SpineLimits::default().set_bound(setting, 0),
        }
    }
}

/// The stage and value settings a caller can supply for this route.
///
/// This is the route's allowlist before reading the request. The command
/// still checks request-specific constraints, including JIT-only preparation
/// for a source call, provider items for monitor engine settings, selected
/// synthesis declarations and duplicate bounds supplied in the request.
/// Use [`RunRoute::ExportEvidence`] for the target-tool run and
/// [`RunRoute::Export`] for ordinary source export.
#[must_use]
#[implements("FR-255-AC-24", "FR-255-AC-59")]
pub fn accepted_settings(route: RunRoute) -> Vec<Setting> {
    let reads = route.reads();
    Setting::ALL
        .iter()
        .copied()
        .filter(|name| reads.accepts(*name))
        .collect()
}

const NOTHING: Reads = Reads {
    value_limits: false,
    clocks: false,
    output: false,
    settings: StageSettings::Families(&[]),
};

/// What a run that compiles one unit and evaluates it applies.
macro_rules! compiling {
    ($($more:ident),*) => {
        StageSettings::Families(&[
            Family::Compile,
            Family::Model,
            Family::Imports,
            Family::Emit,
            $(Family::$more),*
        ])
    };
}

impl RunRoute {
    #[implements("FR-255-AC-59", "FR-296-AC-10")]
    fn reads(self) -> Reads {
        let evaluates = |settings| Reads {
            value_limits: true,
            settings,
            ..NOTHING
        };
        let clocked = |settings| Reads {
            clocks: true,
            ..evaluates(settings)
        };
        match self {
            Self::Synthesis | Self::PlanSynthesis => evaluates(compiling!(Observation)),
            Self::ValueSynthesis => evaluates(compiling!()),
            Self::PackageSynthesis => evaluates(StageSettings::Families(&[Family::Imports])),
            Self::PackagePlanSynthesis => evaluates(StageSettings::Families(&[
                Family::Imports,
                Family::Model,
                Family::Observation,
                Family::Emit,
                Family::Identity,
            ])),
            Self::ModelBasedTest => evaluates(compiling!(Observation, Expansion)),
            Self::RefinementTransfer | Self::TlLowering | Self::ValueInvariants => {
                clocked(compiling!(Observation))
            }
            Self::Call => clocked(compiling!(Observation, Admission, Prepare, Evaluation)),
            Self::Clause | Self::Items => clocked(compiling!(Observation, Progress)),
            Self::VerificationPlan => clocked(compiling!(Observation, Expansion)),
            Self::PackageCall => evaluates(StageSettings::Families(&[
                Family::Model,
                Family::Imports,
                Family::Observation,
                Family::Admission,
                Family::Evaluation,
            ])),
            Self::PackageClause => evaluates(StageSettings::Families(&[
                Family::Model,
                Family::Imports,
                Family::Observation,
                Family::Progress,
            ])),
            Self::PackageTlLowering => evaluates(StageSettings::Families(&[
                Family::Model,
                Family::Imports,
                Family::Observation,
            ])),
            Self::Monitor => clocked(StageSettings::Operation(LimitedOperation::Monitor)),
            Self::Replay => evaluates(StageSettings::Operation(LimitedOperation::Replay)),
            Self::Analyze => evaluates(StageSettings::Operation(LimitedOperation::Analyze)),
            Self::Compile => Reads {
                clocks: true,
                output: true,
                settings: compiling!(),
                ..NOTHING
            },
            Self::ModelUnitCompile => Reads {
                output: true,
                ..NOTHING
            },
            Self::Export => Reads {
                output: true,
                settings: compiling!(Export),
                ..NOTHING
            },
            Self::PackageExport => Reads {
                output: true,
                settings: StageSettings::Families(&[Family::Imports, Family::Export]),
                ..NOTHING
            },
            // FR-1022: the evidence route re-derives the export from source and
            // runs a target tool under the `export_evidence.*` limits.
            Self::ExportEvidence => Reads {
                settings: compiling!(Export, Evidence),
                ..NOTHING
            },
            Self::Check => Reads {
                settings: StageSettings::Spine,
                ..NOTHING
            },
            Self::CheckArgv => NOTHING,
        }
    }
}

/// The limits a request states for itself.
#[derive(Clone, Copy, Debug)]
pub(super) struct RequestLimits {
    /// The request's value limits, with the defaults of the settings it
    /// does not name.
    pub(super) value_limits: filament_exact::ValueLimits,
    /// The request's `observation_limits` member, when it states one.
    pub(super) observation: Option<ObservationLimits>,
}

impl Default for RequestLimits {
    fn default() -> Self {
        Self {
            value_limits: default_value_limits(),
            observation: None,
        }
    }
}

fn unapplied(route: RunRoute, member: &'static str) -> RunCause {
    RunCause::OverrideUnapplied { route, member }
}

/// The `emit.output_bytes` bound the caller named.
pub(super) fn stated_emit(overrides: &RequestOverrides<'_>) -> Option<u64> {
    overrides.limits?.get(&Setting::EmitOutputBytes).copied()
}

/// Refuse a `clocks` request member on a route that reads none, so that the
/// request's own selection is never ignored.
///
/// # Errors
///
/// `invalid-request` naming `clocks`.
#[implements("FR-255-AC-35")]
pub(super) fn refuse_request_clocks(route: RunRoute, clocks: &RequestClocks) -> Result<()> {
    if *clocks == RequestClocks::default() {
        return Ok(());
    }
    Err(RunCause::ClauseRequest {
        member: "clocks".to_owned(),
        reason: format!("a {route} run reads no clocks selection; remove it"),
    })
}

/// Refuse the first override member `route` does not apply.
///
/// # Errors
///
/// `invalid-request` naming `route` and the member or setting.
#[implements(
    "FR-255-AC-33",
    "FR-255-AC-35",
    "FR-255-AC-36",
    "FR-255-AC-37",
    "FR-255-AC-38"
)]
#[implements("FR-255-AC-59")]
pub(super) fn admit(route: RunRoute, overrides: &RequestOverrides<'_>) -> Result<()> {
    // Every override member is named, so a new one is decided here.
    let RequestOverrides {
        clocks,
        output,
        limits,
    } = *overrides;
    let reads = route.reads();
    if output.is_some() && !reads.output {
        return Err(unapplied(route, "output"));
    }
    if clocks.is_some() && !reads.clocks {
        return Err(unapplied(route, "clocks"));
    }
    let named = limits.into_iter().flatten().map(|(name, _)| *name);
    for name in named {
        if !reads.accepts(name) {
            return Err(unapplied(route, name.name()));
        }
    }
    Ok(())
}

/// Preparation overrides only apply to a JIT source call. Other request
/// families have already refused them in `admit`.
#[implements("FR-296-AC-10")]
pub(super) fn prepare_limits(
    overrides: &RequestOverrides<'_>,
    backend: fsl_replay::ExecutionBackendChoice,
) -> Result<fsl_eval::execution::PrepareLimits> {
    let mut prepare = CallerLimits::default().prepare;
    for (setting, bound) in overrides.limits.into_iter().flatten() {
        if prepare.set_bound(*setting, *bound) && backend != fsl_replay::ExecutionBackendChoice::Jit
        {
            return Err(unapplied(RunRoute::Call, setting.name()));
        }
    }
    Ok(prepare)
}

/// The limits a call's requirement items settle under: the published
/// analysis limits with each value the caller names.
pub(super) fn item_limits(overrides: &RequestOverrides<'_>) -> AnalyzeLimits {
    analyze_limits(
        AnalyzeLimits::published(DeadlineSupply::Unbounded),
        overrides,
    )
}

impl RequestOverrides<'_> {
    /// Apply the caller's session setting to a request's bound.
    pub(super) fn live_occurrences_over(&self, base: u64) -> u64 {
        self.limits
            .and_then(|limits| limits.get(&Setting::EvaluationLiveOccurrences))
            .copied()
            .unwrap_or(base)
    }
}

/// Apply the caller's named value settings to the request's value limits.
pub(super) fn effective_value_limits(
    base: filament_exact::ValueLimits,
    overrides: &RequestOverrides<'_>,
) -> filament_exact::ValueLimits {
    <filament_exact::ValueLimits as ValueLimitsExt>::with_entries(
        base,
        overrides
            .limits
            .into_iter()
            .flatten()
            .filter(|(setting, _)| VALUE_SETTINGS.contains(setting))
            .map(|(setting, bound)| (*setting, *bound)),
    )
}

/// `base`, the limits requirement items and plan steps settle under, with each
/// value the caller names.
#[implements("FR-255-AC-32")]
pub(super) fn analyze_limits(
    mut base: AnalyzeLimits,
    overrides: &RequestOverrides<'_>,
) -> AnalyzeLimits {
    base.value = effective_value_limits(base.value, overrides);
    base.evaluation.live_occurrences =
        overrides.live_occurrences_over(base.evaluation.live_occurrences);
    for (setting, bound) in overrides.limits.into_iter().flatten() {
        base.read.set_bound(*setting, *bound);
        base.subject.observation.set_bound(*setting, *bound);
        base.subject.normalization.set_bound(*setting, *bound);
        match setting {
            Setting::EmitOutputBytes
            | Setting::EmitUseLocationSteps
            | Setting::EmitUseLocationStorage => {
                base.subject.emit.set_bound(*setting, *bound);
            }
            Setting::ExpansionMaxCandidates => base.subject.expansion.max_candidates = *bound,
            _ => {}
        }
    }
    // `emit` carries the read limits to the model-check read-back
    // (FR-255-AC-24), so it follows a caller's `i2.*` bound.
    base.subject.emit = base.subject.emit.with_read(base.read);
    base
}

/// The limits `route` runs under: each value limit the caller names
/// replaces the request's, and every other value setting keeps the request's.
///
/// # Errors
///
/// As [`admit`]; and `invalid-request` when the request and the
/// caller both state the observation limits.
#[implements("FR-255-AC-32")]
pub(super) fn effective_limits(
    route: RunRoute,
    request: RequestLimits,
    overrides: &RequestOverrides<'_>,
) -> Result<CallerLimits> {
    admit(route, overrides)?;
    let observation = overrides.observation_limits();
    if request.observation.is_some() && observation.is_some() {
        return Err(RunCause::ClauseRequest {
            member: "observation_limits".to_owned(),
            reason: "request member and an observation limit override were both supplied"
                .to_owned(),
        });
    }
    Ok(CallerLimits {
        spine: overrides.spine_limits(),
        observation: observation.or(request.observation).unwrap_or_default(),
        value: effective_value_limits(request.value_limits, overrides),
        ..CallerLimits::default()
    })
}

/// `base` with each setting the caller names, for a monitor or a replay run.
///
/// # Errors
///
/// `invalid-request` naming an override or a setting the operation cannot
/// apply.
#[implements("FR-255-AC-32", "FR-255-AC-33")]
pub(super) fn command_limits(
    route: RunRoute,
    mut base: CommandLimits,
    overrides: &RequestOverrides<'_>,
) -> Result<CommandLimits> {
    admit(route, overrides)?;
    for (setting, bound) in overrides.limits.into_iter().flatten() {
        base.set(*setting, *bound)
            .map_err(|_| unapplied(route, setting.name()))?;
    }
    Ok(base)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-255-AC-59")]
    fn evidence_tool_receives_exactly_the_requested_bound() {
        let defaults = RequestOverrides::default().evidence_limits();
        assert_eq!(defaults.max_wall_time, 120);
        assert_eq!(defaults.max_memory, 2_147_483_648);
        assert_eq!(defaults.max_output, 4_194_304);
        assert_eq!(defaults.max_artifact, 16_777_216);
        for (setting, _) in defaults.bounds() {
            let map = std::collections::BTreeMap::from([(setting, 17)]);
            let overrides = RequestOverrides {
                limits: Some(&map),
                ..Default::default()
            };
            let mut expected = defaults;
            match setting {
                Setting::ExportEvidenceMaxWallTime => expected.max_wall_time = 17,
                Setting::ExportEvidenceMaxMemory => expected.max_memory = 17,
                Setting::ExportEvidenceMaxOutput => expected.max_output = 17,
                Setting::ExportEvidenceMaxArtifact => expected.max_artifact = 17,
                _ => panic!("unexpected evidence setting {setting}"),
            }
            assert_eq!(overrides.evidence_limits(), expected);
            assert_eq!(overrides.spine_limits().evidence, defaults);
        }
    }

    /// FR-255-AC-24: the published limits state the I2 read limits once and
    /// `emit` carries the same value, and a caller's `emit.output_bytes`
    /// replaces only the byte ceiling, not the carried read limits.
    #[test]
    #[trace("FR-255-AC-24")]
    fn emit_carries_the_one_set_of_read_limits_through_an_output_bytes_override() {
        let published = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        assert_eq!(published.subject.emit.read_limits(), published.read);
        let mut read = published.read;
        read.artifact_bytes = 1_234_567;
        let mut base = AnalyzeLimits { read, ..published };
        base.subject.emit = published.subject.emit.with_read(read);
        let bounds = std::collections::BTreeMap::from([(Setting::EmitOutputBytes, 4_096)]);
        let overridden = analyze_limits(
            base,
            &RequestOverrides {
                limits: Some(&bounds),
                ..RequestOverrides::default()
            },
        );
        assert_eq!(overridden.subject.emit.output_bytes, 4_096);
        assert_eq!(overridden.subject.emit.read_limits(), read);
        assert_eq!(overridden.read, read);
    }

    /// FR-752-AC-15: with no caller setting a direct `model_based_test`
    /// member's entry is given the published value and candidate bounds.
    #[test]
    #[trace("FR-752-AC-15")]
    fn a_direct_member_with_no_caller_setting_runs_under_the_published_bounds() {
        let published = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let overrides = RequestOverrides::default();
        let effective = effective_limits(
            RunRoute::ModelBasedTest,
            RequestLimits {
                value_limits: published.value,
                observation: None,
            },
            &overrides,
        )
        .unwrap();
        assert_eq!(effective.value, published.value);
        assert_eq!(
            analyze_limits(published, &overrides)
                .subject
                .expansion
                .max_candidates,
            200_000
        );
    }

    /// FR-255 Behavior 16: every setting the stage limits hold is classified
    /// into a family, so a route's table decides it, and the export family is
    /// exactly the `export.*` settings.
    #[test]
    #[trace("FR-255-AC-37")]
    fn every_stage_setting_a_run_holds_has_a_family() {
        for setting in Setting::ALL.iter().copied() {
            let held = SpineLimits::default().set_bound(setting, 0);
            let family = family(setting);
            if held {
                assert!(family.is_some(), "{setting}");
            }
            assert_eq!(
                family == Some(Family::Export),
                setting.name().starts_with("export."),
                "{setting}"
            );
        }
    }

    #[test]
    fn call_routes_apply_population_admission_limits() {
        let setting = Setting::AdmissionPopulationMembers;
        let bounds = std::collections::BTreeMap::from([(setting, 7)]);
        let overrides = RequestOverrides {
            limits: Some(&bounds),
            ..RequestOverrides::default()
        };

        admit(RunRoute::Call, &overrides).expect("source calls accept admission limits");
        admit(RunRoute::PackageCall, &overrides).expect("package calls accept admission limits");
        assert_eq!(
            overrides.population_admission_limits().population_members,
            7
        );
    }
}
