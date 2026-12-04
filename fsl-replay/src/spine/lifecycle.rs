// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-275, FR-276, FR-278 (ADR-029 OP-1): the spine's front end as typed
//! library operations. [`parse`] reads source bytes into syntax (S1, S2),
//! [`select`] admits the domain packages a unit's `model` declarations name
//! (I1), [`check`] checks and links (S3, S4) and [`package`] emits the
//! checked package (E4). [`execute`] calls a checked function (S6a); its
//! signature names `fsl_eval` types, which the spine's public surface may
//! not (FR-100-AC-8), so it is crate-internal.
//!
//! Each operation takes its predecessor's own type, so a program that passes
//! another stage's value, raw bytes or an unchecked value does not compile.
//! Each takes a caller-owned [`Cancel`] handle: a handle already cancelled
//! returns before any charge, and a handle cancelled during the operation
//! stops it at its next meter charge, with no output (FR-276). The library
//! reads no clock.
//!
//! [`CheckedUnit`] and [`EmittedUnit`] hold the stage outputs
//! `fsl_package::CheckedPackage` and `fsl_package::EmittedPackage` with the
//! sources the unit was compiled from, which the package's replay needs and
//! the stage types do not carry.
//!
//! A stage refusal is the refusing stage's [`CompileRefusal`], boxed. A
//! reached stage limit is [`StageFailure::Limit`] naming its setting
//! (FR-255), a reached ceiling of the caller's budget (model normalization,
//! intake) is that stage's `resource_exhausted` refusal (FR-255 Behavior 1),
//! and a broken invariant is [`StageFailure::Fault`] (FR-275). Each
//! output carries the work each stage did ([`Staged::work`], FR-275-AC-5). The
//! composition `parse`, `select`, `check`, `package` over a source returns
//! the same bytes, stage and cause code the CLI's `compile` writes for it.
//!
//! # Wrong-stage input does not compile
//!
//! Raw source bytes are not a [`ParsedUnitSource`], and the control with the
//! right type compiles:
//!
//! ```compile_fail
//! # use fsl_replay::spine::{check, AdmittedModels, DependencyInput, SpineLimits};
//! # use filament_exact::Cancel;
//! let _ = check(
//!     b"language \"ix:native\" edition \"1-draft\";",
//!     &AdmittedModels::default(),
//!     &DependencyInput::default(),
//!     SpineLimits::default(),
//!     &Cancel::new(),
//! );
//! ```
//!
//! ```
//! # use fsl_replay::spine::{
//! #     check, AdmittedModels, DependencyInput, ParsedUnitSource, SpineLimits,
//! # };
//! # use filament_exact::Cancel;
//! fn control(parsed: &ParsedUnitSource) {
//!     let _ = check(
//!         parsed,
//!         "fixture".to_owned(),
//!         &AdmittedModels::default(),
//!         &DependencyInput::default(),
//!         SpineLimits::default(),
//!         &Cancel::new(),
//!     );
//! }
//! ```
//!
//! A [`ParsedUnitSource`] is not a [`CheckedUnit`], so it cannot be emitted:
//!
//! ```compile_fail
//! # use fsl_replay::spine::{package, PackageLimits, ParsedUnitSource};
//! # use filament_exact::Cancel;
//! fn emit(parsed: &ParsedUnitSource) {
//!     let _ = package(parsed, PackageLimits::default(), &Cancel::new());
//! }
//! ```
//!
//! ```
//! # use fsl_replay::spine::{package, CheckedUnit, PackageLimits};
//! # use filament_exact::Cancel;
//! fn control(checked: &CheckedUnit) {
//!     let _ = package(checked, PackageLimits::default(), &Cancel::new());
//! }
//! ```

use filament_semantic_value::checking::CheckMode;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use filament_exact::Cancel;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::semantic_node::IdentityRefusal;
use fsl_cst::Limits as SourceLimits;
use fsl_eval::value::S6aRewardEvaluator;
use fsl_forms::{parse_clause_text, FormsRefusal, ParsedUnit};
use fsl_foundation::diagnostic::{LimitExceeded, Locus, StageFailure, StageWork, Staged};
use fsl_foundation::selection::ImportSelection;
use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion};
use fsl_foundation::source::Source;
use fsl_foundation::Setting;
use fsl_foundation::SyntaxLimit;
use fsl_foundation::{Code, SourceIdentity};
use fsl_package as pkg;
use fsl_package::{read_import_view, AdmittedPackages, Emission, Import, ImportViewRefusal};
use fsl_semantics::check::{
    resolve_profiles, AdmittedImport, AssemblyCause, AssemblyError, CheckCause,
    CorrespondenceConflict, KeyFault, Obligation, OperandText, PackageDeclarations,
    SemanticCheckRefusal,
};
use fsl_semantics::library::extension::{CoreVocabulary, HeldExtensions};
use fsl_semantics::library::{ImportView, LibraryName};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{
    admit_unit_with_cancel, admit_units_with_cancel, SelectedModel, SelectedModels, UnitIntakeCause,
};
use fsl_semantics::value::identity_limit;
use ix_trace_rs::implements;

use super::subject::StaticSubjectInput;
use super::{
    region, CompileRefusal, DependencyInput, ImportRefusal, NestedRefusal, SpineLimits,
    SuppliedLibrary, UnitListRefusal,
};
use super::{BuildProvenance, StaticSubject, SubjectUnavailable};

/// What a front-end operation returns when it produces no output: the
/// stage's refusal, a reached limit, a cancellation or a fault.
pub type FrontEndFailure = StageFailure<Box<CompileRefusal>, FrontEndFailurePayload>;

/// Additional stage results retained when the front end refuses.
#[derive(Clone, Debug, Default)]
pub struct FrontEndFailurePayload {
    /// Independent protocol results reached before the refusing stage ended.
    pub protocol_results: Vec<super::ProtocolResult>,
    /// Parse report retained when S1 and S2 completed before an S2 refusal.
    pub parsed: Option<Box<ParseReport>>,
}

/// FR-663's report of a completed S1 parse, including a later S2 refusal.
#[derive(Clone, Debug)]
pub struct ParseReport {
    /// The source identity labels.
    pub source: fsl_foundation::source::provenance::RawSourceRef,
    /// The display path supplied to the parse operation.
    pub path: String,
    /// Source byte count.
    pub bytes: usize,
    /// Effective limits under which S1 ran.
    pub limits: fsl_cst::Limits,
    /// S1 token count.
    pub tokens: usize,
    /// S1 CST node count.
    pub nodes: usize,
    /// S1 work units charged.
    pub work_units: u64,
}

impl ParseReport {
    fn from_parsed(parsed: &fsl_cst::ParsedSource, work_units: u64) -> Self {
        Self {
            source: parsed.source().reference().clone(),
            path: parsed.source().path().to_owned(),
            bytes: parsed.source().text().len(),
            limits: parsed.effective_limits(),
            tokens: parsed.cst().tokens().len(),
            nodes: parsed.cst().nodes().len(),
            work_units,
        }
    }
}

/// A profile-aware check failure. Profile closure outcomes are retained even
/// when closure or the subsequent ordinary S3 check refuses the unit.
#[derive(Debug)]
pub enum ProfileCheckFailure {
    /// At least one selected profile's registered dependency closure refused;
    /// no checked package was admitted.
    Closure {
        /// Every protocol profile use reached in source order.
        profile_uses: Vec<super::ProfileUseResult>,
    },
    /// Profile closures completed, but the ordinary spine check refused.
    Check {
        /// The original typed spine failure.
        failure: Box<FrontEndFailure>,
        /// Every completed profile use, including wrong-kind site outcomes.
        profile_uses: Vec<super::ProfileUseResult>,
    },
}

struct StageError {
    refusal: Box<CompileRefusal>,
    protocol_results: Option<Vec<super::ProtocolResult>>,
    parsed: Option<Box<ParseReport>>,
}

#[derive(Clone, Debug)]
enum ProtocolFailure {
    Source(fsl_cst::CompleteDiagnostic),
    SourceDiagnostics(Vec<fsl_cst::CompleteDiagnostic>),
    Forms {
        failure: FormsRefusal,
        region: Option<SourceRegion>,
    },
    Check {
        refusals: Vec<SemanticCheckRefusal>,
        region: Option<SourceRegion>,
    },
    CheckDiagnostics {
        refusals: Vec<SemanticCheckRefusal>,
        regions: Vec<Option<SourceRegion>>,
    },
}

impl ProtocolFailure {
    fn from_refusal(refusal: CompileRefusal) -> Self {
        match refusal {
            CompileRefusal::Source(diagnostic) => Self::Source(*diagnostic),
            CompileRefusal::SourceDiagnostics { diagnostics } => {
                Self::SourceDiagnostics(diagnostics)
            }
            CompileRefusal::Forms { failure, region } => Self::Forms { failure, region },
            CompileRefusal::Check { refusals, region } => Self::Check { refusals, region },
            CompileRefusal::CheckDiagnostics { refusals, regions } => {
                Self::CheckDiagnostics { refusals, regions }
            }
            other => Self::Check {
                refusals: Vec::new(),
                region: match other {
                    CompileRefusal::Limit(limit) => limit.locus().and_then(|locus| match locus {
                        Locus::Region(region) => Some(region.clone()),
                        _ => None,
                    }),
                    _ => None,
                },
            },
        }
    }

    fn to_refusal(&self) -> CompileRefusal {
        match self {
            Self::Source(diagnostic) => CompileRefusal::Source(Box::new(diagnostic.clone())),
            Self::SourceDiagnostics(diagnostics) => CompileRefusal::SourceDiagnostics {
                diagnostics: diagnostics.clone(),
            },
            Self::Forms { failure, region } => CompileRefusal::Forms {
                failure: failure.clone(),
                region: region.clone(),
            },
            Self::Check { refusals, region } => CompileRefusal::Check {
                refusals: refusals.clone(),
                region: region.clone(),
            },
            Self::CheckDiagnostics { refusals, regions } => CompileRefusal::CheckDiagnostics {
                refusals: refusals.clone(),
                regions: regions.clone(),
            },
        }
    }
}

impl From<Box<CompileRefusal>> for StageError {
    fn from(refusal: Box<CompileRefusal>) -> Self {
        Self {
            refusal,
            protocol_results: None,
            parsed: None,
        }
    }
}

impl StageError {
    fn with_protocol_results(
        refusal: Box<CompileRefusal>,
        protocol_results: Vec<super::ProtocolResult>,
    ) -> Self {
        Self {
            refusal,
            protocol_results: Some(protocol_results),
            parsed: None,
        }
    }

    fn with_parsed_report(mut self, parsed: ParseReport) -> Self {
        self.parsed = Some(Box::new(parsed));
        self
    }
}

/// The charges `run` made against `cancel`, added to `counter`: the work of
/// one stage (FR-275-AC-5).
fn charged<T>(cancel: &Cancel, counter: &mut u64, run: impl FnOnce() -> T) -> T {
    let before = cancel.charges();
    let output = run();
    *counter = counter.saturating_add(u64::from(cancel.charges().saturating_sub(before)));
    output
}

/// The one place an operation's outcome is decided. A handle already
/// cancelled returns before `run` makes any charge. Otherwise a charge that
/// saw the cancellation makes `run` stop early, and its result, whatever
/// the denial became on its way up, is replaced by the cancellation: an
/// operation that was cancelled returns no output. A refusal that is a
/// reached limit is returned as the limit, naming its setting
/// (FR-255), and one that is a broken invariant as the fault (FR-275).
fn stage<T, E>(
    cancel: &Cancel,
    source_len: &dyn Fn(&SourceIdentity) -> Option<usize>,
    run: impl FnOnce(&mut StageWork) -> Result<T, E>,
) -> Result<Staged<T>, FrontEndFailure>
where
    E: Into<StageError>,
{
    if let Some(cause) = cancel.cause() {
        return Err(StageFailure::Cancelled(cause));
    }
    // The stages' charges are counted while the operation runs; an
    // evaluation that counts nothing polls with a load alone.
    let _counting = cancel.count_charges();
    let mut work = StageWork::default();
    let result = run(&mut work);
    if let Some(cause) = cancel.tripped() {
        return Err(StageFailure::Cancelled(cause));
    }
    match result {
        Ok(value) => Ok(Staged::new(value).with_work(work)),
        Err(refusal) => Err(failure_of(refusal.into(), source_len)),
    }
}

/// `refusal` as the stage failure it is: a limit, a fault or a refusal.
/// `source_len` gives the byte length of the source an identity labels, for
/// the byte ceiling's counter.
fn failure_of(
    error: StageError,
    source_len: &dyn Fn(&SourceIdentity) -> Option<usize>,
) -> FrontEndFailure {
    let StageError {
        refusal,
        protocol_results,
        parsed,
    } = error;
    let has_payload = protocol_results.is_some() || parsed.is_some();
    let payload = FrontEndFailurePayload {
        protocol_results: protocol_results.unwrap_or_default(),
        parsed,
    };
    if let Some(limit) = limit_of(&refusal, source_len) {
        return if has_payload {
            StageFailure::LimitWithPayload(limit, payload)
        } else {
            StageFailure::Limit(limit)
        };
    }
    if let Some(fault) = fault_of(&refusal) {
        return StageFailure::Fault(fault);
    }
    if has_payload {
        StageFailure::RefusedWithPayload(Box::new(refusal), payload)
    } else {
        StageFailure::Refused(refusal)
    }
}

/// The reached limit `refusal` reports, with the setting that raises it
/// (FR-255), or `None` for a refusal that is not a limit.
fn limit_of(
    refusal: &CompileRefusal,
    source_len: &dyn Fn(&SourceIdentity) -> Option<usize>,
) -> Option<LimitExceeded> {
    let mut refusal = refusal;
    while let CompileRefusal::Dependency { refusal: inner, .. } = refusal {
        refusal = inner.as_ref();
    }
    limit_of_leaf(refusal, source_len)
}

fn limit_of_leaf(
    refusal: &CompileRefusal,
    source_len: &dyn Fn(&SourceIdentity) -> Option<usize>,
) -> Option<LimitExceeded> {
    let at = |limit: LimitExceeded, region: Option<&SourceRegion>| {
        limit.at(region.cloned().map(Locus::Region))
    };
    match refusal {
        CompileRefusal::Source(diagnostic) => {
            // The counter at the failed charge: the source's real length for
            // the byte ceiling, and the first value past the bound for the
            // charges that stop at it (a token, a node, a parser step).
            let (setting, configured, actual) = match diagnostic.limit()? {
                SyntaxLimit::SourceBytes { bound } => (
                    Setting::S1InputBytes,
                    bound,
                    source_len(&diagnostic.source).unwrap_or(bound + 1),
                ),
                SyntaxLimit::Tokens { bound } => (Setting::S1Tokens, bound, bound + 1),
                SyntaxLimit::Nodes { bound } => (Setting::S1Nodes, bound, bound + 1),
                // Bound and counter are both in parser steps: the unit's total
                // step budget, which `s1.work_units` sets per token.
                SyntaxLimit::Work { bound } => (Setting::S1WorkUnits, bound, bound + 1),
            };
            let limit = LimitExceeded::new(
                setting,
                u64::try_from(configured).unwrap_or(u64::MAX),
                u128::try_from(actual).unwrap_or(u128::MAX),
            );
            Some(at(limit, diagnostic.region.as_ref()))
        }
        // A `ModelNormalizationLimitsV1` ceiling and the intake byte limit
        // are the caller's budgets wherever they are read, so intake keeps
        // them as its `resource_exhausted` refusal (ADR-014 section 1,
        // FR-255 Behavior 1), not a stage limit.
        CompileRefusal::Intake { .. } => None,
        CompileRefusal::Check { refusals, region } => {
            if let Some((bound, required)) =
                refusals
                    .iter()
                    .find_map(|refusal| match refusal.cause.unwrapped() {
                        CheckCause::Identity(IdentityRefusal::InputBytes { bound, required }) => {
                            Some((*bound, *required))
                        }
                        _ => None,
                    })
            {
                return Some(at(identity_limit(bound, required), region.as_ref()));
            }
            let cause = refusals
                .iter()
                .find_map(|refusal| match refusal.cause.unwrapped() {
                    CheckCause::ResourceExhausted(cause) => Some(cause),
                    _ => None,
                })?;
            let locus = cause.region.as_ref().or(region.as_ref());
            Some(at(
                LimitExceeded::new(cause.kind.setting(), cause.limit, cause.actual),
                locus,
            ))
        }
        CompileRefusal::CheckDiagnostics { refusals, regions } => {
            if let Some((index, bound, required)) =
                refusals.iter().enumerate().find_map(|(index, refusal)| {
                    match refusal.cause.unwrapped() {
                        CheckCause::Identity(IdentityRefusal::InputBytes { bound, required }) => {
                            Some((index, *bound, *required))
                        }
                        _ => None,
                    }
                })
            {
                return Some(at(
                    identity_limit(bound, required),
                    regions.get(index).and_then(Option::as_ref),
                ));
            }
            let (index, cause) = refusals.iter().enumerate().find_map(|(index, refusal)| {
                match refusal.cause.unwrapped() {
                    CheckCause::ResourceExhausted(cause) => Some((index, cause)),
                    _ => None,
                }
            })?;
            let locus = cause
                .region
                .as_ref()
                .or_else(|| regions.get(index).and_then(Option::as_ref));
            Some(at(
                LimitExceeded::new(cause.kind.setting(), cause.limit, cause.actual),
                locus,
            ))
        }
        CompileRefusal::Assembly { refusal, .. } => {
            refusal.errors.iter().find_map(|error| match &error.cause {
                AssemblyCause::TypeLimit(limit)
                | AssemblyCause::DecimalScaleLimit(limit)
                | AssemblyCause::IdentityLimit(limit) => Some(limit.clone()),
                _ => None,
            })
        }
        CompileRefusal::Import {
            refusal: ImportRefusal::Limit(limit),
            region,
        } => Some(at(limit.clone(), region.as_ref())),
        // `limit_of` unwraps dependencies before it calls this.
        CompileRefusal::Dependency { .. } => None,
        CompileRefusal::Import {
            refusal: ImportRefusal::View { refusal, .. },
            ..
        } => match &**refusal {
            ImportViewRefusal::Read { refusal, .. } => match refusal.as_ref() {
                StageFailure::Limit(limit) => Some(limit.clone()),
                _ => None,
            },
            _ => None,
        },
        CompileRefusal::Limit(limit) => Some(limit.clone()),
        CompileRefusal::UnitList(_)
        | CompileRefusal::SourceDiagnostics { .. }
        | CompileRefusal::Forms { .. }
        | CompileRefusal::OperationClause { .. }
        | CompileRefusal::TypeInvariant { .. }
        | CompileRefusal::Profile { .. }
        | CompileRefusal::Extension(_)
        | CompileRefusal::DependencyInput(_)
        | CompileRefusal::Import { .. }
        | CompileRefusal::Link(_)
        | CompileRefusal::Emit(..)
        | CompileRefusal::Omitted(_) => None,
    }
}

/// The internal fault `refusal` reports (FR-275), or `None` for a refusal of
/// the input.
fn fault_of(refusal: &CompileRefusal) -> Option<InternalFault> {
    let mut refusal = refusal;
    while let CompileRefusal::Dependency { refusal: inner, .. } = refusal {
        refusal = inner.as_ref();
    }
    fault_of_leaf(refusal)
}

fn fault_of_leaf(refusal: &CompileRefusal) -> Option<InternalFault> {
    match refusal {
        CompileRefusal::Check { refusals, .. }
        | CompileRefusal::CheckDiagnostics { refusals, .. } => {
            refusals
                .iter()
                .find_map(|refusal| match refusal.cause.unwrapped() {
                    CheckCause::InternalFault(fault) => {
                        let named = match fault.as_ref() {
                            KeyFault::CorrespondenceConflict(conflict) => match conflict.as_ref() {
                                CorrespondenceConflict::NodeRebound {
                                    node,
                                    recorded,
                                    offered,
                                } => vec![
                                    ("node", format!("{node:?}")),
                                    ("recorded", format!("{recorded:?}")),
                                    ("offered", format!("{offered:?}")),
                                ],
                                CorrespondenceConflict::DeclarationRebound {
                                    declaration,
                                    recorded,
                                    offered,
                                } => vec![
                                    ("declaration", format!("{declaration:?}")),
                                    ("recorded", format!("{recorded:?}")),
                                    ("offered", format!("{offered:?}")),
                                ],
                            },
                            _ => Vec::new(),
                        };
                        Some(InternalFault::new("S3", fault.invariant()).with_named(named))
                    }
                    _ => None,
                })
        }
        CompileRefusal::Intake { refusal, .. }
            if matches!(refusal.cause, UnitIntakeCause::Invariant) =>
        {
            Some(InternalFault::new(
                "I1",
                "record-reader-refused-with-no-refusal",
            ))
        }
        CompileRefusal::Dependency { .. } => None,
        _ => None,
    }
}

/// The stage refusal of `failure`, for a caller that made its own [`Cancel`]
/// handle and shares it with nobody, so it is never cancelled. A reached
/// limit is the refusal [`CompileRefusal::Limit`]. A failure that is not a
/// refusal or a limit, a fault or a cancellation of a handle nobody shares,
/// is returned as the fault it is.
pub fn refusal_or_fault(failure: FrontEndFailure) -> Result<Box<CompileRefusal>, InternalFault> {
    match failure {
        StageFailure::Refused(refusal) => Ok(refusal),
        StageFailure::RefusedWithPayload(refusal, _) => Ok(*refusal),
        StageFailure::Limit(limit) => Ok(Box::new(CompileRefusal::Limit(limit))),
        StageFailure::LimitWithPayload(limit, _) => Ok(Box::new(CompileRefusal::Limit(limit))),
        StageFailure::Fault(fault) => Err(fault),
        StageFailure::Cancelled(_) => Err(InternalFault::new(
            "spine",
            "cancelled-without-a-shared-handle",
        )),
    }
}

/// The request [`parse`] takes: the unit's source bytes, the identity they
/// are labelled with and the path they are displayed as. The path is only
/// displayed, never opened.
#[derive(Clone, Copy, Debug)]
pub struct ParseRequest<'a> {
    /// The source's identity.
    pub source: &'a SourceIdentity,
    /// The path the source is displayed as.
    pub path: &'a str,
    /// The source bytes.
    pub bytes: &'a [u8],
}

/// A unit read into syntax (S1) and forms (S2).
#[derive(Clone, Debug)]
pub struct ParsedUnitSource {
    syntax: fsl_cst::ParsedSource,
    unit: ParsedUnit,
    /// The extension definitions the unit was parsed against (FR-354).
    extensions: HeldExtensions,
    protocol_results: Vec<super::ProtocolResult>,
    protocol_forms_refusal: Option<FormsRefusal>,
}

/// S3-ready admitted source units. Units are held in FR-480 canonical owner
/// order; assembly and emission are deliberately left to the later stage.
#[derive(Clone, Debug)]
pub struct AdmittedUnitList {
    units: Vec<ParsedUnitSource>,
    /// Indices into `units` in the caller's order, without another copy of
    /// each parsed source unit.
    input_order: Vec<usize>,
}

impl AdmittedUnitList {
    /// Parsed source units in ascending UTF-8 (`authority`, `identity`) order.
    pub fn units(&self) -> &[ParsedUnitSource] {
        &self.units
    }
}

/// FR-480 pre-parse checks. Call before parsing any request so empty lists,
/// repeated source owners and source/library owner collisions win over S1/S2
/// failures in the units.
pub fn preflight_unit_list(
    requests: &[ParseRequest<'_>],
    dependencies: &DependencyInput,
) -> Result<(), Box<CompileRefusal>> {
    if requests.is_empty() {
        return Err(unit_list_refusal(UnitListRefusal::Empty));
    }
    for (second, request) in requests.iter().enumerate() {
        if let Some(first) = requests[..second]
            .iter()
            .position(|earlier| same_owner(earlier.source, request.source))
        {
            return Err(unit_list_refusal(UnitListRefusal::DuplicateOwner {
                first,
                second,
                authority: request.source.authority.clone(),
                identity: request.source.identity.clone(),
            }));
        }
        for (library, supplied) in dependencies
            .library_units
            .iter()
            .flat_map(|(library, units)| units.iter().map(move |unit| (library, unit)))
        {
            if same_owner(&supplied.source, request.source) {
                return Err(unit_list_refusal(UnitListRefusal::LibraryOwner {
                    unit: second,
                    library: library.to_string(),
                    authority: request.source.authority.clone(),
                    identity: request.source.identity.clone(),
                }));
            }
        }
    }
    Ok(())
}

/// FR-480 post-parse unit-list checks and canonical ordering. Parsing remains
/// the caller's responsibility and must be performed once per request in
/// request order after [`preflight_unit_list`].
pub fn admit_parsed_unit_list(
    mut units: Vec<ParsedUnitSource>,
    dependencies: &DependencyInput,
) -> Result<AdmittedUnitList, Box<CompileRefusal>> {
    if units.is_empty() {
        return Err(unit_list_refusal(UnitListRefusal::Empty));
    }
    let requests: Vec<_> = units
        .iter()
        .map(|unit| unit.source().identity().clone())
        .collect();
    // Keep the same source/library admission rule for callers that compose
    // this helper without first calling preflight_unit_list.
    for (unit, identity) in requests.iter().enumerate() {
        for (library, supplied) in dependencies
            .library_units
            .iter()
            .flat_map(|(library, units)| units.iter().map(move |unit| (library, unit)))
        {
            if same_owner(&supplied.source, identity) {
                return Err(unit_list_refusal(UnitListRefusal::LibraryOwner {
                    unit,
                    library: library.to_string(),
                    authority: identity.authority.clone(),
                    identity: identity.identity.clone(),
                }));
            }
        }
    }
    for second in 0..units.len() {
        if let Some(first) =
            (0..second).find(|first| same_owner(&requests[*first], &requests[second]))
        {
            return Err(unit_list_refusal(UnitListRefusal::DuplicateOwner {
                first,
                second,
                authority: requests[second].authority.clone(),
                identity: requests[second].identity.clone(),
            }));
        }
    }
    let first_header = header_span(&units[0]);
    let first_profiles: Vec<_> = units[0]
        .unit()
        .selections()
        .profiles
        .iter()
        .map(|selection| selection.selection.identity.as_str())
        .collect();
    for (index, unit) in units.iter().enumerate().skip(1) {
        let profiles: Vec<_> = unit
            .unit()
            .selections()
            .profiles
            .iter()
            .map(|selection| selection.selection.identity.as_str())
            .collect();
        if !headers_match(
            units[0].unit().edition(),
            &first_profiles,
            unit.unit().edition(),
            &profiles,
        ) {
            let second_header = header_span(unit);
            return Err(unit_list_refusal(UnitListRefusal::HeaderConflict {
                first_unit: Box::new(requests[0].clone()),
                first_header,
                second_unit: Box::new(requests[index].clone()),
                second_header,
                region: region(unit.source().reference(), second_header),
            }));
        }
    }
    for (unit_index, unit) in units.iter().enumerate() {
        for import in &unit.unit().selections().imports {
            if let Some(sibling) = requests.iter().enumerate().find_map(|(index, source)| {
                (index != unit_index && source.identity == import.identity).then_some(index)
            }) {
                if !dependencies.libraries.contains_key(
                    &LibraryName::new(&import.identity)
                        .unwrap_or_else(|_| unreachable!("parsed import identities are validated")),
                ) {
                    return Err(unit_list_refusal(UnitListRefusal::SiblingImport {
                        identity: import.identity.clone(),
                        unit: Box::new(requests[sibling].clone()),
                        region: region(unit.source().reference(), import.identity_span),
                    }));
                }
            }
        }
    }
    let mut names: BTreeMap<&str, (usize, fsl_foundation::Span)> = BTreeMap::new();
    for (unit_index, unit) in units.iter().enumerate() {
        for form in unit.unit().forms() {
            let Some(name) = form.declared_name() else {
                continue;
            };
            let span = form.span();
            if let Some((first, first_span)) = names.insert(name, (unit_index, span)) {
                if first != unit_index {
                    return Err(unit_list_refusal(UnitListRefusal::DuplicateName {
                        name: name.to_owned(),
                        first_unit: Box::new(requests[first].clone()),
                        first_span,
                        second_unit: Box::new(requests[unit_index].clone()),
                        second_span: span,
                    }));
                }
            }
        }
    }
    let mut paired: Vec<_> = requests
        .into_iter()
        .zip(units.drain(..))
        .enumerate()
        .collect();
    paired.sort_by(|(_, (left, _)), (_, (right, _))| {
        left.authority
            .as_bytes()
            .cmp(right.authority.as_bytes())
            .then_with(|| left.identity.as_bytes().cmp(right.identity.as_bytes()))
    });
    let mut input_order = vec![0; paired.len()];
    let mut canonical_units = Vec::with_capacity(paired.len());
    for (canonical_index, (input_index, (_, unit))) in paired.into_iter().enumerate() {
        input_order[input_index] = canonical_index;
        canonical_units.push(unit);
    }
    Ok(AdmittedUnitList {
        units: canonical_units,
        input_order,
    })
}

fn unit_list_refusal(refusal: UnitListRefusal) -> Box<CompileRefusal> {
    Box::new(CompileRefusal::UnitList(refusal))
}

fn same_owner(first: &SourceIdentity, second: &SourceIdentity) -> bool {
    first.authority == second.authority && first.identity == second.identity
}

fn header_span(unit: &ParsedUnitSource) -> fsl_foundation::Span {
    let end = unit
        .unit()
        .selections()
        .profiles
        .last()
        .map(|profile| profile.span.end)
        .or_else(|| fsl_cst::declared_edition(unit.source().text()).map(|edition| edition.span.end))
        .unwrap_or(0);
    fsl_foundation::Span { start: 0, end }
}

fn language_header_span(unit: &ParsedUnitSource) -> fsl_foundation::Span {
    let end = unit
        .syntax()
        .cst()
        .nodes()
        .iter()
        .find(|node| node.production() == fsl_cst::Production::Header)
        .map_or(0, |node| node.span().end);
    fsl_foundation::Span { start: 0, end }
}

fn headers_match(
    first_edition: Option<&str>,
    first_profiles: &[&str],
    second_edition: Option<&str>,
    second_profiles: &[&str],
) -> bool {
    first_edition == second_edition && first_profiles == second_profiles
}

impl ParsedUnitSource {
    /// The unit's source, exactly as S1 read it.
    pub fn source(&self) -> &Source {
        self.syntax.source()
    }

    /// S1's parse, whose [`LosslessCst`](fsl_cst::LosslessCst) tooling reads.
    pub fn syntax(&self) -> &fsl_cst::ParsedSource {
        &self.syntax
    }

    /// S2's forms.
    pub fn unit(&self) -> &ParsedUnit {
        &self.unit
    }

    /// Per-protocol results retained through S2 for a caller that continues
    /// the unit after an attributable protocol refusal.
    pub fn protocol_results(&self) -> &[super::ProtocolResult] {
        &self.protocol_results
    }
}

/// Give an unproved range refusal the exact source spelling of its arithmetic
/// node for the diagnostic message (FR-577).
fn name_operand(
    refusals: &mut [SemanticCheckRefusal],
    region: Option<&SourceRegion>,
    sources: &[ParsedUnitSource],
) {
    let (Some(SemanticCheckRefusal { cause, .. }), Some(region)) = (refusals.first_mut(), region)
    else {
        return;
    };
    let CheckCause::Unproved(Obligation::Range {
        required, operand, ..
    }) = cause.as_mut()
    else {
        return;
    };
    if required.lower.is_none() && required.upper.is_none() {
        return;
    }
    let (Ok(start), Ok(end)) = (
        usize::try_from(region.start()),
        usize::try_from(region.end()),
    ) else {
        return;
    };
    let Some(source_text) = sources
        .iter()
        .map(ParsedUnitSource::source)
        .find(|source| source.render(region).is_some())
        .and_then(|source| source.slice(fsl_foundation::Span { start, end }))
    else {
        return;
    };
    let text = operand.text().map_or_else(
        || source_text.to_owned(),
        |diagnostic| format!("{source_text} ({diagnostic})"),
    );
    *operand = OperandText::new(&text);
}

/// The source that owns an assembler error whose cause names its declaration.
/// Aggregate units have source-local spans, so the primary source alone
/// cannot identify the declaration that caused a cross-unit refusal.
fn assembly_error_source<'a>(
    error: &AssemblyError,
    source_units: &'a [ParsedUnitSource],
) -> Option<&'a RawSourceRef> {
    let names = match &error.cause {
        AssemblyCause::QuantityCycle { edges } => edges
            .first()
            .map(|(declaration, _)| vec![declaration.as_str()]),
        AssemblyCause::UnitGraphTopology { retained, .. } => Some(
            retained
                .iter()
                .filter_map(|value| match value {
                    fsl_semantics::check::TopologyRetained::Unit { name, .. }
                    | fsl_semantics::check::TopologyRetained::Dimension { name, .. }
                    | fsl_semantics::check::TopologyRetained::TargetName(name) => {
                        Some(name.as_str())
                    }
                    fsl_semantics::check::TopologyRetained::Scale(_)
                    | fsl_semantics::check::TopologyRetained::Offset(_) => None,
                    fsl_semantics::check::TopologyRetained::Edge { from, .. } => {
                        Some(from.as_str())
                    }
                })
                .collect(),
        ),
        _ => None,
    }?;

    source_units.iter().find_map(|source_unit| {
        let owns_declaration = source_unit
            .unit()
            .forms()
            .iter()
            .any(|form| match form.form() {
                fsl_forms::DeclarationForm::Dimension(dimension) => {
                    names.contains(&dimension.name.name.as_str())
                }
                fsl_forms::DeclarationForm::Unit(unit) => names.contains(&unit.name.name.as_str()),
                _ => false,
            });
        owns_declaration.then(|| source_unit.source().reference())
    })
}

/// The domain packages a unit's `model` declarations selected, admitted at
/// I1, with the package documents they were admitted from.
#[derive(Clone, Debug, Default)]
pub struct AdmittedModels {
    models: SelectedModels,
    packages: fsl_semantics::model::intake::PackageInput,
}

impl AdmittedModels {
    /// The admitted `model` declarations, in source order.
    pub fn models(&self) -> &[SelectedModel] {
        &self.models
    }

    /// Borrow the original model-admission owner, including its genuine rows.
    /// A call's reference catalog must not rebuild authority from entry slices.
    pub fn selected_models(&self) -> &SelectedModels {
        &self.models
    }

    /// The supplied domain package documents, by package identity.
    pub(crate) fn packages(&self) -> &fsl_semantics::model::intake::PackageInput {
        &self.packages
    }
}

/// A unit checked and linked: the in-process checked package and the
/// sources it was compiled from.
#[derive(Debug)]
pub struct CheckedUnit {
    package: Arc<pkg::CheckedPackage>,
    source: Source,
    sources: Vec<Source>,
    type_report: TypeReport,
    pub(crate) protocol_check_sites: Vec<ProtocolCheckSite>,
    libraries: Vec<Source>,
    /// The library identity of each entry of `libraries`, in the same order.
    library_names: Vec<LibraryName>,
    /// The v2 bytes each resolved library was admitted from, emitted once
    /// during S4 for its import view and retained here by library identity.
    library_packages: Arc<BTreeMap<LibraryName, pkg::EmittedPackage>>,
    library_admissions: Arc<AdmittedPackages>,
    protocol_results: Vec<super::ProtocolResult>,
    profile_uses: Vec<super::ProfileUseResult>,
    protocol_failure: Option<ProtocolFailure>,
    static_subject: Result<StaticSubject, SubjectUnavailable>,
    build_provenance: BuildProvenance,
}

/// One checked FSL protocol `check` clause's exact source region.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolCheckSite {
    /// Authored protocol declaration name.
    pub protocol: String,
    /// Authored check clause name.
    pub clause: String,
    /// Exact check-expression source region.
    pub region: fsl_foundation::Span,
}

impl CheckedUnit {
    /// The shared checked package used by the evaluator's retained closure.
    pub(crate) fn shared_package(&self) -> &Arc<pkg::CheckedPackage> {
        &self.package
    }

    /// The S4 in-process package.
    pub fn package(&self) -> &pkg::CheckedPackage {
        self.package.as_ref()
    }

    /// Per-protocol results through S3, retained even when a sibling refused.
    pub fn protocol_results(&self) -> &[super::ProtocolResult] {
        &self.protocol_results
    }

    /// Registered protocol profile closures retained by
    /// [`check_with_profile_catalog`]. Ordinary [`check`] does not receive a
    /// registry and therefore returns an empty slice.
    pub fn profile_uses(&self) -> &[super::ProfileUseResult] {
        &self.profile_uses
    }

    /// The unit's own source, exactly as S1 read it (FND-016: a caller
    /// resolving a locus over it reuses this rather than reading the same
    /// bytes again).
    pub fn source(&self) -> &Source {
        &self.source
    }

    /// The type evidence produced from this checked unit's source parse.
    /// The report carries no source identity; its spans resolve through
    /// [`Self::source`].
    pub fn type_report(&self) -> &TypeReport {
        &self.type_report
    }

    /// Authored protocol check clauses and their exact checked source spans.
    pub fn protocol_check_sites(&self) -> &[ProtocolCheckSite] {
        &self.protocol_check_sites
    }

    /// Every library the check actually resolved, transitively, each
    /// exactly as its own S1 read it. Never the full dependency input: a
    /// supplied library the unit's own imports never reached is not compiled
    /// and carries no source here.
    pub fn libraries(&self) -> &[Source] {
        &self.libraries
    }

    /// The static subject established by this successful check.
    pub fn static_subject(&self) -> Result<&StaticSubject, &SubjectUnavailable> {
        self.static_subject.as_ref()
    }

    /// The compile limits and check-stage usage that produced this unit.
    pub fn build_provenance(&self) -> BuildProvenance {
        self.build_provenance
    }

    /// The libraries authenticated during this same source acquisition.
    pub fn admitted_libraries(&self) -> &AdmittedPackages {
        &self.library_admissions
    }

    /// The retained v2 bytes of every resolved library, shared not copied.
    pub(crate) fn shared_library_packages(
        &self,
    ) -> &Arc<BTreeMap<LibraryName, pkg::EmittedPackage>> {
        &self.library_packages
    }

    /// The source `check` resolved for the library `identity`, if it
    /// resolved one.
    pub(crate) fn library_source(&self, identity: &LibraryName) -> Option<&Source> {
        self.library_names
            .iter()
            .position(|name| name == identity)
            .and_then(|index| self.libraries.get(index))
    }
}

/// The registered profile-definition inventory supplied to
/// [`check_with_profile_catalog`].
#[derive(Clone, Copy, Debug)]
pub struct ProfileCatalogInput<'a> {
    /// Exact registered definitions.
    pub catalog: &'a fsl_semantics::library::bundle::DefinitionCatalog,
    /// Resource limits applied to every selected profile closure.
    pub limits: fsl_semantics::library::bundle::PackageLimits,
}

/// The source, model, dependency, profile and stage inputs for a
/// profile-aware check.
#[derive(Clone, Debug)]
pub struct ProfileCheckInputs<'a> {
    /// The package identity assigned to the checked unit.
    pub package_name: String,
    /// Per-source refinement and clock inputs.
    pub source: SourceInputs<'a>,
    /// The selected domain models.
    pub models: &'a AdmittedModels,
    /// The selected library dependencies.
    pub dependencies: &'a DependencyInput,
    /// The registered profile definitions and their resource limits.
    pub profile_catalog: ProfileCatalogInput<'a>,
    /// The stage limits for this check.
    pub limits: SpineLimits,
}

/// Type evidence retained by S3 for one source unit.
#[derive(Clone, Debug, Default)]
pub struct TypeReport {
    declarations: Vec<TypeDeclaration>,
    requirements: Vec<TypeRequirement>,
    obligations: Vec<PendingObligation>,
}

impl TypeReport {
    /// Declarations owned by the checked unit, in ascending node order.
    pub fn declarations(&self) -> &[TypeDeclaration] {
        &self.declarations
    }

    /// Requirement records owned by the checked unit.
    pub fn requirements(&self) -> &[TypeRequirement] {
        &self.requirements
    }

    /// Claims retained for later analysis or replay.
    pub fn obligations(&self) -> &[PendingObligation] {
        &self.obligations
    }
}

/// One source-owned declaration and its checked value type, when present.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypeDeclaration {
    node: filament_exact::NodeKey,
    kind: fsl_semantics::check::NodeTag,
    value_type: Option<filament_exact::NodeKey>,
}

impl TypeDeclaration {
    /// The declaration's structural node.
    pub fn node(&self) -> &filament_exact::NodeKey {
        &self.node
    }

    /// The checked graph's declaration kind.
    pub fn kind(&self) -> fsl_semantics::check::NodeTag {
        self.kind
    }

    /// The declaration's checked value type, if it has one.
    pub fn value_type(&self) -> Option<&filament_exact::NodeKey> {
        self.value_type.as_ref()
    }
}

/// A requirement occurrence retained with its checked record.
#[derive(Clone, Debug)]
pub struct TypeRequirement {
    occurrence: filament_semantic_value::provenance::OccurrenceKey,
    record: fsl_semantics::check::RequirementRecord,
    span: fsl_foundation::Span,
}

impl TypeRequirement {
    /// The requirement's structural occurrence.
    pub fn occurrence(&self) -> &filament_semantic_value::provenance::OccurrenceKey {
        &self.occurrence
    }

    /// The package's checked requirement record.
    pub fn record(&self) -> &fsl_semantics::check::RequirementRecord {
        &self.record
    }

    /// The requirement's source span, resolved through its CheckedUnit.
    pub fn span(&self) -> fsl_foundation::Span {
        self.span
    }
}

/// A checked claim that remains pending for analysis or replay.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PendingObligation {
    node: filament_exact::NodeKey,
    occurrence: filament_semantic_value::provenance::OccurrenceKey,
    capability_kind: String,
    span: fsl_foundation::Span,
}

impl PendingObligation {
    /// The claim node.
    pub fn node(&self) -> &filament_exact::NodeKey {
        &self.node
    }

    /// The claim's checked occurrence.
    pub fn occurrence(&self) -> &filament_semantic_value::provenance::OccurrenceKey {
        &self.occurrence
    }

    /// The claim form's capability kind.
    pub fn capability_kind(&self) -> &str {
        &self.capability_kind
    }

    /// The source span of this claim or protocol requirement.
    pub fn span(&self) -> fsl_foundation::Span {
        self.span
    }

    /// Every retained obligation is pending until analysis or replay.
    pub const fn state(&self) -> ObligationState {
        ObligationState::Pending
    }
}

/// The discharge state of a checked obligation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ObligationState {
    /// The checked claim awaits analysis or replay.
    Pending,
}

#[implements("FR-514-AC-1")]
fn type_report(graph: &fsl_semantics::CheckedGraph, source: &RawSourceRef) -> TypeReport {
    use fsl_semantics::check::Owner;

    let owner = fsl_semantics::check::SourceOwner::from(source);
    let owns = |node: &fsl_semantics::check::SemanticNode| {
        node.owner() == Some(&Owner::Source(owner.clone()))
    };
    let regions =
        |location: &filament_semantic_value::location::ExpressionLocation| graph.region(location);
    let occurrence_span = |key: &filament_exact::NodeKey,
                           origin: &filament_exact::Origin|
     -> Option<fsl_foundation::Span> {
        let location = graph.occurrence(key.clone(), origin)?;
        let region = regions(location)?;
        if region.source() != source {
            return None;
        }
        Some(fsl_foundation::Span {
            start: usize::try_from(region.start()).ok()?,
            end: usize::try_from(region.end()).ok()?,
        })
    };
    let declarations = graph
        .semantic_graph()
        .nodes()
        .filter(|node| owns(node) && node.declaration().is_some())
        .map(|node| TypeDeclaration {
            node: node.key(),
            kind: node.node_tag(),
            value_type: node.semantic_type(),
        })
        .collect();
    let requirements = graph
        .requirements()
        .iter()
        .filter_map(|(occurrence, record)| {
            Some(TypeRequirement {
                occurrence: occurrence.clone(),
                record: record.clone(),
                span: occurrence_span(occurrence.node(), occurrence.origin())?,
            })
        })
        .collect();
    let mut obligations: Vec<_> = graph
        .requirements()
        .iter()
        .filter_map(|(occurrence, record)| {
            let span = occurrence_span(occurrence.node(), occurrence.origin())?;
            Some(PendingObligation {
                node: occurrence.node().clone(),
                occurrence: occurrence.clone(),
                capability_kind: record.requirements().kind().to_wire().to_owned(),
                span,
            })
        })
        .collect();
    for protocol in graph.protocols() {
        if let Some(keys) = graph.protocol_node_keys(&protocol.name) {
            for control in protocol.controls.controls.iter().filter(|control| {
                control.kind == filament_semantic_value::protocol::ProtocolNodeKind::Check
            }) {
                let Some(node) = keys.nodes.get(&control.node) else {
                    continue;
                };
                let Some(body) = protocol
                    .slots
                    .bodies
                    .iter()
                    .find(|body| body.node == control.node)
                else {
                    continue;
                };
                let location = body.body.root().location();
                let Some(region) = regions(location) else {
                    continue;
                };
                if region.source() != source {
                    continue;
                }
                let Some(start) = usize::try_from(region.start()).ok() else {
                    continue;
                };
                let Some(end) = usize::try_from(region.end()).ok() else {
                    continue;
                };
                let occurrence =
                    filament_semantic_value::provenance::OccurrenceKey::declaration(node.clone());
                obligations.push(PendingObligation {
                    node: node.clone(),
                    occurrence,
                    capability_kind: fsl_semantics::check::Capability::GlobalConformance
                        .to_wire()
                        .to_owned(),
                    span: fsl_foundation::Span { start, end },
                });
            }
        }
        for requirement in &protocol.requirements {
            let Some(temporal) = graph.temporal_clauses().get(requirement.temporal) else {
                continue;
            };
            let key = temporal.identity();
            let claim_origin = temporal.claim().clone();
            if occurrence_span(&key, &claim_origin).is_none() {
                continue;
            }
            let occurrence =
                filament_semantic_value::provenance::OccurrenceKey::new(key.clone(), claim_origin);
            obligations.push(PendingObligation {
                node: key,
                occurrence,
                capability_kind: fsl_semantics::check::Capability::TemporalSatisfaction
                    .to_wire()
                    .to_owned(),
                span: requirement.span,
            });
        }
    }
    obligations.sort_by(|left, right| {
        (
            &left.node,
            left.span.start,
            left.span.end,
            &left.capability_kind,
        )
            .cmp(&(
                &right.node,
                right.span.start,
                right.span.end,
                &right.capability_kind,
            ))
    });
    TypeReport {
        declarations,
        requirements,
        obligations,
    }
}

fn protocol_check_sites(
    parsed: &ParsedUnitSource,
    graph: &fsl_semantics::CheckedGraph,
    report: &TypeReport,
) -> Vec<ProtocolCheckSite> {
    parsed
        .unit()
        .forms()
        .iter()
        .filter_map(|form| {
            let fsl_forms::DeclarationForm::Protocol(protocol_form) = form.form() else {
                return None;
            };
            let protocol = graph.protocol(&protocol_form.name.name)?;
            let keys = graph.protocol_node_keys(&protocol.name)?;
            Some(
                protocol
                    .controls
                    .controls
                    .iter()
                    .filter(|control| {
                        control.kind == filament_semantic_value::protocol::ProtocolNodeKind::Check
                    })
                    .filter_map(|control| {
                        let key = keys.nodes.get(&control.node)?;
                        let obligation = report.obligations.iter().find(|obligation| {
                            &obligation.node == key
                                && obligation.capability_kind
                                    == fsl_semantics::check::Capability::GlobalConformance.to_wire()
                        })?;
                        Some(ProtocolCheckSite {
                            protocol: protocol.name.clone(),
                            clause: control.name.clone(),
                            region: obligation.span,
                        })
                    })
                    .collect::<Vec<_>>(),
            )
        })
        .flatten()
        .collect()
}

/// A checked package emitted as `filament.checked-package/v2` bytes, with the
/// sources another party needs to import or replay it.
#[derive(Clone, Debug)]
pub struct EmittedUnit {
    emission: pkg::Emission,
    sources: Vec<Source>,
    evidence: filament_contract_model::CheckedPackageEvidence,
    static_subject: Result<StaticSubject, SubjectUnavailable>,
    build_provenance: BuildProvenance,
    temporal_binding_rows: pkg::TemporalBindingRows,
}

impl EmittedUnit {
    /// The v2 wire bytes for the compiled package.
    pub fn package(&self) -> &pkg::EmittedPackage {
        self.emission.package()
    }

    /// The same final producer emission as the package bytes, retaining its
    /// opaque identity rows for the required checked-handoff carrier.
    pub fn emission(&self) -> &pkg::Emission {
        &self.emission
    }

    /// The source provision: the unit's source and every resolved library's,
    /// each by its caller-named reference ([`Source::reference`]).
    pub fn sources(&self) -> &[Source] {
        &self.sources
    }

    /// The evidence Contract IR's reader needs to read [`Self::package`]'s
    /// bytes back.
    pub fn evidence(&self) -> &filament_contract_model::CheckedPackageEvidence {
        &self.evidence
    }

    /// The static subject of the checked unit that produced these bytes.
    pub fn static_subject(&self) -> Result<&StaticSubject, &SubjectUnavailable> {
        self.static_subject.as_ref()
    }

    /// The compile limits and check-stage usage that produced this unit.
    pub fn build_provenance(&self) -> BuildProvenance {
        self.build_provenance
    }

    /// The `temporal_bindings` rows the package wrote, keyed by the checked
    /// graph's clause identity (FR-522 "Authentication").
    pub fn temporal_binding_rows(&self) -> &pkg::TemporalBindingRows {
        &self.temporal_binding_rows
    }
}

/// S1 and S2: read `request`'s bytes into syntax (FR-278). Refuses
/// `invalid_syntax` for a source the parser recovered from, and with S2's
/// own refusal for a unit no form represents.
#[implements("NFR-141-AC-10")]
pub fn parse(
    request: &ParseRequest<'_>,
    limits: SourceLimits,
    cancel: &Cancel,
) -> Result<Staged<ParsedUnitSource>, FrontEndFailure> {
    parse_operation(
        request,
        &HeldExtensions::default(),
        limits,
        cancel,
        None,
        false,
    )
}

/// S1 and S2 using a caller-owned parser context reused by the process entry.
#[implements("NFR-141-AC-10")]
pub fn parse_with_context(
    request: &ParseRequest<'_>,
    limits: SourceLimits,
    cancel: &Cancel,
    context: &fsl_cst::ParserContext,
) -> Result<Staged<ParsedUnitSource>, FrontEndFailure> {
    parse_operation(
        request,
        &HeldExtensions::default(),
        limits,
        cancel,
        Some(context),
        false,
    )
}

/// S1 and S2 for a unit that selects the extensions `held` (FR-354): each
/// held leading keyword begins a declaration form at the first token of a
/// top-level declaration, and S2 builds the form as the `Extension` variant.
/// The held definitions stay with the parsed unit, and S3 reads them.
#[implements("NFR-141-AC-10")]
pub fn parse_with_extensions(
    request: &ParseRequest<'_>,
    held: &HeldExtensions,
    limits: SourceLimits,
    cancel: &Cancel,
) -> Result<Staged<ParsedUnitSource>, FrontEndFailure> {
    parse_operation(request, held, limits, cancel, None, false)
}

/// S1 and S2 with held extensions and a caller-owned parser context.
#[implements("NFR-141-AC-10")]
pub fn parse_with_extensions_context(
    request: &ParseRequest<'_>,
    held: &HeldExtensions,
    limits: SourceLimits,
    cancel: &Cancel,
    context: &fsl_cst::ParserContext,
) -> Result<Staged<ParsedUnitSource>, FrontEndFailure> {
    parse_operation(request, held, limits, cancel, Some(context), false)
}

/// The names an extension's leading keywords and node kinds must not equal
/// (FSpec FR-467 rule 2): the core grammar's reserved spellings, the leading
/// spellings S2 dispatches on and the checked package's core node kinds. Each
/// comes from the list its stage reads, never a copy.
pub fn core_vocabulary() -> CoreVocabulary {
    CoreVocabulary::new(
        fsl_cst::grammar::base_reserved_spellings()
            .into_iter()
            .chain(fsl_forms::leading_keywords()),
        fsl_semantics::check::NodeTag::ALL.map(fsl_semantics::check::NodeTag::as_str),
    )
}

/// FR-354 "Compile path" steps 1 to 3: select the unit's extensions from its
/// header profiles against the catalog `catalog` supplies, hold them, and
/// parse the unit with their productions. A unit that selects no extension
/// parses exactly as [`parse`] does.
pub fn parse_selecting_extensions(
    request: &ParseRequest<'_>,
    catalog: ProfileCatalogInput<'_>,
    limits: SourceLimits,
    cancel: &Cancel,
) -> Result<Staged<ParsedUnitSource>, FrontEndFailure> {
    let context = fsl_cst::ParserContext::new();
    parse_selecting_extensions_context(request, catalog, limits, cancel, &context)
}

/// FR-354 compile path using the caller-owned parser context.
#[implements("NFR-141-AC-10")]
pub fn parse_selecting_extensions_context(
    request: &ParseRequest<'_>,
    catalog: ProfileCatalogInput<'_>,
    limits: SourceLimits,
    cancel: &Cancel,
    context: &fsl_cst::ParserContext,
) -> Result<Staged<ParsedUnitSource>, FrontEndFailure> {
    let source_len =
        |identity: &SourceIdentity| (identity == request.source).then_some(request.bytes.len());
    let held = stage(cancel, &source_len, |work| {
        select_extensions(request, catalog, limits, cancel, context, &mut work.s1)
    })?;
    parse_with_extensions_context(request, &held.into_value(), limits, cancel, context)
}

/// FR-354 "Compile path" steps 1 and 2 for one source: read its header
/// without any extension production, resolve each header profile the
/// catalog holds as an `Extension` definition (the E3 classification), and
/// hold the selected definitions against the core vocabulary. The header
/// parse is charged to `s1`.
#[implements("NFR-141-AC-10")]
fn select_extensions(
    request: &ParseRequest<'_>,
    catalog: ProfileCatalogInput<'_>,
    limits: SourceLimits,
    cancel: &Cancel,
    context: &fsl_cst::ParserContext,
    s1: &mut u64,
) -> Result<HeldExtensions, Box<CompileRefusal>> {
    let header = charged(cancel, s1, || {
        fsl_cst::parse_with_cancel(
            context,
            request.source.clone(),
            request.path,
            request.bytes,
            limits,
            cancel,
        )
    })
    .map_err(|diagnostic| Box::new(CompileRefusal::Source(diagnostic)))?;
    let held_by_catalog = |identity: &str| held_extension_of(catalog, identity);
    let mut selections: Vec<filament_semantic_value::selection::DefinitionRef> = Vec::new();
    let mut profile_refusals = Vec::new();
    for profile in &header.selections().profiles {
        match resolve_profiles(std::slice::from_ref(profile), &held_by_catalog) {
            Ok(found) => {
                for selection in found {
                    if !selections.contains(&selection) {
                        selections.push(selection);
                    }
                }
            }
            Err(mut refusals) => profile_refusals.append(&mut refusals),
        }
    }
    if !profile_refusals.is_empty() {
        let span = profile_refusals[0].identity_span;
        return Err(Box::new(CompileRefusal::Profile {
            refusals: profile_refusals,
            region: region(header.source().reference(), span),
        }));
    }
    // Step 2, against the core vocabulary.
    catalog
        .catalog
        .hold_extensions(&selections, &core_vocabulary())
        .map_err(|refusal| Box::new(CompileRefusal::Extension(refusal)))
}

/// The exact definition of `identity` when the catalog holds it as an
/// `Extension` (FR-110 "Extension selection").
fn held_extension_of(
    catalog: ProfileCatalogInput<'_>,
    identity: &str,
) -> Option<filament_semantic_value::selection::DefinitionRef> {
    catalog
        .catalog
        .definition(identity)
        .filter(|definition| definition.is_extension())
        .map(|definition| definition.exact().clone())
}

/// The productions S1 recognises for the extensions `held`: each production's
/// leading keyword and its clause names in source order.
pub fn extension_forms(held: &HeldExtensions) -> fsl_cst::ExtensionForms {
    fsl_cst::ExtensionForms::new(held.iter().flat_map(|extension| {
        extension.productions().iter().map(|production| {
            fsl_cst::ExtensionProduction::new(
                production.keyword.clone(),
                production.clauses.iter().map(|clause| clause.name.clone()),
            )
        })
    }))
}

/// S1 and S2 for the compiler's continuation path: an attributable protocol
/// refusal stays in the parsed value so clean protocols can continue.
pub(crate) fn parse_for_continuation(
    request: &ParseRequest<'_>,
    limits: SourceLimits,
    cancel: &Cancel,
) -> Result<Staged<ParsedUnitSource>, FrontEndFailure> {
    parse_operation(
        request,
        &HeldExtensions::default(),
        limits,
        cancel,
        None,
        true,
    )
}

fn parse_operation(
    request: &ParseRequest<'_>,
    held: &HeldExtensions,
    limits: SourceLimits,
    cancel: &Cancel,
    context: Option<&fsl_cst::ParserContext>,
    continue_protocol_refusals: bool,
) -> Result<Staged<ParsedUnitSource>, FrontEndFailure> {
    let source_len =
        |identity: &SourceIdentity| (identity == request.source).then_some(request.bytes.len());
    stage(cancel, &source_len, |work| {
        let parsed = charged(cancel, &mut work.s1, || {
            parse_unit(
                request.source.clone(),
                request.path,
                request.bytes,
                held,
                limits,
                cancel,
                context,
            )
        });
        let parsed = match parsed {
            Ok(parsed) => parsed,
            Err(mut error) => {
                if let Some(report) = &mut error.parsed {
                    report.work_units = work.s1;
                }
                return Err(error);
            }
        };
        if !continue_protocol_refusals
            && parsed.protocol_results.iter().any(|result| {
                matches!(
                    result,
                    super::ProtocolResult::Refused { .. }
                        | super::ProtocolResult::Incomplete { .. }
                )
            })
        {
            let refusal = source_diagnostics_refusal(parsed.syntax.diagnostics())
                .or_else(|| {
                    parsed.protocol_forms_refusal.clone().map(|failure| {
                        Box::new(CompileRefusal::Forms {
                            region: failure
                                .span
                                .and_then(|span| region(parsed.source().reference(), span)),
                            failure,
                        })
                    })
                })
                .ok_or_else(|| {
                    Box::new(CompileRefusal::Check {
                        refusals: Vec::new(),
                        region: None,
                    })
                })?;
            return Err(StageError::with_protocol_results(
                refusal,
                parsed.protocol_results.clone(),
            ));
        }
        Ok(parsed)
    })
}

/// I1: admit each domain package `parsed`'s `model` declarations select,
/// from `packages`, the supplied documents by package identity
/// (FR-056, FR-278). Refuses at the first `model` declaration that does not
/// admit.
pub fn select(
    parsed: &ParsedUnitSource,
    packages: &fsl_semantics::model::intake::PackageInput,
    limits: ModelNormalizationLimits,
    cancel: &Cancel,
) -> Result<Staged<AdmittedModels>, FrontEndFailure> {
    stage(cancel, &|_| None, |work| {
        let models = charged(cancel, &mut work.i1, || {
            select_models(parsed, packages, limits, cancel)
        })?;
        Ok::<_, Box<CompileRefusal>>(AdmittedModels {
            models,
            packages: packages.clone(),
        })
    })
}

/// I1 for an admitted source-unit list: admit every unit's model selections
/// together against `packages`, preserving all aliases and normalizing the
/// aggregate once. `source_limits` bounds model clause parsing after
/// admission; callers compose units only after choosing the limits for that
/// aggregate operation.
pub fn select_units(
    admitted: &AdmittedUnitList,
    packages: &fsl_semantics::model::intake::PackageInput,
    limits: ModelNormalizationLimits,
    source_limits: SourceLimits,
    cancel: &Cancel,
) -> Result<Staged<AdmittedModels>, FrontEndFailure> {
    let source_len = |identity: &SourceIdentity| {
        admitted
            .units()
            .iter()
            .find(|unit| unit.source().identity() == identity)
            .map(|unit| unit.source().text().len())
    };
    stage(cancel, &source_len, |work| {
        let selections: Vec<_> = admitted
            .units()
            .iter()
            .map(|unit| unit.unit().selections().models.as_slice())
            .collect();
        let models = charged(cancel, &mut work.i1, || {
            admit_units_with_cancel(&selections, packages, limits, cancel).map_err(|refusal| {
                let source = admitted
                    .units()
                    .iter()
                    .find(|unit| {
                        unit.unit().selections().models.iter().any(|selection| {
                            selection.alias == refusal.alias
                                && selection.identity == refusal.identity
                                && selection.span == refusal.span
                        })
                    })
                    .map(|unit| unit.source().reference());
                Box::new(CompileRefusal::Intake {
                    region: source.and_then(|source| region(source, refusal.span)),
                    refusal,
                })
            })
        })?;
        let models = parse_type_invariants(
            parse_operation_clauses(models, source_limits)?,
            source_limits,
        )?;
        Ok::<_, Box<CompileRefusal>>(AdmittedModels {
            models,
            packages: packages.clone(),
        })
    })
}

/// S3 and S4: check and link `parsed` against `models` and the dependency
/// input (ADR-015 D-1, FR-099, FR-278). The S4 source resolution compiles
/// each library the unit's `import`s reach, against the same package input,
/// dependency input and `limits`.
pub fn check(
    parsed: &ParsedUnitSource,
    package_name: String,
    models: &AdmittedModels,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    check_with_refinement_internals(
        parsed,
        package_name,
        SourceInputs {
            refinement_internals: None,
            temporal_selections: &[],
            clocks: None,
            check_mode: None,
            integer_division: None,
        },
        models,
        dependencies,
        limits,
        cancel,
    )
}

/// Check one unit under the caller's admitted integer-division law (FR-767).
/// The selection applies to this unit; libraries retain their own header laws.
pub fn check_with_integer_division(
    parsed: &ParsedUnitSource,
    package_name: String,
    models: &AdmittedModels,
    dependencies: &DependencyInput,
    selection: &crate::AdmittedIntegerDivision,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    check_with_context_and_temporal_selections(
        parsed,
        package_name,
        &BTreeMap::new(),
        None,
        &[],
        None,
        Some(*selection),
        None,
        None,
        None,
        models,
        dependencies,
        limits,
        cancel,
        false,
    )
}

/// Check every admitted program unit under one caller-supplied law (FR-767).
pub fn check_units_with_integer_division(
    admitted: &AdmittedUnitList,
    package_name: String,
    models: &AdmittedModels,
    dependencies: &DependencyInput,
    selection: &crate::AdmittedIntegerDivision,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<Staged<Vec<CheckedUnit>>, FrontEndFailure> {
    check_units_with_options(
        admitted,
        package_name,
        models,
        dependencies,
        UnitCheckOptions {
            integer_division: Some(*selection),
            ..UnitCheckOptions::default()
        },
        limits,
        cancel,
    )
}

/// S3 and S4 with the caller's exact profile-definition registry. Profile
/// closures are resolved before package admission and remain attached to both
/// successful checked units and check refusals. The closure result is
/// independent of protocol use-site-kind admission.
pub fn check_with_profile_catalog(
    parsed: &ParsedUnitSource,
    package_name: String,
    models: &AdmittedModels,
    dependencies: &DependencyInput,
    profile_catalog: ProfileCatalogInput<'_>,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<Staged<CheckedUnit>, ProfileCheckFailure> {
    check_with_profile_catalog_and_inputs(
        parsed,
        ProfileCheckInputs {
            package_name,
            source: SourceInputs::default(),
            models,
            dependencies,
            profile_catalog,
            limits,
        },
        cancel,
    )
}

/// S3 and S4 with the caller's exact profile-definition registry and
/// per-source refinement and clock inputs.
#[allow(
    clippy::too_many_arguments,
    reason = "mirrors the existing wide signature; a parameter struct is a separate refactor"
)]
#[implements("FR-508-AC-1")]
pub fn check_with_profile_catalog_and_inputs(
    parsed: &ParsedUnitSource,
    inputs: ProfileCheckInputs<'_>,
    cancel: &Cancel,
) -> Result<Staged<CheckedUnit>, ProfileCheckFailure> {
    let ProfileCheckInputs {
        package_name,
        source,
        models,
        dependencies,
        profile_catalog,
        limits,
    } = inputs;
    let profile_uses = resolve_protocol_profile_uses(parsed, profile_catalog);
    if profile_uses.iter().any(|profile_use| {
        !matches!(
            profile_use.closure,
            super::ProfileClosureStatus::Complete(_)
        )
    }) {
        return Err(ProfileCheckFailure::Closure { profile_uses });
    }

    let checked = check_with_context_and_temporal_selections(
        parsed,
        package_name,
        &BTreeMap::new(),
        source.refinement_internals,
        source.temporal_selections,
        source.clocks,
        None,
        Some(profile_catalog),
        None,
        None,
        models,
        dependencies,
        limits,
        cancel,
        false,
    );
    match checked {
        Ok(staged) => {
            let work = staged.work();
            let mut checked = staged.into_value();
            checked.profile_uses = profile_uses;
            Ok(Staged::new(checked).with_work(work))
        }
        Err(failure) => Err(ProfileCheckFailure::Check {
            failure: Box::new(failure),
            profile_uses,
        }),
    }
}

fn resolve_protocol_profile_uses(
    parsed: &ParsedUnitSource,
    input: ProfileCatalogInput<'_>,
) -> Vec<super::ProfileUseResult> {
    let selections = &parsed.unit().selections().profiles;
    parsed
        .unit()
        .forms()
        .iter()
        .filter_map(|form| {
            let fsl_forms::DeclarationForm::Protocol(protocol) = form.form() else {
                return None;
            };
            let using = &protocol.using;
            let selection = selections
                .iter()
                .find(|selection| selection.selection.alias == using.alias);
            let selected = selection.map(|selection| selection.selection.identity.clone());
            let (closure, admission) = match selected.as_deref() {
                None => (
                    super::ProfileClosureStatus::NotSelected,
                    super::ProfileUseAdmission::MissingSelection,
                ),
                Some(identity) => {
                    let closure =
                        fsl_semantics::library::profile_closure::resolve_registered_profile(
                            identity,
                            input.catalog,
                            input.limits,
                        );
                    let admission = match &closure {
                        Ok(closure)
                            if closure.role()
                                == fsl_semantics::library::bundle::DefinitionRole::Protocol
                                && fsl_semantics::library::profile_closure::profile_identity_kind(
                                    identity,
                                ) == fsl_semantics::library::profile_closure::ProfileIdentityKind::FiniteGlobalProtocol =>
                        {
                            super::ProfileUseAdmission::Admitted
                        }
                        Ok(_) => super::ProfileUseAdmission::WrongProfileKind,
                        Err(_) => super::ProfileUseAdmission::ClosureRefused,
                    };
                    let closure = match closure {
                        Ok(closure) => super::ProfileClosureStatus::Complete(closure),
                        Err(refusal) => super::ProfileClosureStatus::Refused(refusal),
                    };
                    (closure, admission)
                }
            };
            Some(super::ProfileUseResult {
                source: parsed.source().reference().clone(),
                protocol: protocol.name.name.clone(),
                alias: using.alias.clone(),
                selected,
                required_kind: super::ProfileUseKind::Protocol,
                region: using.span,
                closure,
                admission,
            })
        })
        .collect()
}

/// S3 and S4: assemble an admitted source-unit list as one package and
/// return one source-bound checked unit per canonical source. Every returned
/// unit shares the same checked package; its report and `source()` are bound
/// to its own parse. Imports are resolved over the combined list.
pub fn check_units(
    admitted: &AdmittedUnitList,
    package_name: String,
    models: &AdmittedModels,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<Staged<Vec<CheckedUnit>>, FrontEndFailure> {
    check_units_with_options(
        admitted,
        package_name,
        models,
        dependencies,
        UnitCheckOptions::default(),
        limits,
        cancel,
    )
}

/// The per-source inputs of a check beside the unit itself: the request's
/// unchecked refinement-internal-list value (FR-147/FR-099), clock selections
/// S3 reads ([`super::RequestClocks::check_selections`]), and optional
/// caller-supplied integer-division law (FR-767).
#[derive(Clone, Debug, Default)]
pub struct SourceInputs<'a> {
    /// The unit's unchecked internal-list value; `None` when absent.
    pub refinement_internals: Option<serde_json::Value>,
    /// The clock selections S3 reads.
    pub temporal_selections: &'a [fsl_package::TemporalClockSelection],
    /// The request's `clocks` member (FR-640), which serves the library
    /// units the check compiles; `None` when the caller selects by locus.
    pub clocks: Option<&'a super::RequestClocks>,
    /// FR-952 "Selecting the mode in a compile request": the mode every
    /// function body is checked under; `None` is `Linked`. Declared clauses
    /// stay under `Linked`.
    pub check_mode: Option<CheckMode>,
    /// The caller-supplied integer-division law (FR-767), when selected.
    pub integer_division: Option<&'a crate::AdmittedIntegerDivision>,
}

/// S3 and S4 over an admitted source-unit list with request inputs carried in
/// [`SourceInputs`].
pub fn check_units_with_refinement_internals(
    admitted: &AdmittedUnitList,
    package_name: String,
    inputs: SourceInputs<'_>,
    models: &AdmittedModels,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<Staged<Vec<CheckedUnit>>, FrontEndFailure> {
    check_units_with_options(
        admitted,
        package_name,
        models,
        dependencies,
        UnitCheckOptions {
            refinement_internals: inputs.refinement_internals.as_ref(),
            temporal_selections: inputs.temporal_selections,
            clocks: inputs.clocks,
            check_mode: inputs.check_mode,
            integer_division: inputs.integer_division.copied(),
            ..UnitCheckOptions::default()
        },
        limits,
        cancel,
    )
}

/// The `replay.input_bytes` allowance left for the packages the closure's
/// libraries emit. Each library package is charged as it is emitted, so a
/// closure that exceeds the bound stops at the library that crosses it and
/// compiles no later library or the importing unit.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ExternalPackageBytes {
    /// The bytes the request already holds against the bound.
    pub(crate) spent: u128,
    /// The configured `replay.input_bytes`.
    pub(crate) bound: u64,
}

#[derive(Clone, Copy, Default)]
pub(crate) struct UnitCheckOptions<'a> {
    /// The allowance for the libraries' emitted packages, or `None` for a
    /// caller that charges them itself afterwards.
    pub(crate) external_package_bytes: Option<ExternalPackageBytes>,
    pub(crate) integer_division: Option<crate::AdmittedIntegerDivision>,
    pub(crate) temporal_selections: &'a [fsl_package::TemporalClockSelection],
    pub(crate) clocks: Option<&'a super::RequestClocks>,
    pub(crate) continue_protocol_refusals: bool,
    pub(crate) refinement_internals: Option<&'a serde_json::Value>,
    /// FR-098-AC-34: the mode every function body is checked under; `None`
    /// is `Linked`. A replay passes the mode its proving package records.
    pub(crate) check_mode: Option<CheckMode>,
    /// FR-098-AC-34: each named function body's recorded mode, which the
    /// recompile of the root unit checks that body under.
    pub(crate) function_modes: Option<&'a BTreeMap<String, CheckMode>>,
    pub(crate) extension_catalog: Option<ProfileCatalogInput<'a>>,
}

pub(crate) fn check_units_with_options(
    admitted: &AdmittedUnitList,
    package_name: String,
    models: &AdmittedModels,
    dependencies: &DependencyInput,
    options: UnitCheckOptions<'_>,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<Staged<Vec<CheckedUnit>>, FrontEndFailure> {
    let source_len = |identity: &SourceIdentity| {
        admitted
            .units()
            .iter()
            .find(|unit| unit.source().identity() == identity)
            .map(|unit| unit.source().text().len())
            .or_else(|| {
                dependencies
                    .library_units
                    .values()
                    .flatten()
                    .find(|library| &library.source == identity)
                    .map(|library| library.bytes.len())
            })
    };
    stage(cancel, &source_len, |work| {
        for unit in admitted.units() {
            dependencies
                .check_unit_owner(unit.source().identity())
                .map_err(|refusal| Box::new(CompileRefusal::DependencyInput(refusal)))?;
        }
        let first = admitted
            .units()
            .first()
            .expect("an AdmittedUnitList is non-empty");
        let mut resolution = Resolution {
            dependencies,
            packages: &models.packages,
            continuation_source: first.source().reference().clone(),
            limits,
            cancel,
            temporal_selections: options.temporal_selections,
            clocks: options.clocks,
            integer_division: options.integer_division,
            check_mode: options.check_mode.unwrap_or(CheckMode::Linked),
            function_modes: options.function_modes,
            extension_catalog: options.extension_catalog,
            external_package_bytes: options.external_package_bytes,
            active: Vec::new(),
            compiled: BTreeMap::new(),
            import_edges: 0,
            source_bytes: 0,
            admitted: AdmittedPackages::default(),
            work: StageWork::default(),
        };
        let package = resolution.check_unit_list(
            admitted,
            package_name,
            models.models.clone(),
            options.refinement_internals.cloned(),
        )?;
        resolution.check_unimported_refinement_values()?;
        let package = Arc::new(package);
        let sources: Vec<_> = admitted
            .units()
            .iter()
            .map(|unit| unit.source().clone())
            .collect();
        let unit_library_data: Vec<_> = admitted
            .units()
            .iter()
            .map(|unit| resolved_libraries_for_unit(unit, &resolution.compiled))
            .collect();
        let mut library_packages = BTreeMap::new();
        let mut library_names = Vec::with_capacity(resolution.compiled.len());
        let mut libraries = Vec::new();
        for (name, library) in resolution.compiled {
            library_packages.insert(name.clone(), library.emitted.clone());
            library_names.push(name);
            libraries.extend(library.sources.iter().cloned());
        }
        let library_admissions = Arc::new(resolution.admitted);
        let mut checked_units = Vec::with_capacity(sources.len());
        for ((parsed, source), (resolved_libraries, subject_libraries)) in admitted
            .units()
            .iter()
            .zip(sources.iter().cloned())
            .zip(unit_library_data)
        {
            let (protocol_results, protocol_failure) =
                protocol_check_outcome(parsed, package.graph());
            if !options.continue_protocol_refusals {
                if let Some(refusal) = protocol_failure.as_ref() {
                    return Err(StageError::with_protocol_results(
                        Box::new(refusal.to_refusal()),
                        protocol_results,
                    ));
                }
            }
            let has_protocol_refusal = protocol_failure.is_some()
                || protocol_results.iter().any(|result| {
                    matches!(
                        result,
                        super::ProtocolResult::Refused { .. }
                            | super::ProtocolResult::Incomplete { .. }
                    )
                });
            let static_subject =
                if has_protocol_refusal || !package.graph().unit_refusals().is_empty() {
                    Err(SubjectUnavailable::RefusedCheck)
                } else {
                    StaticSubject::from_check(StaticSubjectInput {
                        source: parsed.source(),
                        libraries: &subject_libraries,
                        edition: parsed.unit().edition(),
                        selected_profiles: &parsed.unit().selections().profiles,
                        model_selections: &parsed.unit().selections().models,
                        forms: parsed.unit().forms(),
                        selected_models: &models.models,
                        package_input: &models.packages,
                        resolved_libraries: &resolved_libraries,
                        graph: package.graph(),
                    })
                };
            let build_provenance = BuildProvenance {
                limits,
                usage: resolution.work,
            };
            let type_report = type_report(package.graph(), source.reference());
            let protocol_check_sites = protocol_check_sites(parsed, package.graph(), &type_report);
            checked_units.push(CheckedUnit {
                package: Arc::clone(&package),
                type_report,
                protocol_check_sites,
                source,
                sources: sources.clone(),
                libraries: libraries.clone(),
                library_names: library_names.clone(),
                library_packages: Arc::new(library_packages.clone()),
                library_admissions: Arc::clone(&library_admissions),
                protocol_results,
                profile_uses: Vec::new(),
                protocol_failure,
                static_subject,
                build_provenance,
            });
        }
        *work = resolution.work;
        Ok(checked_units)
    })
}

/// S3 and S4 with the unit's unchecked internal-list value and each
/// dependency library's own value carried to its source owner (FR-147/FR-099), and the
/// request's clock selections ([`SourceInputs`]).
pub fn check_with_refinement_internals(
    parsed: &ParsedUnitSource,
    package_name: String,
    inputs: SourceInputs<'_>,
    models: &AdmittedModels,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    check_with_refinement_internals_and_integer_division(
        parsed,
        package_name,
        inputs,
        models,
        dependencies,
        None,
        limits,
        cancel,
    )
}

/// Check one unit with the caller's integer-division law and the ordinary
/// refinement and clock inputs. Imported libraries keep their own headers.
#[allow(
    clippy::too_many_arguments,
    reason = "one source's authored inputs, caller-selected division law, and stage context"
)]
pub fn check_with_refinement_internals_and_integer_division(
    parsed: &ParsedUnitSource,
    package_name: String,
    inputs: SourceInputs<'_>,
    models: &AdmittedModels,
    dependencies: &DependencyInput,
    integer_division: Option<crate::AdmittedIntegerDivision>,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    check_with_context_and_temporal_selections(
        parsed,
        package_name,
        &super::StateClauseExecutionPoints::new(),
        inputs.refinement_internals,
        inputs.temporal_selections,
        inputs.clocks,
        integer_division,
        None,
        None,
        None,
        models,
        dependencies,
        limits,
        cancel,
        false,
    )
}

/// Check one unit while honoring the recorded check mode for named function
/// bodies (FR-098-AC-34).
#[allow(
    clippy::too_many_arguments,
    reason = "one source's check inputs plus its per-function mode record"
)]
pub(crate) fn check_with_refinement_internals_and_function_modes(
    parsed: &ParsedUnitSource,
    package_name: String,
    inputs: SourceInputs<'_>,
    models: &AdmittedModels,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    cancel: &Cancel,
    function_modes: Option<&BTreeMap<String, CheckMode>>,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    check_with_context_and_temporal_selections(
        parsed,
        package_name,
        &BTreeMap::new(),
        inputs.refinement_internals,
        inputs.temporal_selections,
        inputs.clocks,
        inputs.integer_division.copied(),
        None,
        function_modes,
        None,
        models,
        dependencies,
        limits,
        cancel,
        false,
    )
}

/// S3 and S4 with accepted execution points keyed by exact authored state
/// clause name (FR-104-AC-15). The map applies only to `parsed`, never to
/// independently compiled libraries.
pub fn check_with_execution_points(
    parsed: &ParsedUnitSource,
    package_name: String,
    execution_points: &super::StateClauseExecutionPoints,
    models: &AdmittedModels,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    check_with_temporal_selections_and_execution_points(
        parsed,
        package_name,
        execution_points,
        &[],
        models,
        dependencies,
        limits,
        cancel,
    )
}

/// S3 and S4 with both the accepted execution points and unchecked
/// refinement-internal-list value carried to the unit owner (FR-147/FR-099).
#[allow(
    clippy::too_many_arguments,
    reason = "check inputs plus refinement internals"
)]
pub fn check_with_execution_points_and_refinement_internals(
    parsed: &ParsedUnitSource,
    package_name: String,
    execution_points: &super::StateClauseExecutionPoints,
    refinement_internals: Option<serde_json::Value>,
    models: &AdmittedModels,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    check_with_context_and_temporal_selections(
        parsed,
        package_name,
        execution_points,
        refinement_internals,
        &[],
        None,
        None,
        None,
        None,
        None,
        models,
        dependencies,
        limits,
        cancel,
        false,
    )
}

/// S3 and S4 with explicit clock selections for configured temporal clauses.
/// Selections are partitioned by exact source reference before package emission.
#[allow(
    clippy::too_many_arguments,
    reason = "check inputs plus explicit selections"
)]
pub fn check_with_temporal_selections_and_execution_points(
    parsed: &ParsedUnitSource,
    package_name: String,
    execution_points: &super::StateClauseExecutionPoints,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    models: &AdmittedModels,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    check_with_context_and_temporal_selections(
        parsed,
        package_name,
        execution_points,
        None,
        temporal_selections,
        None,
        None,
        None,
        None,
        None,
        models,
        dependencies,
        limits,
        cancel,
        false,
    )
}

/// S3 and S4 with accepted execution points, refinement internals and the
/// request's clock configurations carried together.
#[allow(clippy::too_many_arguments)]
pub fn check_with_execution_points_and_source_inputs(
    parsed: &ParsedUnitSource,
    package_name: String,
    execution_points: &super::StateClauseExecutionPoints,
    inputs: SourceInputs<'_>,
    models: &AdmittedModels,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    check_with_context_and_temporal_selections(
        parsed,
        package_name,
        execution_points,
        inputs.refinement_internals,
        inputs.temporal_selections,
        inputs.clocks,
        inputs.integer_division.copied(),
        None,
        None,
        inputs.check_mode,
        models,
        dependencies,
        limits,
        cancel,
        false,
    )
}

/// The per-unit inputs of [`check_for_continuation`].
pub(crate) struct ContinuationInputs<'a> {
    /// The package name the unit checks under.
    pub(crate) package_name: String,
    /// Accepted execution points keyed by authored state-clause name.
    pub(crate) execution_points: &'a super::StateClauseExecutionPoints,
    /// Explicit clock selections for configured temporal clauses.
    pub(crate) temporal_selections: &'a [fsl_package::TemporalClockSelection],
    /// The semantic owner's admitted law for this compile's unit.
    pub(crate) integer_division:
        Option<filament_checked::integer_division::AdmittedIntegerDivision>,
    /// Recorded function-body check modes, keyed by authored function name.
    pub(crate) function_modes: Option<&'a BTreeMap<String, CheckMode>>,
}

/// S3 continuation for the compiler: keep an attributable protocol refusal
/// in the checked graph so S4 can still emit clean siblings.
#[implements("FR-503-AC-3")]
#[implements("FR-503-AC-4")]
#[implements("FR-503-AC-5")]
#[implements("FR-503-AC-6")]
pub(crate) fn check_for_continuation(
    parsed: &ParsedUnitSource,
    inputs: ContinuationInputs<'_>,
    models: &AdmittedModels,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    check_with_context_and_temporal_selections(
        parsed,
        inputs.package_name,
        inputs.execution_points,
        None,
        inputs.temporal_selections,
        None,
        inputs.integer_division,
        None,
        inputs.function_modes,
        None,
        models,
        dependencies,
        limits,
        cancel,
        true,
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "check inputs plus temporal selections and refinement internals"
)]
fn check_with_context_and_temporal_selections(
    parsed: &ParsedUnitSource,
    package_name: String,
    execution_points: &super::StateClauseExecutionPoints,
    refinement_internals: Option<serde_json::Value>,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    clocks: Option<&super::RequestClocks>,
    integer_division: Option<filament_checked::integer_division::AdmittedIntegerDivision>,
    extension_catalog: Option<ProfileCatalogInput<'_>>,
    function_modes: Option<&BTreeMap<String, CheckMode>>,
    check_mode: Option<CheckMode>,
    models: &AdmittedModels,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    cancel: &Cancel,
    continue_protocol_refusals: bool,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    // The byte length of the unit's own source and of each supplied library.
    let source_len = |identity: &SourceIdentity| {
        if identity == parsed.source().identity() {
            return Some(parsed.source().text().len());
        }
        dependencies
            .library_units
            .values()
            .flatten()
            .find(|library| &library.source == identity)
            .map(|library| library.bytes.len())
    };
    stage(cancel, &source_len, |work| {
        dependencies
            .check_unit_owner(parsed.source().identity())
            .map_err(|refusal| Box::new(CompileRefusal::DependencyInput(refusal)))?;
        let mut resolution = Resolution {
            dependencies,
            packages: &models.packages,
            continuation_source: parsed.source().reference().clone(),
            limits,
            cancel,
            temporal_selections,
            clocks,
            integer_division,
            extension_catalog,
            external_package_bytes: None,
            check_mode: check_mode.unwrap_or(CheckMode::Linked),
            function_modes,
            active: Vec::new(),
            compiled: BTreeMap::new(),
            import_edges: 0,
            source_bytes: 0,
            admitted: AdmittedPackages::default(),
            work: StageWork::default(),
        };
        let package = match resolution.check_unit(
            parsed,
            package_name.clone(),
            models.models.clone(),
            execution_points.clone(),
            refinement_internals,
        ) {
            Ok(package) => package,
            Err(refusal) => {
                return Err(attach_protocol_results(parsed, refusal, &source_len));
            }
        };
        if let Err(refusal) = resolution.check_unimported_refinement_values() {
            return Err(attach_protocol_results(parsed, refusal, &source_len));
        }
        *work = resolution.work;
        let mut library_packages = BTreeMap::new();
        let mut library_names = Vec::with_capacity(resolution.compiled.len());
        let mut libraries = Vec::new();
        for (name, library) in resolution.compiled {
            library_packages.insert(name.clone(), library.emitted.clone());
            library_names.push(name);
            libraries.extend(library.sources.iter().cloned());
        }
        let (protocol_results, protocol_failure) = protocol_check_outcome(parsed, package.graph());
        if !continue_protocol_refusals {
            if let Some(refusal) = protocol_failure.as_ref() {
                return Err(StageError::with_protocol_results(
                    Box::new(refusal.to_refusal()),
                    protocol_results,
                ));
            }
        }
        let package = Arc::new(package);
        let type_report = type_report(package.graph(), parsed.source().reference());
        let resolved_libraries: Vec<_> = library_names
            .iter()
            .map(|identity| identity.as_str().to_owned())
            .collect();
        let has_protocol_refusal = protocol_failure.is_some()
            || protocol_results.iter().any(|result| {
                matches!(
                    result,
                    super::ProtocolResult::Refused { .. }
                        | super::ProtocolResult::Incomplete { .. }
                )
            });
        let static_subject = if has_protocol_refusal || !package.graph().unit_refusals().is_empty()
        {
            Err(SubjectUnavailable::RefusedCheck)
        } else {
            StaticSubject::from_check(StaticSubjectInput {
                source: parsed.source(),
                libraries: &libraries,
                edition: parsed.unit().edition(),
                selected_profiles: &parsed.unit().selections().profiles,
                model_selections: &parsed.unit().selections().models,
                forms: parsed.unit().forms(),
                selected_models: &models.models,
                package_input: &models.packages,
                resolved_libraries: &resolved_libraries,
                graph: package.graph(),
            })
        };
        let build_provenance = BuildProvenance {
            limits,
            usage: *work,
        };
        let protocol_check_sites = protocol_check_sites(parsed, package.graph(), &type_report);
        let checked = CheckedUnit {
            package,
            source: parsed.source().clone(),
            sources: vec![parsed.source().clone()],
            type_report,
            protocol_check_sites,
            libraries,
            library_names,
            library_packages: Arc::new(library_packages),
            library_admissions: Arc::new(resolution.admitted),
            protocol_results,
            profile_uses: Vec::new(),
            protocol_failure,
            static_subject,
            build_provenance,
        };
        Ok(checked)
    })
}

/// The limits value [`package`] takes (FR-275, FR-277): E4's ceiling on the
/// canonical bytes one emission writes, `emit.output_bytes` (FR-264
/// Behavior 5). This outer configuration states the published default.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct PackageLimits {
    /// Inclusive canonical bytes of one emitted package, set by
    /// `emit.output_bytes`. Defaults to 16777216.
    pub output_bytes: u64,
    /// Cumulative work of one consuming-use metadata producer.
    pub use_location_work_units: u64,
    /// Cumulative logical ownership of its rows and scratch state.
    pub use_location_storage: u64,
}

impl Default for PackageLimits {
    fn default() -> Self {
        Self {
            output_bytes: super::EMIT_OUTPUT_BYTES_DEFAULT,
            use_location_work_units: fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_WORK_UNITS,
            use_location_storage: fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_STORAGE,
        }
    }
}

impl PackageLimits {
    /// These limits with `emit.output_bytes` set to `bound`, including zero.
    #[must_use]
    pub const fn with_output_bytes(mut self, bound: u64) -> Self {
        self.output_bytes = bound;
        self
    }

    /// The emit entries' ceiling for these limits.
    #[must_use]
    pub const fn emit(self) -> fsl_package::EmitLimits {
        fsl_package::EmitLimits::new(self.output_bytes)
            .with_use_location_limits(self.use_location_work_units, self.use_location_storage)
    }
}

/// FR-255: the `emit.output_bytes` setting, mapped through the emit limits.
impl fsl_foundation::SettingLimits for PackageLimits {
    fn bounds(&self) -> Vec<(fsl_foundation::Setting, u64)> {
        self.emit().bounds()
    }

    fn set_bound(&mut self, setting: fsl_foundation::Setting, bound: u64) -> bool {
        let mut emit = self.emit();
        let changed = emit.set_bound(setting, bound);
        self.output_bytes = emit.output_bytes;
        self.use_location_work_units = emit.use_location_work_units;
        self.use_location_storage = emit.use_location_storage;
        changed
    }
}

/// E4: emit `checked` as `filament.checked-package/v2` bytes with its source
/// provision (FR-278). It runs no stage up to S4.
pub fn package(
    checked: &CheckedUnit,
    limits: PackageLimits,
    cancel: &Cancel,
) -> Result<Staged<EmittedUnit>, FrontEndFailure> {
    package_with_temporal_selections(checked, &[], limits, cancel)
}

/// E4 with the explicit clock configuration for each configured temporal
/// declaration, keyed by its checked source and exact locus.
pub fn package_with_temporal_selections(
    checked: &CheckedUnit,
    selections: &[fsl_package::TemporalClockSelection],
    limits: PackageLimits,
    cancel: &Cancel,
) -> Result<Staged<EmittedUnit>, FrontEndFailure> {
    package_with_temporal_selections_impl(
        checked,
        selections,
        limits,
        cancel,
        #[cfg(feature = "test-support")]
        None,
    )
}

/// E4 test-support route using a caller-owned per-emission observer.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn package_with_temporal_selections_and_probe(
    checked: &CheckedUnit,
    selections: &[fsl_package::TemporalClockSelection],
    limits: PackageLimits,
    cancel: &Cancel,
    probe: &mut dyn fsl_package::test_support::EmitProbe,
) -> Result<Staged<EmittedUnit>, FrontEndFailure> {
    package_with_temporal_selections_impl(checked, selections, limits, cancel, Some(probe))
}

fn package_with_temporal_selections_impl(
    checked: &CheckedUnit,
    selections: &[fsl_package::TemporalClockSelection],
    limits: PackageLimits,
    cancel: &Cancel,
    #[cfg(feature = "test-support")] probe: Option<&mut dyn fsl_package::test_support::EmitProbe>,
) -> Result<Staged<EmittedUnit>, FrontEndFailure> {
    stage(
        cancel,
        &|_| None,
        |work| -> Result<EmittedUnit, StageError> {
            for selection in selections {
                let source_is_compiled = checked
                    .sources
                    .iter()
                    .any(|source| selection.source == *source.reference())
                    || checked
                        .libraries
                        .iter()
                        .any(|source| selection.source == *source.reference());
                if !source_is_compiled {
                    return Err(Box::new(CompileRefusal::Emit(
                        fsl_package::EmitRefusal::SurplusTemporalClockSelection {
                            source_ref: selection.source.clone(),
                            span: selection.declaration_span,
                        },
                        None,
                    ))
                    .into());
                }
            }
            let own: Vec<_> = selections
                .iter()
                .filter(|selection| {
                    checked
                        .sources
                        .iter()
                        .any(|source| source.reference() == &selection.source)
                })
                .cloned()
                .collect();
            let protocol_emission = charged(cancel, &mut work.e4, || {
                // E4 is an explicit independent request: it supplies its own
                // owner under the caller's limits and cancellation, borrows the
                // paid source captures, and pays its own traversal.
                let mut owner = pkg::UseEmissionBudget::new(limits.emit(), cancel);
                let mut operation = checked.package.source_emission_operation(&mut owner)?;
                #[cfg(feature = "test-support")]
                if let Some(probe) = probe {
                    return operation.emit_protocol_results_with_probe(
                        &own,
                        cancel,
                        limits.emit(),
                        probe,
                    );
                }
                operation.emit_protocol_results(&own, cancel, limits.emit())
            })
            .map_err(emit_refusal)?;
            let results = merge_emission_results(
                &checked.protocol_results,
                lifecycle_emission_results(&protocol_emission, &checked.source),
            );
            let emission = match protocol_emission.aggregate() {
                fsl_package::ProtocolEmissionAggregate::Emitted => {
                    if checked.protocol_failure.is_some()
                        || results
                            .iter()
                            .any(|result| matches!(result, super::ProtocolResult::Refused { .. }))
                    {
                        let refusal = checked.protocol_failure.as_ref().map_or_else(
                            || {
                                Box::new(CompileRefusal::Check {
                                    refusals: Vec::new(),
                                    region: None,
                                })
                            },
                            |failure| Box::new(failure.to_refusal()),
                        );
                        return Err(StageError::with_protocol_results(refusal, results));
                    }
                    protocol_emission.emission().ok_or_else(|| {
                        Box::new(CompileRefusal::Emit(
                            fsl_package::EmitRefusal::NothingToEmit {
                                omitted: Vec::new(),
                            },
                            None,
                        ))
                    })?
                }
                fsl_package::ProtocolEmissionAggregate::Refused { primary } => {
                    let refusal = checked.protocol_failure.as_ref().map_or_else(
                        || {
                            Box::new(CompileRefusal::Check {
                                refusals: vec![primary.clone()],
                                region: None,
                            })
                        },
                        |failure| Box::new(failure.to_refusal()),
                    );
                    return Err(StageError::with_protocol_results(refusal, results));
                }
                fsl_package::ProtocolEmissionAggregate::Incomplete { primary } => {
                    let limit =
                        LimitExceeded::new(primary.kind.setting(), primary.limit, primary.actual)
                            .at(primary.region.clone().map(Locus::Region));
                    return Err(StageError::with_protocol_results(
                        Box::new(CompileRefusal::Limit(limit)),
                        results,
                    ));
                }
            };
            let sources = checked
                .sources
                .iter()
                .chain(&checked.libraries)
                .cloned()
                .collect();
            Ok(EmittedUnit {
                emission: emission.clone(),
                sources,
                evidence: emission.evidence().clone(),
                static_subject: checked.static_subject.clone(),
                build_provenance: checked.build_provenance,
                temporal_binding_rows: emission.temporal_binding_rows().clone(),
            })
        },
    )
}

fn merge_emission_results(
    checked: &[super::ProtocolResult],
    emitted: Vec<super::ProtocolResult>,
) -> Vec<super::ProtocolResult> {
    use super::ProtocolResult;
    let mut results = checked.to_vec();
    for emission in emitted {
        let declaration = match &emission {
            ProtocolResult::Cleared { declaration, .. }
            | ProtocolResult::Emitted { declaration, .. }
            | ProtocolResult::Refused { declaration, .. }
            | ProtocolResult::Incomplete { declaration, .. } => declaration,
        };
        if let Some(existing) = results.iter_mut().find(|existing| match existing {
            ProtocolResult::Cleared {
                declaration: name, ..
            }
            | ProtocolResult::Emitted {
                declaration: name, ..
            }
            | ProtocolResult::Refused {
                declaration: name, ..
            }
            | ProtocolResult::Incomplete {
                declaration: name, ..
            } => name == declaration,
        }) {
            if !matches!(existing, ProtocolResult::Refused { .. }) {
                *existing = emission;
            }
        } else {
            results.push(emission);
        }
    }
    results
}

fn lifecycle_emission_results(
    emission: &fsl_package::ProtocolEmission,
    source: &Source,
) -> Vec<super::ProtocolResult> {
    emission
        .results()
        .iter()
        .map(|result| match result {
            fsl_package::ProtocolEmissionResult::Emitted {
                declaration,
                clause_key,
                nodes,
            } => super::ProtocolResult::Emitted {
                declaration: declaration.clone(),
                clause_key: format!("{clause_key:?}"),
                nodes: nodes.clone(),
            },
            fsl_package::ProtocolEmissionResult::Refused {
                declaration,
                source_index,
                declaration_span,
                refusal,
            } => super::ProtocolResult::Refused {
                declaration: declaration.clone(),
                source_index: *source_index,
                declaration_span: *declaration_span,
                code: refusal.cause.code(),
                cause: refusal
                    .cause
                    .catalog_code()
                    .map(|code| code.cause().to_owned())
                    .unwrap_or_else(|| "unknown-cause".to_owned()),
                locus: region(source.reference(), *declaration_span).map(Locus::Region),
            },
            fsl_package::ProtocolEmissionResult::Incomplete { declaration, limit } => {
                super::ProtocolResult::Incomplete {
                    declaration: declaration.clone(),
                    limit: LimitExceeded::new(limit.kind.setting(), limit.limit, limit.actual)
                        .at(limit.region.clone().map(Locus::Region)),
                }
            }
        })
        .collect()
}

/// S1 then S2 over one unit's bytes: the part of every unit's compile that
/// does not depend on its imports.
#[implements("NFR-141-AC-10")]
fn parse_unit(
    source: SourceIdentity,
    path: &str,
    bytes: &[u8],
    held: &HeldExtensions,
    limits: SourceLimits,
    cancel: &Cancel,
    context: Option<&fsl_cst::ParserContext>,
) -> Result<ParsedUnitSource, StageError> {
    let local_context;
    let context = match context {
        Some(context) => context,
        None => {
            local_context = fsl_cst::ParserContext::new();
            &local_context
        }
    };
    let parsed = match context {
        context if held.is_empty() => {
            context.parse_with_cancel(source, path, bytes, limits, cancel)
        }
        context => context.parse_with_extensions(
            source,
            path,
            bytes,
            limits,
            &extension_forms(held),
            cancel,
        ),
    }
    .map_err(|diagnostic| Box::new(CompileRefusal::Source(diagnostic)))?;
    let raw = parsed.source().reference().clone();
    let (unit, forms_refusals) = match fsl_forms::build_unit_with_protocol_results(&parsed) {
        Ok(built) => built,
        Err(failure) => {
            if !parsed.diagnostics().is_empty() {
                let refusal = source_diagnostics_refusal(parsed.diagnostics())
                    .expect("a non-empty diagnostic slice builds a refusal");
                let diagnostic = &parsed.diagnostics()[0];
                let report = ParseReport::from_parsed(&parsed, 0);
                if let Some(results) =
                    bounded_protocol_results_around_nonprotocol_diagnostic(&parsed, diagnostic)
                {
                    return Err(StageError::with_protocol_results(refusal, results)
                        .with_parsed_report(report));
                }
                return Err(StageError::from(refusal).with_parsed_report(report));
            }
            return Err(Box::new(CompileRefusal::Forms {
                region: failure.span.and_then(|span| region(&raw, span)),
                failure,
            })
            .into());
        }
    };
    let protocol_results = syntax_protocol_results(&parsed, parsed.diagnostics().first())
        .or_else(|| forms_protocol_results(&parsed, &forms_refusals))
        .unwrap_or_default();
    let protocol_forms_refusal = forms_refusals
        .first()
        .map(|failure| failure.refusal.clone());
    Ok(ParsedUnitSource {
        syntax: parsed,
        unit,
        extensions: held.clone(),
        protocol_results,
        protocol_forms_refusal,
    })
}

fn source_diagnostics_refusal(
    diagnostics: &[fsl_cst::CompleteDiagnostic],
) -> Option<Box<CompileRefusal>> {
    match diagnostics {
        [] => None,
        [diagnostic] => Some(Box::new(CompileRefusal::Source(Box::new(
            diagnostic.clone(),
        )))),
        diagnostics => Some(Box::new(CompileRefusal::SourceDiagnostics {
            diagnostics: diagnostics.to_vec(),
        })),
    }
}

/// Clean, brace-bounded protocol declarations on both sides of a
/// non-protocol S1/S2 diagnostic have reached forms independently, even
/// when the unit-level forms builder must refuse the containing source.
/// Header errors, diagnostics inside a protocol, and unbounded EOF failures
/// remain payload-free.
fn bounded_protocol_results_around_nonprotocol_diagnostic(
    parsed: &fsl_cst::ParsedSource,
    diagnostic: &fsl_cst::CompleteDiagnostic,
) -> Option<Vec<super::ProtocolResult>> {
    use fsl_cst::TokenClass;

    let diagnostic_span = diagnostic.byte_span()?;
    if diagnostic_span.start >= parsed.source().text().len() {
        return None;
    }
    let protocols = bounded_protocol_clause_declarations(parsed)?;
    if protocols.is_empty()
        || protocols
            .iter()
            .any(|(_, span)| span.start < diagnostic_span.start && diagnostic_span.start < span.end)
    {
        return None;
    }

    let nonprotocol_declaration_heads = parsed.cst().tokens().iter().any(|token| {
        token.class() == TokenClass::Token
            && token.span().start <= diagnostic_span.start
            && is_nonprotocol_declaration_head(token.spelling())
            && !protocols
                .iter()
                .any(|(_, span)| span.start <= token.span().start && token.span().start < span.end)
    });
    if !nonprotocol_declaration_heads {
        return None;
    }

    Some(
        protocols
            .into_iter()
            .map(|(declaration, _)| super::ProtocolResult::Cleared {
                declaration,
                stage: super::SpineStage::Forms,
            })
            .collect(),
    )
}

/// Return only protocol declarations represented by actual top-level CST
/// nodes. A failed whole-unit parse has no declaration tree, so in that case
/// each declaration-shaped token range is parsed independently and accepted
/// only when the resulting CST contains a top-level `ProtocolClause`.
fn bounded_protocol_clause_declarations(
    parsed: &fsl_cst::ParsedSource,
) -> Option<Vec<(String, fsl_foundation::Span)>> {
    use fsl_cst::Production;

    let source_text = parsed.source().text();
    let cst = parsed.cst();
    let clauses: Vec<_> = cst
        .nodes()
        .iter()
        .filter(|node| node.production() == Production::ProtocolClause)
        .collect();
    if !clauses.is_empty() {
        return clauses
            .into_iter()
            .map(|clause| protocol_clause_declaration(cst, source_text, clause.span()))
            .collect();
    }

    use fsl_cst::TokenClass;
    let tokens: Vec<_> = cst
        .tokens()
        .iter()
        .filter(|token| token.class() == TokenClass::Token)
        .collect();
    let starts: Vec<usize> = (0..tokens.len())
        .filter(|index| is_protocol_declaration_start(&tokens, *index))
        .collect();
    let mut declarations = Vec::with_capacity(starts.len());
    for (ordinal, start) in starts.iter().copied().enumerate() {
        let boundary = starts.get(ordinal + 1).copied().unwrap_or(tokens.len());
        let mut depth = 0_usize;
        let mut declaration_end = None;
        for token in tokens.get(start..boundary)? {
            match token.spelling() {
                b"{" => depth = depth.checked_add(1)?,
                b"}" => {
                    depth = depth.checked_sub(1)?;
                    if depth == 0 {
                        declaration_end = Some(token.span().end);
                        break;
                    }
                }
                _ => {}
            }
        }
        let end = declaration_end?;
        let start_byte = tokens[start].span().start;
        let text = source_text.get(start_byte..end)?;
        let header = "language \"ix:native\" edition \"1-draft\";\n";
        let isolated_text = format!("{header}{text}");
        let parser_context = fsl_cst::ParserContext::new();
        let isolated = fsl_cst::parse_with_cancel(
            &parser_context,
            parsed.source().identity().clone(),
            parsed.source().path(),
            isolated_text.as_bytes(),
            parsed.effective_limits(),
            &Cancel::new(),
        )
        .ok()?;
        if !isolated.is_admissible() {
            return None;
        }
        let clause = isolated
            .cst()
            .nodes()
            .iter()
            .find(|node| node.production() == Production::ProtocolClause)?;
        let name_span = clause.span();
        let declaration_name = protocol_clause_name(
            isolated
                .source()
                .text()
                .get(name_span.start..name_span.end)?,
        )?;
        let declaration = isolated.cst().nodes().iter().find(|node| {
            node.production() == Production::Declaration
                && node.span().start <= name_span.start
                && name_span.end <= node.span().end
        })?;
        let local_start = declaration.span().start.checked_sub(header.len())?;
        let local_end = declaration.span().end.checked_sub(header.len())?;
        declarations.push((
            declaration_name,
            fsl_foundation::Span {
                start: start_byte.checked_add(local_start)?,
                end: start_byte.checked_add(local_end)?,
            },
        ));
    }
    Some(declarations)
}

/// The declared name of the `protocol` clause whose source text is
/// `clause_text`: the identifier after the `protocol` keyword. This reads the
/// clause's own source keyword, the one place that text is matched.
#[ix_trace_rs::string_edge]
fn protocol_clause_name(clause_text: &str) -> Option<String> {
    Some(
        clause_text
            .strip_prefix("protocol")?
            .trim_start()
            .split(|character: char| !character.is_ascii_alphanumeric() && character != '_')
            .next()?
            .to_owned(),
    )
}

fn protocol_clause_declaration(
    cst: &fsl_cst::LosslessCst,
    source_text: &str,
    clause_span: fsl_foundation::Span,
) -> Option<(String, fsl_foundation::Span)> {
    use fsl_cst::Production;
    let declaration = cst.nodes().iter().find(|node| {
        node.production() == Production::Declaration
            && node.span().start <= clause_span.start
            && clause_span.end <= node.span().end
    })?;
    let name = protocol_clause_name(source_text.get(clause_span.start..clause_span.end)?)?;
    Some((name, declaration.span()))
}

fn is_protocol_declaration_start(tokens: &[&fsl_cst::CstToken], index: usize) -> bool {
    use fsl_cst::TokenKind;
    let spelling_is = |offset: usize, spelling: &[u8]| {
        tokens
            .get(index + offset)
            .is_some_and(|token| token.kind() == TokenKind::Grammar && token.spelling() == spelling)
    };
    tokens
        .get(index)
        .is_some_and(|token| token.kind() == TokenKind::Grammar && token.spelling() == b"protocol")
        && tokens
            .get(index + 1)
            .is_some_and(|token| token.kind() == TokenKind::Identifier)
        && spelling_is(2, b"using")
        && tokens
            .get(index + 3)
            .is_some_and(|token| token.kind() == TokenKind::Identifier)
        && spelling_is(4, b"over")
}

fn is_nonprotocol_declaration_head(spelling: &[u8]) -> bool {
    matches!(
        spelling,
        b"dimension"
            | b"unit"
            | b"enum"
            | b"record"
            | b"tuple"
            | b"union"
            | b"type"
            | b"function"
            | b"predicate"
            | b"invariant"
            | b"constraint"
            | b"pre"
            | b"post"
            | b"body"
            | b"bound"
            | b"temporal"
            | b"terminal"
            | b"time"
            | b"urgent"
            | b"taskset"
            | b"schedulable"
            | b"response"
            | b"release"
            | b"random"
            | b"reward"
            | b"delay"
            | b"workload"
            | b"probabilistic"
            | b"possible"
            | b"always"
            | b"unique"
            | b"refinement"
            | b"relation"
            | b"hyper"
            | b"hybrid"
            | b"synthesis"
            | b"verify"
            | b"abstraction"
    )
}

#[implements("FR-503-AC-1")]
fn forms_protocol_results(
    parsed: &fsl_cst::ParsedSource,
    refusals: &[fsl_forms::ProtocolFormsRefusal],
) -> Option<Vec<super::ProtocolResult>> {
    use fsl_cst::Production;
    let clauses: Vec<_> = parsed
        .cst()
        .nodes()
        .iter()
        .filter(|node| node.production() == Production::ProtocolClause)
        .collect();
    if clauses.is_empty() {
        return None;
    }
    clauses
        .into_iter()
        .enumerate()
        .map(|(source_index, node)| {
            let span = node.span();
            let declaration =
                protocol_clause_name(parsed.source().text().get(span.start..span.end)?)?;
            let result = if let Some(failure) = refusals
                .iter()
                .find(|failure| failure.declaration == declaration)
            {
                super::ProtocolResult::Refused {
                    declaration,
                    source_index,
                    declaration_span: failure.declaration_span,
                    code: failure.refusal.catalog_code(),
                    cause: format!("{:?}", failure.refusal.cause),
                    locus: region(parsed.source().reference(), failure.declaration_span)
                        .map(Locus::Region),
                }
            } else {
                super::ProtocolResult::Cleared {
                    declaration,
                    stage: super::SpineStage::Forms,
                }
            };
            Some(result)
        })
        .collect()
}

#[implements("FR-503-AC-4")]
#[implements("FR-503-AC-5")]
#[implements("FR-503-AC-6")]
fn protocol_check_outcome(
    parsed: &ParsedUnitSource,
    graph: &fsl_semantics::CheckedGraph,
) -> (Vec<super::ProtocolResult>, Option<ProtocolFailure>) {
    use fsl_cst::Production;
    let declarations: Vec<_> = parsed
        .syntax
        .cst()
        .nodes()
        .iter()
        .filter(|node| node.production() == Production::ProtocolClause)
        .filter_map(|node| {
            let span = node.span();
            let declaration =
                protocol_clause_name(parsed.source().text().get(span.start..span.end)?)?;
            Some((declaration, span))
        })
        .collect();
    let mut results = Vec::with_capacity(declarations.len());
    let mut first_failure = None;
    for (declaration, declaration_span) in declarations {
        if let Some(existing) = parsed.protocol_results.iter().find(|result| {
            matches!(result, super::ProtocolResult::Refused { declaration: name, .. } if name == &declaration)
        }) {
            results.push(existing.clone());
            if first_failure.is_none() {
                first_failure = protocol_failure_from_parsed(parsed);
            }
            continue;
        }
        if let Some(refused) = graph
            .protocol_refusals()
            .iter()
            .find(|refusal| refusal.declaration == declaration)
        {
            let refusal = refused.refusals.first().cloned();
            if let Some(primary) = refusal.clone() {
                // FR-096 / FR-884: protocol refusals carry the subject span
                // on their typed cause. Keep the protocol declaration span
                // only as a fallback for causes without a located subject.
                let subject_span = match &*primary.cause {
                    CheckCause::ProtocolAnchor(cause) => Some(cause.span()),
                    CheckCause::ProtocolObligation(cause) => Some(cause.span()),
                    CheckCause::Temporal(cause) => Some(cause.span()),
                    CheckCause::StateGraph(cause) => cause.span(),
                    _ => None,
                }
                .unwrap_or(declaration_span);
                let subject_region = region(parsed.source().reference(), subject_span);
                if first_failure.is_none() {
                    first_failure = Some(CompileRefusal::Check {
                        region: subject_region.clone(),
                        refusals: refused.refusals.clone(),
                    });
                }
                if let Some(limit) =
                    refused
                        .refusals
                        .iter()
                        .find_map(|refusal| match refusal.cause.unwrapped() {
                            CheckCause::ResourceExhausted(cause) => Some(
                                LimitExceeded::new(cause.kind.setting(), cause.limit, cause.actual)
                                    .at(region(parsed.source().reference(), declaration_span)
                                        .map(Locus::Region)),
                            ),
                            _ => None,
                        })
                {
                    results.push(super::ProtocolResult::Incomplete { declaration, limit });
                    continue;
                }
                let catalog = primary.cause.catalog_code();
                results.push(super::ProtocolResult::Refused {
                    declaration,
                    source_index: refused.source_index,
                    declaration_span: refused.declaration_span,
                    code: primary.cause.code(),
                    cause: catalog
                        .map(|code| code.cause().to_owned())
                        .unwrap_or_else(|| "unknown-cause".to_owned()),
                    locus: subject_region.map(Locus::Region),
                });
            } else {
                results.push(super::ProtocolResult::Refused {
                    declaration,
                    source_index: refused.source_index,
                    declaration_span: refused.declaration_span,
                    code: Code::RuntimeInvariant,
                    cause: "protocol-refusal-without-cause".to_owned(),
                    locus: None,
                });
            }
        } else {
            results.push(super::ProtocolResult::Cleared {
                declaration,
                stage: super::SpineStage::Check,
            });
        }
    }
    if first_failure.is_none() && !graph.unit_refusals().is_empty() {
        // FR-096: a unit-level refusal is located like any other check
        // refusal, by the span its cause carries or by its `location`. The
        // continuation graph omits the refused clause's own spans, so a
        // refusal the lifecycle re-reported at a call (a dispatch family that
        // did not link, FR-302) keeps the region resolved against the
        // declarations before the graph dropped them; the locator is the
        // fallback.
        let regions = |location: &filament_semantic_value::location::ExpressionLocation| {
            graph.region(location)
        };
        let refusals = graph.unit_refusals().to_vec();
        let mut refusal_regions: Vec<_> = refusals
            .iter()
            .map(|refusal| regions(&refusal.location))
            .collect();
        let region = graph.unit_refusal_region().cloned().or_else(|| {
            refusals.first().and_then(|refusal| match &*refusal.cause {
                CheckCause::LayerEquality {
                    span: Some(span), ..
                } => region(parsed.source().reference(), *span),
                _ => refusal_regions.first().cloned().flatten(),
            })
        });
        if let Some(first_region) = refusal_regions.first_mut() {
            *first_region = region.clone();
        }
        first_failure = Some(if refusals.len() > 1 {
            CompileRefusal::CheckDiagnostics {
                refusals,
                regions: refusal_regions,
            }
        } else {
            CompileRefusal::Check { refusals, region }
        });
    }
    if first_failure.is_none() {
        first_failure = protocol_failure_from_parsed(parsed);
    }
    (results, first_failure.map(ProtocolFailure::from_refusal))
}

fn attach_protocol_results(
    parsed: &ParsedUnitSource,
    refusal: Box<CompileRefusal>,
    source_len: &dyn Fn(&SourceIdentity) -> Option<usize>,
) -> StageError {
    use fsl_cst::Production;
    let limit = limit_of(&refusal, source_len);
    let results = parsed
        .syntax
        .cst()
        .nodes()
        .iter()
        .filter(|node| node.production() == Production::ProtocolClause)
        .filter_map(|node| {
            let declaration_span = node.span();
            let declaration = protocol_clause_name(
                parsed
                    .source()
                    .text()
                    .get(declaration_span.start..declaration_span.end)?,
            )?;
            let existing = parsed.protocol_results.iter().find(|result| match result {
                super::ProtocolResult::Cleared {
                    declaration: name, ..
                }
                | super::ProtocolResult::Emitted {
                    declaration: name, ..
                }
                | super::ProtocolResult::Refused {
                    declaration: name, ..
                }
                | super::ProtocolResult::Incomplete {
                    declaration: name, ..
                } => name == &declaration,
            });
            if let Some(super::ProtocolResult::Refused { .. }) = existing {
                return existing.cloned();
            }
            if let Some(limit) = &limit {
                return Some(super::ProtocolResult::Incomplete {
                    declaration,
                    limit: limit
                        .clone()
                        .at(region(parsed.source().reference(), declaration_span)
                            .map(Locus::Region)),
                });
            }
            Some(super::ProtocolResult::Cleared {
                declaration,
                stage: super::SpineStage::Check,
            })
        })
        .collect::<Vec<_>>();
    if results.is_empty() {
        StageError::from(refusal)
    } else {
        StageError::with_protocol_results(refusal, results)
    }
}

fn protocol_failure_from_parsed(parsed: &ParsedUnitSource) -> Option<CompileRefusal> {
    if !parsed.syntax.diagnostics().is_empty() {
        return source_diagnostics_refusal(parsed.syntax.diagnostics()).map(|refusal| *refusal);
    }
    parsed
        .protocol_forms_refusal
        .clone()
        .map(|failure| CompileRefusal::Forms {
            region: failure
                .span
                .and_then(|span| region(parsed.source().reference(), span)),
            failure,
        })
}

/// The declarations delimited by S1 when one syntax diagnostic belongs to
/// exactly one protocol. Returns `None` for a unit-level error.
#[implements("FR-503-AC-2")]
fn syntax_protocol_results(
    parsed: &fsl_cst::ParsedSource,
    diagnostic: Option<&fsl_cst::CompleteDiagnostic>,
) -> Option<Vec<super::ProtocolResult>> {
    use fsl_cst::Production;
    let diagnostic = diagnostic?;
    let diagnostic_span = diagnostic.byte_span()?;
    let clauses: Vec<_> = parsed
        .cst()
        .nodes()
        .iter()
        .filter(|node| node.production() == Production::ProtocolClause)
        .collect();
    let owner = clauses.iter().position(|node| {
        let span = node.span();
        span.start < diagnostic_span.start && diagnostic_span.start <= span.end
    })?;
    let source_text = parsed.source().text();
    let mut results = Vec::with_capacity(clauses.len());
    for (source_index, node) in clauses.iter().enumerate() {
        let span = node.span();
        let declaration = protocol_clause_name(source_text.get(span.start..span.end)?)?;
        if source_index == owner {
            results.push(super::ProtocolResult::Refused {
                declaration,
                source_index,
                declaration_span: span,
                code: diagnostic.code,
                cause: format!("{:?}", diagnostic.cause),
                locus: region(parsed.source().reference(), span).map(Locus::Region),
            });
        } else {
            results.push(super::ProtocolResult::Cleared {
                declaration,
                stage: super::SpineStage::Forms,
            });
        }
    }
    Some(results)
}

/// I1 over one unit's `model` declarations.
fn select_models(
    parsed: &ParsedUnitSource,
    packages: &fsl_semantics::model::intake::PackageInput,
    limits: ModelNormalizationLimits,
    cancel: &Cancel,
) -> Result<SelectedModels, Box<CompileRefusal>> {
    let raw = parsed.source().reference();
    let models = admit_unit_with_cancel(&parsed.unit.selections().models, packages, limits, cancel)
        .map_err(|refusal| {
            Box::new(CompileRefusal::Intake {
                region: region(raw, refusal.span),
                refusal,
            })
        })?;
    let source_limits = parsed.syntax.effective_limits();
    parse_type_invariants(
        parse_operation_clauses(models, source_limits)?,
        source_limits,
    )
}

/// FR-366: parses the text of each type-level `Invariant` clause of `model`
/// with the unit clause production, and hands the parsed expressions to the
/// assembler on the model. The first clause that does not parse refuses,
/// located at its owner's `TypeDefinition.clauses[k]` member.
fn parse_type_invariants(
    models: SelectedModels,
    limits: SourceLimits,
) -> Result<SelectedModels, Box<CompileRefusal>> {
    let parser_context = fsl_cst::ParserContext::new();
    models
        .with_parsed_type_invariants(|text| parse_clause_text(&parser_context, text, limits))
        .map_err(|failure| {
            Box::new(CompileRefusal::TypeInvariant {
                clause: failure.clause,
                member: failure.member,
                failure: failure.cause,
            })
        })
}

/// FR-103: parses each kept `filament`-language `requires` and `ensures` clause
/// of `model`'s operations with the unit clause production, and hands the
/// parsed expressions to the assembler on the model. The first clause that
/// does not parse refuses, located at the operation's `Operation.pre[k]` or
/// `Operation.post[k]` member.
fn parse_operation_clauses(
    models: SelectedModels,
    limits: SourceLimits,
) -> Result<SelectedModels, Box<CompileRefusal>> {
    let parser_context = fsl_cst::ParserContext::new();
    models
        .with_parsed_operation_clauses(|text| parse_clause_text(&parser_context, text, limits))
        .map_err(|failure| {
            Box::new(CompileRefusal::OperationClause {
                operation: failure.operation,
                member: failure.member,
                failure: failure.cause,
            })
        })
}

/// The compile refusal for an emit refusal; a reached `emit.output_bytes`
/// ceiling is the stage limit outcome (FR-264 Behavior 5).
fn emit_refusal(refusal: fsl_package::EmitRefusal) -> Box<CompileRefusal> {
    Box::new(match refusal {
        fsl_package::EmitRefusal::OutputLimit(limit) => CompileRefusal::Limit(limit),
        fsl_package::EmitRefusal::MissingTemporalClockSelection {
            source_ref,
            span,
            declaration,
        } => {
            let locus = region(&source_ref, span);
            CompileRefusal::Emit(
                fsl_package::EmitRefusal::MissingTemporalClockSelection {
                    source_ref,
                    span,
                    declaration,
                },
                locus,
            )
        }
        fsl_package::EmitRefusal::ProbabilisticModelNotEmitted {
            declaration,
            feature,
            profile,
            region,
        } => CompileRefusal::Emit(
            fsl_package::EmitRefusal::ProbabilisticModelNotEmitted {
                declaration,
                feature,
                profile,
                region: region.clone(),
            },
            Some(region),
        ),
        other => CompileRefusal::Emit(other, None),
    })
}

/// E4 over one checked package, refusing a wire that would omit nodes: a
/// package missing part of the checked graph is partial output, which E4
/// never writes (ADR-011 §2.3).
fn emit_unit(
    package: &pkg::CheckedPackage,
    selections: &[fsl_package::TemporalClockSelection],
    cancel: &Cancel,
    limits: PackageLimits,
) -> Result<Emission, Box<CompileRefusal>> {
    let emission = package
        .original_source_operation()
        .and_then(|mut operation| operation.emit_dependency(selections, cancel, limits.emit()))
        .map_err(emit_refusal)?;
    if !emission.omitted().is_empty() {
        return Err(Box::new(CompileRefusal::Omitted(
            emission.omitted().to_vec(),
        )));
    }
    Ok(emission)
}

fn temporal_selections_for_source(
    selections: &[fsl_package::TemporalClockSelection],
    source: &RawSourceRef,
) -> Vec<fsl_package::TemporalClockSelection> {
    selections
        .iter()
        .filter(|selection| selection.source == *source)
        .cloned()
        .collect()
}

/// The clock configuration of each selection, for S3's `duration` window
/// conversion (FR-337 "Aggregate formula emission") and a role-clock timed
/// clause's binding unit (FR-933).
fn clock_units(
    selections: &[fsl_package::TemporalClockSelection],
) -> Vec<fsl_semantics::check::ClockUnitSelection> {
    selections
        .iter()
        .map(|selection| fsl_semantics::check::ClockUnitSelection {
            declaration_span: selection.declaration_span,
            clock: selection.clock.clone(),
        })
        .collect()
}

/// One unit through all four operations, over a handle nobody cancels: the
/// compile the spine's unit tests use to build their fixtures. Production
/// callers compose the operations themselves.
#[cfg(test)]
#[derive(Debug)]
pub(crate) struct ComposedUnit {
    /// The S4 in-process package.
    pub(crate) package: Arc<pkg::CheckedPackage>,
    /// The emitted wire bytes for the compiled package.
    pub(crate) emitted: pkg::EmittedPackage,
    /// The source and evidence retained with the emitted package.
    pub(crate) emitted_unit: EmittedUnit,
    /// The unit's own source.
    pub(crate) source: Source,
    /// The checked unit returned by S3 and S4.
    pub(crate) checked: CheckedUnit,
    /// The admitted model set selected for this unit.
    pub(crate) models: AdmittedModels,
}

/// [`ComposedUnit`] of `bytes` under `limits`.
#[cfg(test)]
pub(crate) fn compose(
    source: SourceIdentity,
    path: &str,
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::PackageInput,
    dependencies: &DependencyInput,
    limits: SpineLimits,
) -> Result<ComposedUnit, Box<CompileRefusal>> {
    compose_in_mode(
        source,
        path,
        bytes,
        packages,
        dependencies,
        limits,
        ComposeModes {
            check_mode: None,
            function_modes: &BTreeMap::new(),
        },
    )
}

/// Function-body checking modes for a composed test unit.
#[cfg(test)]
pub(crate) struct ComposeModes<'a> {
    pub check_mode: Option<CheckMode>,
    pub function_modes: &'a BTreeMap<String, CheckMode>,
}

/// [`compose`] with every function body checked under `check_mode` (`None`
/// is `Linked`), the way a `Kernel` package is produced.
#[cfg(test)]
#[allow(
    clippy::too_many_arguments,
    reason = "mirrors the existing wide signature; a parameter struct is a separate refactor"
)]
pub(crate) fn compose_in_mode(
    source: SourceIdentity,
    path: &str,
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::PackageInput,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    modes: ComposeModes<'_>,
) -> Result<ComposedUnit, Box<CompileRefusal>> {
    let ComposeModes {
        check_mode,
        function_modes,
    } = modes;
    let cancel = Cancel::new();
    let refusal = |failure| match refusal_or_fault(failure) {
        Ok(refusal) => refusal,
        Err(fault) => panic!("the front end faulted: {fault:?}"),
    };
    let parsed = parse(
        &ParseRequest {
            source: &source,
            path,
            bytes,
        },
        limits.source,
        &cancel,
    )
    .map_err(refusal)?
    .into_value();
    let models = select(&parsed, packages, limits.model, &cancel)
        .map_err(refusal)?
        .into_value();
    let checked = if let Some(check_mode) = check_mode {
        let admitted = admit_parsed_unit_list(vec![parsed], dependencies)?;
        let models = select_units(&admitted, packages, limits.model, limits.source, &cancel)
            .map_err(refusal)?
            .into_value();
        check_units_with_options(
            &admitted,
            "fixture".to_owned(),
            &models,
            dependencies,
            UnitCheckOptions {
                check_mode: Some(check_mode),
                function_modes: Some(function_modes),
                ..UnitCheckOptions::default()
            },
            limits,
            &cancel,
        )
        .map_err(refusal)?
        .into_value()
        .into_iter()
        .next()
        .expect("one admitted unit checks to one unit")
    } else {
        check(
            &parsed,
            "fixture".to_owned(),
            &models,
            dependencies,
            limits,
            &cancel,
        )
        .map_err(refusal)?
        .into_value()
    };
    let emitted = package(&checked, limits.package, &cancel)
        .map_err(refusal)?
        .into_value();
    record_declarations(&checked.package);
    let emitted_package = emitted.package().clone();
    Ok(ComposedUnit {
        emitted: emitted_package,
        emitted_unit: emitted,
        source: checked.source.clone(),
        package: checked.package.clone(),
        checked,
        models,
    })
}

#[cfg(test)]
thread_local! {
    /// How many units (libraries and the importing unit) this thread has
    /// compiled to a checked package; a test reads it to prove a refusal
    /// arrived before a later unit's compile.
    pub(crate) static UNIT_FINISHES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
thread_local! {
    /// The `declaration` occurrence of each function of each composed
    /// package, by the callable's own node key: the key a `function` replay
    /// request carries for the predicate claim (FR-098).
    static DECLARATIONS: std::cell::RefCell<BTreeMap<filament_exact::NodeKey, filament_semantic_value::provenance::OccurrenceKey>> =
        const { std::cell::RefCell::new(BTreeMap::new()) };
}

/// Remember the `declaration` occurrence of each function of `package`.
#[cfg(test)]
fn record_declarations(package: &pkg::CheckedPackage) {
    use filament_exact::{Origin, Role};
    use filament_semantic_value::provenance::OccurrenceKey;
    let graph = package.graph();
    for state in (0..).map_while(|index| graph.function_state(index)) {
        if let Some(callable) = graph.callable(state.name) {
            let key = OccurrenceKey::new(
                callable.identity.clone(),
                Origin::new(Role::new("declaration"), 0),
            );
            DECLARATIONS.with(|declarations| {
                declarations
                    .borrow_mut()
                    .insert(callable.identity.clone(), key);
            });
        }
    }
}

/// The `declaration` occurrence of the callable `callable` in a package
/// [`compose`]d on this thread.
#[cfg(test)]
pub(crate) fn composed_declaration(
    callable: &filament_exact::NodeKey,
) -> Option<filament_semantic_value::provenance::OccurrenceKey> {
    DECLARATIONS.with(|declarations| declarations.borrow().get(callable).cloned())
}

#[cfg(test)]
mod tests;

/// A library the S4 source resolution compiled: its checked package and
/// its import view.
#[derive(Debug)]
struct ResolvedLibrary {
    package: Arc<pkg::CheckedPackage>,
    view: ImportView,
    /// The v2 bytes S4 emitted for this library's import view.
    emitted: pkg::EmittedPackage,
    /// Every source unit in canonical library order, exactly as S1 read it.
    sources: Vec<Source>,
}

/// The direct and transitive libraries reachable from one root source unit.
/// A multi-unit package has one shared compiled map, but each unit's static
/// subject contains only the closure named by that unit's own imports.
fn resolved_libraries_for_unit(
    parsed: &ParsedUnitSource,
    compiled: &BTreeMap<LibraryName, Arc<ResolvedLibrary>>,
) -> (Vec<String>, Vec<Source>) {
    let mut identities = BTreeSet::new();
    for import in &parsed.unit().selections().imports {
        let identity =
            LibraryName::new(&import.identity).expect("parsed library identity is valid");
        identities.insert(identity.clone());
        if let Some(library) = compiled.get(&identity) {
            identities.extend(library.package.dependency_selections().keys().cloned());
        }
    }
    let sources = identities
        .iter()
        .flat_map(|identity| {
            compiled
                .get(identity)
                .expect("each selected dependency closure identity was compiled")
                .sources
                .iter()
                .cloned()
        })
        .collect();
    let identities = identities
        .into_iter()
        .map(|identity| identity.as_str().to_owned())
        .collect();
    (identities, sources)
}

/// One compile's S4 source resolution state (ADR-015 D-1).
struct Resolution<'a> {
    dependencies: &'a DependencyInput,
    packages: &'a fsl_semantics::model::intake::PackageInput,
    continuation_source: RawSourceRef,
    check_mode: CheckMode,
    function_modes: Option<&'a BTreeMap<String, CheckMode>>,
    limits: SpineLimits,
    cancel: &'a Cancel,
    temporal_selections: &'a [fsl_package::TemporalClockSelection],
    /// The request's `clocks` member (FR-640), which serves a library unit
    /// no explicit selection names.
    clocks: Option<&'a super::RequestClocks>,
    integer_division: Option<filament_checked::integer_division::AdmittedIntegerDivision>,
    /// The catalog that holds the extensions a unit or library selects
    /// (FR-354); `None` holds none.
    extension_catalog: Option<ProfileCatalogInput<'a>>,
    /// The allowance still open for library packages, charged as each is
    /// emitted; `None` charges nothing.
    external_package_bytes: Option<ExternalPackageBytes>,
    /// The libraries whose compile is in progress, outermost first.
    active: Vec<LibraryName>,
    /// Each library whose compile completed. A library is compiled at most
    /// once per compile, so the number of library compiles is at most the
    /// number of supplied libraries.
    compiled: BTreeMap<LibraryName, Arc<ResolvedLibrary>>,
    /// The imports resolved so far across the closure
    /// (`dependency.import_edges`).
    import_edges: usize,
    /// The summed input bytes of the library sources compiled so far
    /// (`dependency.source_bytes`).
    source_bytes: usize,
    /// IR's admitted package of each library read so far, which a later
    /// library's view read takes for its closure instead of reading again.
    admitted: AdmittedPackages,
    /// The charges each stage made, over the unit and every library it
    /// compiled.
    work: StageWork,
}

/// One unit whose imports the resolution is walking: the unit itself, or a
/// library whose compile is in progress.
struct Frame {
    /// The manifest's top-level package name for this unit.
    package_name: String,
    raw: RawSourceRef,
    unit: ParsedUnit,
    source_units: Vec<ParsedUnitSource>,
    models: SelectedModels,
    /// Accepted points supplied for the root unit. Library frames always
    /// carry an empty map because they compile independently.
    execution_points: super::StateClauseExecutionPoints,
    /// The unchecked refinement-internal-list value owned by this source.
    refinement_internals: Option<serde_json::Value>,
    /// The index of the import being resolved.
    next: usize,
    admitted: Vec<AdmittedImport>,
    links: Vec<Import>,
}

impl Frame {
    fn new(
        parsed: &ParsedUnitSource,
        package_name: String,
        models: SelectedModels,
        execution_points: super::StateClauseExecutionPoints,
        refinement_internals: Option<serde_json::Value>,
    ) -> Self {
        let imports = parsed.unit.selections().imports.len();
        Self {
            package_name,
            raw: parsed.source().reference().clone(),
            unit: parsed.unit.clone(),
            source_units: vec![parsed.clone()],
            models,
            execution_points,
            refinement_internals,
            next: 0,
            admitted: Vec::with_capacity(imports),
            links: Vec::with_capacity(imports),
        }
    }

    fn new_units(
        admitted: &AdmittedUnitList,
        package_name: String,
        models: SelectedModels,
        refinement_internals: Option<serde_json::Value>,
    ) -> Self {
        let source_units = admitted
            .input_order
            .iter()
            .map(|&index| {
                admitted
                    .units
                    .get(index)
                    .expect("input order indexes the admitted units")
                    .clone()
            })
            .collect();
        let unit = ParsedUnit::combine(admitted.units.iter().map(|source| source.unit.clone()));
        let imports = unit.selections().imports.len();
        let canonical_primary = admitted
            .units
            .first()
            .expect("an AdmittedUnitList is non-empty")
            .source()
            .reference()
            .clone();
        Self {
            package_name,
            raw: canonical_primary,
            unit,
            source_units,
            models,
            execution_points: super::StateClauseExecutionPoints::new(),
            refinement_internals,
            next: 0,
            admitted: Vec::with_capacity(imports),
            links: Vec::with_capacity(imports),
        }
    }

    /// Records the resolved `library` for the import being resolved and
    /// moves to the next import.
    fn push_import(&mut self, identity: LibraryName, library: &ResolvedLibrary) {
        self.admitted.push(AdmittedImport {
            identity: identity.clone(),
            view: library.view.clone(),
            graph: library.package.shared_graph(),
        });
        self.links.push(Import {
            identity,
            package: Arc::clone(&library.package),
        });
        self.next += 1;
    }
}

/// A library whose compile is in progress on the resolution's stack.
struct Library {
    identity: LibraryName,
    /// All source units in canonical order, exactly as S1 read them.
    sources: Vec<Source>,
    frame: Frame,
}

/// What ADR-015 D-1's steps 1 to 3 decide for one import.
enum Selected<'a> {
    /// A library compiled earlier in this closure, reused.
    Reused(LibraryName, Arc<ResolvedLibrary>),
    /// The supplied library to compile.
    Compile(LibraryName, &'a [Arc<SuppliedLibrary>]),
}

/// The frame the walk is in: the innermost library, or the unit itself when
/// no library compile is in progress.
fn current<'a>(root: &'a mut Frame, libraries: &'a mut [Library]) -> &'a mut Frame {
    match libraries.last_mut() {
        Some(library) => &mut library.frame,
        None => root,
    }
}

/// `refusal`, raised while the libraries on the stack are being compiled, as
/// the unit reports it: wrapped under each library's dependency path,
/// innermost first (ADR-015 D-1).
fn unwind(libraries: &[Library], refusal: Box<CompileRefusal>) -> Box<CompileRefusal> {
    libraries
        .iter()
        .rev()
        .fold(refusal, |refusal, library| wrap(&library.identity, refusal))
}

impl<'a> Resolution<'a> {
    /// Charge one library's emitted package against the `replay.input_bytes`
    /// allowance, refusing before the package is read back and before any
    /// later library or the importing unit is compiled.
    fn charge_external_package(&mut self, length: usize) -> Result<(), Box<CompileRefusal>> {
        let Some(allowance) = self.external_package_bytes.as_mut() else {
            return Ok(());
        };
        allowance.spent = allowance
            .spent
            .saturating_add(u128::try_from(length).unwrap_or(u128::MAX));
        if allowance.spent > u128::from(allowance.bound) {
            return Err(Box::new(CompileRefusal::Import {
                refusal: ImportRefusal::Limit(LimitExceeded::new(
                    Setting::ReplayInputBytes,
                    allowance.bound,
                    allowance.spent,
                )),
                region: None,
            }));
        }
        Ok(())
    }

    /// Compile supplied libraries with their own internal-list input even
    /// when the unit does not import them, so a malformed supplied value is
    /// located at its source owner and refuses the whole compile (FR-147-AC-10).
    fn check_unimported_refinement_values(&mut self) -> Result<(), Box<CompileRefusal>> {
        let pending: Vec<_> = self
            .dependencies
            .refinement_internals
            .keys()
            .filter(|identity| !self.compiled.contains_key(*identity))
            .cloned()
            .collect();
        for identity in pending {
            let Some(supplied) = self.dependencies.libraries.get(&identity) else {
                return Err(Box::new(CompileRefusal::DependencyInput(
                    super::DependencyInputRefusal::UnknownRefinementInternals {
                        identity: identity.as_str().to_owned(),
                    },
                )));
            };
            let (limits, cancel, packages) = (self.limits, self.cancel, self.packages);
            let held = self.library_extensions(supplied)?;
            let parsed = charged(cancel, &mut self.work.s1, || {
                parse_unit(
                    supplied.source.clone(),
                    &supplied.path,
                    &supplied.bytes,
                    &held,
                    limits.source,
                    cancel,
                    None,
                )
            })
            .map_err(|error| error.refusal)?;
            let models = charged(cancel, &mut self.work.i1, || {
                select_models(&parsed, packages, limits.model, cancel)
            })?;
            let refinement_internals = self.dependencies.refinement_internals(&identity).cloned();
            self.check_unit(
                &parsed,
                identity.as_str().to_owned(),
                models,
                super::StateClauseExecutionPoints::new(),
                refinement_internals,
            )
            .map_err(|refusal| wrap(&identity, refusal))?;
        }
        Ok(())
    }

    /// The extensions the library unit `supplied` selects, held from the
    /// compile's extension catalog (FR-354 steps 1 and 2); none without one.
    fn library_extensions(
        &mut self,
        supplied: &SuppliedLibrary,
    ) -> Result<HeldExtensions, Box<CompileRefusal>> {
        let Some(catalog) = self.extension_catalog else {
            return Ok(HeldExtensions::default());
        };
        let parser_context = fsl_cst::ParserContext::new();
        select_extensions(
            &ParseRequest {
                source: &supplied.source,
                path: &supplied.path,
                bytes: &supplied.bytes,
            },
            catalog,
            self.limits.source,
            self.cancel,
            &parser_context,
            &mut self.work.s1,
        )
    }

    /// One library through S1 and I1, ready to resolve its own imports.
    fn begin_library(
        &mut self,
        identity: LibraryName,
        supplied: &[Arc<SuppliedLibrary>],
    ) -> Result<Library, Box<CompileRefusal>> {
        let (limits, cancel, packages) = (self.limits, self.cancel, self.packages);
        if supplied.is_empty() {
            return Err(Box::new(CompileRefusal::DependencyInput(
                super::DependencyInputRefusal::EmptyLibraryUnits {
                    identity: identity.as_str().to_owned(),
                },
            )));
        }
        let mut parsed = Vec::with_capacity(supplied.len());
        for source in supplied {
            let held = self.library_extensions(source)?;
            let unit = charged(cancel, &mut self.work.s1, || {
                parse_unit(
                    source.source.clone(),
                    &source.path,
                    &source.bytes,
                    &held,
                    limits.source,
                    cancel,
                    None,
                )
            })
            .map_err(|error| error.refusal)?;
            parsed.push(unit);
        }
        let library_dependencies = self.dependencies.without_library(&identity);
        let admitted = admit_parsed_unit_list(parsed, &library_dependencies)?;
        let selections: Vec<_> = admitted
            .units()
            .iter()
            .map(|unit| unit.unit().selections().models.as_slice())
            .collect();
        let models = charged(cancel, &mut self.work.i1, || {
            let models = admit_units_with_cancel(&selections, packages, limits.model, cancel)
                .map_err(|refusal| {
                    let source = admitted
                        .units()
                        .iter()
                        .find(|unit| {
                            unit.unit().selections().models.iter().any(|selection| {
                                selection.alias == refusal.alias
                                    && selection.identity == refusal.identity
                                    && selection.span == refusal.span
                            })
                        })
                        .map(|unit| unit.source().reference());
                    Box::new(CompileRefusal::Intake {
                        region: source.and_then(|source| region(source, refusal.span)),
                        refusal,
                    })
                })?;
            let models = parse_type_invariants(
                parse_operation_clauses(models, limits.source)?,
                limits.source,
            )?;
            Ok::<_, Box<CompileRefusal>>(models)
        })?;
        let sources = admitted
            .units()
            .iter()
            .map(|unit| unit.source().clone())
            .collect();
        let frame = Frame::new_units(
            &admitted,
            identity.as_str().to_owned(),
            models,
            self.dependencies.refinement_internals(&identity).cloned(),
        );
        Ok(Library {
            identity: identity.clone(),
            sources,
            frame,
        })
    }

    /// One unit through S3 and S4 once its imports are resolved.
    #[implements("FSpec-FR-322-AC-665", "FSpec-FR-322-AC-666")]
    fn finish_unit(
        &mut self,
        frame: &mut Frame,
    ) -> Result<pkg::CheckedPackage, Box<CompileRefusal>> {
        #[cfg(test)]
        UNIT_FINISHES.with(|finishes| finishes.set(finishes.get() + 1));
        let limits = self.limits;
        let raw = frame.raw.clone();
        let unit = frame.unit.clone();
        let source_units = frame.source_units.clone();
        let package_name = frame.package_name.clone();
        let models = std::mem::take(&mut frame.models);
        let admitted = std::mem::take(&mut frame.admitted);
        let links = std::mem::take(&mut frame.links);
        // FR-110 "Extension selection": a header identity the unit's held
        // extensions name is their selection, not a refusal.
        let catalog = self.extension_catalog;
        let held_extension = |identity: &str| {
            source_units
                .iter()
                .flat_map(|source| source.extensions.iter())
                .find(|held| held.definition().identity() == identity)
                .map(|held| held.definition().clone())
                .or_else(|| catalog.and_then(|catalog| held_extension_of(catalog, identity)))
        };
        resolve_profiles(&unit.selections().profiles, &held_extension).map_err(|refusals| {
            Box::new(CompileRefusal::Profile {
                region: refusals
                    .first()
                    .and_then(|refusal| region(&raw, refusal.identity_span)),
                refusals,
            })
        })?;
        let cancel = self.cancel;
        let execution_points = frame.execution_points.clone();
        let mut declarations = charged(cancel, &mut self.work.s3, || {
            if source_units.len() > 1 {
                PackageDeclarations::assemble_units(
                    package_name,
                    source_units
                        .iter()
                        .map(|source| (source.source().reference().clone(), source.unit().clone()))
                        .collect(),
                    models,
                    admitted,
                    limits.assembly,
                    cancel,
                )
            } else {
                PackageDeclarations::assemble_with_execution_points_and_cancel(
                    raw.clone(),
                    package_name,
                    unit,
                    models,
                    admitted,
                    limits.assembly,
                    fsl_semantics::check::AssemblyRun {
                        cancel,
                        execution_points,
                    },
                )
            }
        })
        .map_err(|refusal| {
            // A type-environment stage limit names no declaration (FR-082, FR-096).
            let regions: Vec<_> = refusal
                .errors
                .iter()
                .map(|error| {
                    if matches!(
                        error.cause,
                        AssemblyCause::TypeLimit(_) | AssemblyCause::DecimalScaleLimit(_)
                    ) {
                        None
                    } else {
                        let source = assembly_error_source(error, &source_units).unwrap_or(&raw);
                        region(source, error.span)
                    }
                })
                .collect();
            Box::new(CompileRefusal::Assembly {
                region: regions.first().cloned().flatten(),
                regions,
                refusal,
            })
        })?;
        let mut selected = if frame.raw == self.continuation_source {
            self.integer_division
        } else {
            let identity = LibraryName::new(&frame.package_name).ok();
            identity.and_then(|identity| self.dependencies.integer_division(&identity))
        };
        for source in &source_units {
            selected = fsl_semantics::check::resolve_integer_division(
                &source.unit().selections().profiles,
                selected.map(|law| (law, "integer_division selection")),
            )
            .map_err(|refusal| {
                Box::new(CompileRefusal::Profile {
                    region: region(source.source().reference(), refusal.identity_span),
                    refusals: vec![*refusal],
                })
            })?;
        }
        declarations.integer_division = selected;
        if frame.raw == self.continuation_source {
            if let Some(modes) = self.function_modes {
                declarations.function_modes = modes.clone();
            }
        }
        // FR-354: the extensions the package's units were parsed against are
        // the ones S3 checks their forms with.
        declarations = declarations.with_extensions(HeldExtensions::union(
            frame.source_units.iter().map(|source| &source.extensions),
        ));
        if let Some(value) = frame.refinement_internals.clone() {
            declarations = declarations.with_refinement_internals(value);
        }
        // FR-337 "Aggregate formula emission": a clause's `duration` windows
        // convert to its selected timestamped-event clock unit at S3.
        declarations =
            declarations.with_clock_units(clock_units(&self.check_selections_for(frame)));
        // FR-302: link the dispatch table of each family a dispatched call's
        // member name may name, under the caller's model normalization
        // limits, before `check` types the calls against them. A family
        // that did not link is reported if the check cannot resolve a call
        // for want of it.
        let pending = charged(cancel, &mut self.work.s3, || {
            declarations.link_dispatch(limits.model)
        })
        .map_err(|refusals| {
            let regions = declarations.regions();
            let mut refusal_regions: Vec<_> = refusals
                .iter()
                .map(|refusal| regions.refusal_region(refusal))
                .collect();
            let region = refusal_regions.first().cloned().flatten();
            if let Some(first_region) = refusal_regions.first_mut() {
                *first_region = region.clone();
            }
            Box::new(if refusals.len() > 1 {
                CompileRefusal::CheckDiagnostics {
                    refusals,
                    regions: refusal_regions,
                }
            } else {
                CompileRefusal::Check { refusals, region }
            })
        })?;
        let regions = declarations.regions();
        // FR-640, FR-933: a role clock's `timed` configuration the request's
        // `clocks` member does not supply, or supplies with a unit that is no
        // declared time unit, is the request's fault, refused at stage `emit`
        // as the other clock-selection faults are.
        let by_name_clocks = self
            .clocks
            .filter(|_| self.temporal_selections_for(&frame.raw).is_empty());
        let mut source_use = pkg::UseEmissionBudget::new(limits.package.emit(), cancel);
        let graph = charged(cancel, &mut self.work.s3, || {
            source_use.check_source(
                declarations,
                self.check_mode,
                limits.checking,
                &S6aRewardEvaluator,
                frame.raw == self.continuation_source,
            )
        })
        .map_err(|failure| {
            let refusals = match failure {
                fsl_semantics::check::SourcePreparedCheckRefusal::Check(refusals) => refusals,
                fsl_semantics::check::SourcePreparedCheckRefusal::Source(refusal) => {
                    return emit_refusal(pkg::UseEmissionBudget::source_refusal(refusal))
                }
            };
            let refusals = pending.report(refusals);
            if let Some(clocks) = by_name_clocks {
                if let Some(refusal) = refusals.iter().find_map(|refusal| {
                    super::clocks::check_clock_refusal(clocks, refusal, &regions)
                }) {
                    return refusal;
                }
            }
            let mut refusals = refusals;
            let region = refusals.first().and_then(|refusal| match &*refusal.cause {
                CheckCause::EmptyPackage { .. } => frame
                    .source_units
                    .first()
                    .and_then(|unit| region(unit.source().reference(), language_header_span(unit))),
                _ => regions
                    .refusal_region(refusal)
                    .or_else(|| match &*refusal.cause {
                        CheckCause::MissingName(name)
                            if frame.execution_points.contains_key(name) =>
                        {
                            SourceRegion::new(frame.raw.clone(), 0, 0).ok()
                        }
                        _ => None,
                    }),
            });
            name_operand(&mut refusals, region.as_ref(), &frame.source_units);
            let mut refusal_regions: Vec<_> = refusals
                .iter()
                .map(|refusal| regions.refusal_region(refusal))
                .collect();
            if let Some(first_region) = refusal_regions.first_mut() {
                *first_region = region.clone();
            }
            Box::new(if refusals.len() > 1 {
                CompileRefusal::CheckDiagnostics {
                    refusals,
                    regions: refusal_regions,
                }
            } else {
                CompileRefusal::Check { refusals, region }
            })
        })?;
        // The protocol continuation check keeps a refused state clause on the
        // graph instead of failing: report it the same way (FR-302).
        let graph = if graph.unit_refusals().is_empty() {
            graph
        } else {
            let mut refusals = pending.report(graph.unit_refusals().to_vec());
            let region = refusals
                .first()
                .and_then(|refusal| regions.refusal_region(refusal));
            name_operand(&mut refusals, region.as_ref(), &frame.source_units);
            graph.with_unit_refusals(refusals, region)
        };
        charged(cancel, &mut self.work.s4, || {
            pkg::CheckedPackage::link_with_prepared(
                graph,
                links,
                self.limits.package.emit(),
                source_use,
            )
            .map_err(Box::new)
        })
        .map_err(|refusal| Box::new(CompileRefusal::Link(*refusal)))
    }

    /// One parsed unit through S3 and S4, resolving its imports depth first
    /// over an explicit stack of the library compiles in progress, so a
    /// dependency chain of any length compiles on a constant native stack
    /// (ADR-030 D-1).
    fn check_unit(
        &mut self,
        parsed: &ParsedUnitSource,
        package_name: String,
        models: SelectedModels,
        execution_points: super::StateClauseExecutionPoints,
        refinement_internals: Option<serde_json::Value>,
    ) -> Result<pkg::CheckedPackage, Box<CompileRefusal>> {
        let root = Frame::new(
            parsed,
            package_name,
            models,
            execution_points,
            refinement_internals,
        );
        self.check_frame(root)
    }

    fn check_unit_list(
        &mut self,
        admitted: &AdmittedUnitList,
        package_name: String,
        models: SelectedModels,
        refinement_internals: Option<serde_json::Value>,
    ) -> Result<pkg::CheckedPackage, Box<CompileRefusal>> {
        let root = Frame::new_units(admitted, package_name, models, refinement_internals);
        self.check_frame(root)
    }

    fn check_frame(&mut self, mut root: Frame) -> Result<pkg::CheckedPackage, Box<CompileRefusal>> {
        let mut libraries: Vec<Library> = Vec::new();
        loop {
            let in_library = !libraries.is_empty();
            let frame = current(&mut root, &mut libraries);
            if let Some(import) = frame.unit.selections().imports.get(frame.next).cloned() {
                let raw = frame.raw.clone();
                match self
                    .select_import(&raw, &root.package_name, &import)
                    .map_err(|refusal| unwind(&libraries, refusal))?
                {
                    Selected::Reused(identity, library) => {
                        current(&mut root, &mut libraries).push_import(identity, &library);
                    }
                    Selected::Compile(identity, supplied) => {
                        // 4. Compile, by this same resolution.
                        let library = self
                            .begin_library(identity.clone(), supplied)
                            .map_err(|refusal| unwind(&libraries, wrap(&identity, refusal)))?;
                        self.active.push(identity);
                        libraries.push(library);
                    }
                }
                continue;
            }
            let source = frame.raw.clone();
            // FR-640: a library unit no explicit selection names reads the
            // request's `clocks`; the locator is taken before the check
            // consumes the frame's parsed units.
            let by_name = in_library
                && self.clocks.is_some()
                && self.temporal_selections_for(&source).is_empty();
            let locator = if by_name {
                super::ClockLocator::new(frame.source_units.iter())
            } else {
                super::ClockLocator::default()
            };
            let package = self
                .finish_unit(frame)
                .map_err(|refusal| unwind(&libraries, refusal))?;
            if libraries.is_empty() {
                return Ok(package);
            }
            let cancel = self.cancel;
            let selections = match self.clocks.filter(|_| by_name) {
                Some(clocks) => clocks
                    .library_selections(&package, &locator)
                    .map_err(|refusal| unwind(&libraries, refusal))?,
                None => self.temporal_selections_for(&source),
            };
            let emission = charged(cancel, &mut self.work.e4, || {
                emit_unit(&package, &selections, cancel, self.limits.package)
            })
            .map_err(|refusal| unwind(&libraries, refusal))?;
            let Some(done) = libraries.pop() else {
                return Ok(package);
            };
            self.active.pop();
            self.charge_external_package(emission.package().bytes().len())
                .map_err(|refusal| unwind(&libraries, refusal))?;
            // 5. View, in the importing unit's context.
            let parent = current(&mut root, &mut libraries);
            let at_import = parent
                .unit
                .selections()
                .imports
                .get(parent.next)
                .and_then(|import| region(&parent.raw, import.span));
            let view = read_import_view(
                &package,
                &emission,
                done.identity.clone(),
                self.packages,
                &mut self.admitted,
                self.limits.imports,
                self.limits.package.emit(),
            )
            .map_err(|refusal| {
                unwind(
                    &libraries,
                    Box::new(CompileRefusal::Import {
                        refusal: ImportRefusal::View {
                            identity: done.identity.clone(),
                            refusal: Box::new(refusal),
                        },
                        region: at_import,
                    }),
                )
            })?;
            let library = Arc::new(ResolvedLibrary {
                package: Arc::new(package),
                view,
                emitted: emission.package().clone(),
                sources: done.sources,
            });
            self.compiled
                .insert(done.identity.clone(), Arc::clone(&library));
            current(&mut root, &mut libraries).push_import(done.identity, &library);
        }
    }

    fn temporal_selections_for(
        &self,
        source: &RawSourceRef,
    ) -> Vec<fsl_package::TemporalClockSelection> {
        temporal_selections_for_source(self.temporal_selections, source)
    }

    /// The selections S3 reads for `frame`: the explicit ones of its source,
    /// or, when there are none, those the request's `clocks` names
    /// ([`super::RequestClocks::check_selections`]).
    fn check_selections_for(&self, frame: &Frame) -> Vec<fsl_package::TemporalClockSelection> {
        let explicit = self.temporal_selections_for(&frame.raw);
        match self.clocks {
            Some(clocks) if explicit.is_empty() => frame
                .source_units
                .iter()
                .flat_map(|unit| clocks.check_selections(unit))
                .collect(),
            _ => explicit,
        }
    }

    /// ADR-015 D-1's steps for one `import` of the unit `raw` names, in the
    /// closure of the unit named `unit_name`: cycle, reuse, selection.
    #[implements("FR-099-AC-10")]
    fn select_import(
        &mut self,
        raw: &RawSourceRef,
        unit_name: &str,
        import: &ImportSelection,
    ) -> Result<Selected<'a>, Box<CompileRefusal>> {
        let at_identity = || region(raw, import.identity_span);
        let refuse = |refusal, region| Box::new(CompileRefusal::Import { refusal, region });
        let limits = self.limits.dependencies;
        let reached = |setting, bound: usize, actual: usize| {
            refuse(
                ImportRefusal::Limit(LimitExceeded::new(
                    setting,
                    u64::try_from(bound).unwrap_or(u64::MAX),
                    u128::try_from(actual).unwrap_or(u128::MAX),
                )),
                at_identity(),
            )
        };
        // Each import resolved is one edge of the import graph, charged
        // before it is resolved.
        self.import_edges = self.import_edges.saturating_add(1);
        if self.import_edges > limits.import_edges {
            return Err(reached(
                Setting::DependencyImportEdges,
                limits.import_edges,
                self.import_edges,
            ));
        }
        // The parser admits no empty identity.
        let Ok(identity) = LibraryName::new(import.identity.as_str()) else {
            return Err(refuse(ImportRefusal::UnnamedImport, at_identity()));
        };
        // 1. Cycle. The unit's own name heads every import path.
        if identity.as_str() == unit_name {
            let mut path = vec![identity.clone()];
            path.extend_from_slice(&self.active);
            path.push(identity);
            return Err(refuse(ImportRefusal::Cycle { path }, at_identity()));
        }
        if let Some(start) = self.active.iter().position(|active| *active == identity) {
            let mut path = self.active[start..].to_vec();
            path.push(identity);
            return Err(refuse(ImportRefusal::Cycle { path }, at_identity()));
        }
        // 2. A library compiled earlier in this closure is reused: one
        // supplied library per identity makes every import of it the same.
        if let Some(library) = self.compiled.get(&identity) {
            return Ok(Selected::Reused(identity, Arc::clone(library)));
        }
        // 3. Selection, by identity alone.
        let dependencies = self.dependencies;
        let Some(supplied) = dependencies.source_units(&identity) else {
            return Err(refuse(
                ImportRefusal::MissingSelection { identity },
                at_identity(),
            ));
        };
        // A library compile is one node of the closure, and its source's
        // bytes are summed, each charged before the compile starts.
        let libraries = self
            .compiled
            .len()
            .saturating_add(self.active.len())
            .saturating_add(1);
        if libraries > limits.libraries {
            return Err(reached(
                Setting::DependencyLibraries,
                limits.libraries,
                libraries,
            ));
        }
        let source_bytes = supplied.iter().fold(self.source_bytes, |bytes, unit| {
            bytes.saturating_add(unit.bytes.len())
        });
        if source_bytes > limits.source_bytes {
            return Err(reached(
                Setting::DependencySourceBytes,
                limits.source_bytes,
                source_bytes,
            ));
        }
        self.source_bytes = source_bytes;
        Ok(Selected::Compile(identity, supplied))
    }
}

/// `refusal`, raised compiling the library `identity`, as the importing
/// unit reports it (ADR-015 D-1): a closure-level refusal unwrapped, and
/// any other as the library's own under its dependency path.
fn wrap(identity: &LibraryName, refusal: Box<CompileRefusal>) -> Box<CompileRefusal> {
    if refusal.is_closure_level() {
        return refusal;
    }
    match *refusal {
        CompileRefusal::Dependency { mut path, refusal } => {
            path.insert(0, identity.clone());
            Box::new(CompileRefusal::Dependency { path, refusal })
        }
        refusal => Box::new(CompileRefusal::Dependency {
            path: vec![identity.clone()],
            refusal: NestedRefusal::new(refusal),
        }),
    }
}

#[cfg(test)]
mod deep_dependency_tests {
    use super::{fault_of, limit_of, CompileRefusal, NestedRefusal};
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::setting::Setting;
    use ix_trace_rs::trace;

    /// A `Dependency` chain `levels` deep around a `replay.input_bytes` limit.
    fn deep_dependency_chain(levels: usize) -> CompileRefusal {
        let mut refusal =
            CompileRefusal::Limit(LimitExceeded::new(Setting::ReplayInputBytes, 1, 2));
        for _ in 0..levels {
            refusal = CompileRefusal::Dependency {
                path: Vec::new(),
                refusal: NestedRefusal::new(refusal),
            };
        }
        refusal
    }

    /// FR-356-AC-5: `limit_of` and `fault_of` see through a 100,000-deep
    /// dependency chain on a 512 KiB stack, and dropping the chain is
    /// iterative too (FR-356-AC-8).
    #[trace("FR-356-AC-5", "FR-356-AC-8")]
    #[test]
    fn limit_and_fault_walk_a_deep_dependency_chain_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let chain = deep_dependency_chain(100_000);
                let limit = limit_of(&chain, &|_| None).expect("the leaf limit is reported");
                assert_eq!(limit.setting(), Setting::ReplayInputBytes);
                assert!(fault_of(&chain).is_none());
            })
            .expect("the thread starts")
            .join()
            .expect("the walks do not overflow the stack");
    }
}
