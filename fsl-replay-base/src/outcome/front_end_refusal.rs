// SPDX-License-Identifier: AGPL-3.0-or-later
//! Why the front-end operations refused: [`CompileRefusal`] with the refusals
//! it carries, their messages and their causes. The spine produces them; the
//! outcome diagnostic reads them.

use crate::outcome::diagnostic::OutcomeDiagnosticExt as _;
use filament_checked::key::DeclarationKey;
use filament_semantic_value::catalog::CatalogCoded;
use fsl_cst::{CompleteDiagnostic, HostCause};
use fsl_forms::{ClauseTextRefusal, FormsCause, FormsRefusal};
use fsl_foundation::diagnostic::{LimitExceeded, Locus};
use fsl_foundation::source::provenance::SourceRegion;
use fsl_foundation::stop_record::StopRecord;
use fsl_foundation::Setting;
use fsl_foundation::{Code, NonEmptyVec, SourceIdentity, Span};
use fsl_package_base::LinkRefusal;
use fsl_package_base::{EmitRefusal, OmittedNode};
use fsl_package_read::ImportViewRefusal;
use fsl_semantics::check::{
    CheckCause, ProfileRefusal, RetainedCheckRefusal, SemanticCheckRefusal,
};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::intake::{UnitIntakeCause, UnitIntakeRefusal};
use fsl_semantics::model::refusal::MemberPath;
use ix_trace_rs::implements;

use crate::outcome::hint::MissingSelection;
use crate::outcome::spine_stage::SpineStage;

mod causes;
pub use causes::RefusalCauseExt;
mod messages;
mod owned;
mod types;

pub use causes::RefusalCause;
pub(crate) use messages::intake_message;
use messages::{
    assembly_error_message, assembly_message, check_message, checked_diagnostic,
    checked_imported_origin, clause_text_message, forms_refusal_message, intake_entry_message,
    intake_refusal_message, source_diagnostics_message,
};
#[doc(hidden)]
pub use types::LocatedAssemblyRefusal;

/// The FR-255 limit fields of the bound `record` names: `kind`, `bound`,
/// `actual` and `setting`. `None` for a record naming no setting's bound.
#[doc(hidden)]
pub fn limit_record_fields(
    record: &StopRecord,
) -> Option<std::collections::BTreeMap<&'static str, String>> {
    use filament_exact::Needed;
    let setting = Setting::from_name(record.setting?)?;
    let actual = match record.needed?.amount {
        Needed::Exact(amount) | Needed::AtLeast(amount) => u128::from(amount),
        Needed::Unrepresentable => u128::MAX,
    };
    LimitExceeded::new(setting, record.bound?, actual).catalog_fields()
}

/// Why the spine's front-end operations produced no output. Each
/// variant is the stage that refused, with its typed cause and, where the
/// stage records one, the region of the unit it concerns.
#[derive(thiserror::Error)]
pub enum CompileRefusal {
    /// The checker source was retained before its reporting transform.
    #[error("the checker refusal source has already been retained")]
    CheckerRefusalCustody {
        /// The unchanged graph retaining the original refusals.
        graph: Box<fsl_semantics::check::SourceCheckedGraph>,
    },
    /// FR-480: unit-list admission refused before the package is assembled.
    #[error("{0}")]
    UnitList(UnitListRefusal),
    /// E1: S1 refused the bytes, or the CST carries a diagnostic or a
    /// recovery, which E2 does not admit. Holds the first diagnostic.
    #[error("{}", .0.message)]
    Source(Box<CompleteDiagnostic>),
    /// E1: S1 produced several syntax diagnostics.
    #[error("{}", source_diagnostics_message(.diagnostics))]
    SourceDiagnostics {
        /// Every retained syntax diagnostic, including a diagnostic-list-cut marker.
        diagnostics: Vec<CompleteDiagnostic>,
    },
    /// E2: the forms stage refused the unit.
    #[error("{}", forms_refusal_message(.failure))]
    Forms {
        /// The S2 refusal.
        failure: FormsRefusal,
        /// The region it concerns, when it concerns one.
        region: Option<SourceRegion>,
    },
    /// I1: a `model` declaration's domain package did not admit.
    #[error("{}", intake_refusal_message(.refusal))]
    Intake {
        /// The intake refusal.
        refusal: UnitIntakeRefusal,
        /// The region of the `model` declaration.
        region: Option<SourceRegion>,
    },
    /// FR-103: a kept operation `requires`/`ensures` clause text did not
    /// parse as an expression.
    #[error("the {member} clause of `{}` does not parse: {}", .operation.node, clause_text_message(.failure))]
    OperationClause {
        /// The operation whose clause it is.
        operation: DeclarationKey,
        /// The member the clause is at: `Operation.pre[k]` or
        /// `Operation.post[k]`.
        member: MemberPath,
        /// The S1 or S2 cause.
        failure: ClauseTextRefusal,
    },
    /// FR-366: the text of a type-level invariant clause did not parse as an
    /// expression.
    #[error("the {member} clause of `{}` does not parse: {}", .clause.node, clause_text_message(.failure))]
    TypeInvariant {
        /// The clause that did not parse.
        clause: DeclarationKey,
        /// The member the clause is at: `TypeDefinition.clauses[k]`.
        member: MemberPath,
        /// The S1 or S2 cause.
        failure: ClauseTextRefusal,
    },
    /// E3 (FR-110): a header profile selection does not resolve against the
    /// closed `DefinitionRole` set.
    #[error("{}", .refusals[0].message())]
    Profile {
        /// Every refusing profile in source order, never empty.
        refusals: NonEmptyVec<ProfileRefusal>,
        /// The region of the first refusal's identity literal.
        region: Option<SourceRegion>,
    },
    /// FR-354 "Definition validation": a selected extension definition did
    /// not validate, or its selection did not resolve in the catalog.
    #[error("{0}")]
    Extension(fsl_semantics::library::extension::ExtensionRefusal),
    /// E3: the FR-091 assembler refused the unit.
    #[error("{}", assembly_message(.refusal))]
    Assembly {
        /// Every assembly error and its source region, paired in assembly order.
        refusal: LocatedAssemblyRefusal,
    },
    /// E3: the checker refused the package.
    #[error("{}", check_refusals_message(.refusals))]
    Check {
        /// Every check refusal in deterministic source/check order, each with
        /// the region it names.
        refusals: CheckRefusals,
    },
    /// ADR-015 D-1: the dependency input refused. Closure-level: reported
    /// unwrapped, with no source region.
    #[error("the dependency input refused: {0}")]
    DependencyInput(DependencyInputRefusal),
    /// ADR-015 D-1: the S4 source resolution refused one of this unit's own
    /// `import`s.
    #[error("{refusal}")]
    Import {
        /// The resolution's refusal.
        refusal: ImportRefusal,
        /// The region of the import, or of its identity string, in the
        /// source that declares it.
        region: Option<SourceRegion>,
    },
    /// ADR-015 D-1: a library's own refusal, raised while resolving or
    /// compiling it. It reports the library's own stage and region, located
    /// in the library's source.
    #[error("{}", owned::dependency_message(.path, .refusal))]
    Dependency {
        /// The library identities from the unit's import down to the
        /// library that refused, that library last.
        path: Vec<LibraryName>,
        /// The library's own refusal; never itself a `Dependency`.
        refusal: NestedRefusal,
    },
    /// E4: the link step refused the unit's dependency closure.
    #[error("{0}")]
    Link(LinkRefusal),
    /// E4: the v2 emitter wrote no bytes.
    #[error("{0}")]
    Emit(EmitRefusal, Option<SourceRegion>),
    /// A canonical declaration identity could not be encoded.
    #[error("canonical declaration identity encoding failed: {0}")]
    CanonicalIdentity(filament_canonical::Error),
    /// A stage limit the front end reached (FR-277): the limit kind, the
    /// configured value, the counter reached and the setting that raises it
    /// (FR-255), rendered as FR-255 Behavior 3 states.
    #[error("{0}")]
    Limit(LimitExceeded),
    /// E4: the v2 emitter would omit these nodes. A package missing part of
    /// the checked graph is partial output, which E4 never writes
    /// (ADR-011 §2.3).
    #[error("the checked-package/v2 wire would omit {} node(s)", .0.len())]
    Omitted(Vec<OmittedNode>),
}

/// One checker refusal with the region of the unit it names.
#[derive(Clone, Debug)]
pub struct LocatedCheckRefusal {
    /// The checker's refusal.
    pub refusal: RetainedCheckRefusal,
    /// The refusal's first source region, when it names one.
    pub region: Option<SourceRegion>,
}

/// The checker refusals of one package in deterministic source/check order,
/// each paired with its own region. Never empty.
#[derive(Clone, Debug)]
pub struct CheckRefusals(Vec<LocatedCheckRefusal>);

impl CheckRefusals {
    /// The refusals with their regions, or `None` when there are none.
    pub fn new<R: Into<RetainedCheckRefusal>>(
        located: impl IntoIterator<Item = (R, Option<SourceRegion>)>,
    ) -> Option<Self> {
        let located: Vec<_> = located
            .into_iter()
            .map(|(refusal, region)| LocatedCheckRefusal {
                refusal: refusal.into(),
                region,
            })
            .collect();
        (!located.is_empty()).then_some(Self(located))
    }

    /// The refusals with `region` on the first and none on the rest, or
    /// `None` when there are none.
    pub fn at_first(
        refusals: Vec<SemanticCheckRefusal>,
        region: Option<SourceRegion>,
    ) -> Option<Self> {
        let mut region = Some(region);
        Self::new(
            refusals
                .into_iter()
                .map(|refusal| (refusal, region.take().flatten())),
        )
    }

    /// The first refusal with its region.
    pub fn head(&self) -> &LocatedCheckRefusal {
        &self.0[0]
    }

    /// The region of the first refusal, when it names one.
    pub fn first_region(&self) -> Option<&SourceRegion> {
        self.head().region.as_ref()
    }

    /// Every refusal with its region, in order.
    pub fn as_slice(&self) -> &[LocatedCheckRefusal] {
        &self.0
    }

    /// Every refusal, in order, without its region.
    pub fn into_refusals(self) -> Vec<RetainedCheckRefusal> {
        self.0.into_iter().map(|located| located.refusal).collect()
    }
}

impl std::ops::Deref for CheckRefusals {
    type Target = [LocatedCheckRefusal];
    fn deref(&self) -> &[LocatedCheckRefusal] {
        &self.0
    }
}

impl std::ops::Deref for LocatedCheckRefusal {
    type Target = SemanticCheckRefusal;
    fn deref(&self) -> &SemanticCheckRefusal {
        &self.refusal
    }
}

/// The message of a check refusal: the checker's one refusal as it is, or
/// several under a shared lead-in.
fn check_refusals_message(refusals: &CheckRefusals) -> String {
    if refusals.len() > 1 {
        format!(
            "the checker refused the package: {}",
            check_message(refusals.iter().map(|located| located.refusal.as_ref()))
        )
    } else {
        check_message(refusals.iter().map(|located| located.refusal.as_ref()))
    }
}

/// A library's own refusal, held under its [`CompileRefusal::Dependency`].
/// A refusal nested under many imports is a chain of these: dropping one
/// walks the chain from a loop, so a deep chain never recurses. The owner
/// is a newtype because `CompileRefusal` itself is taken apart by value.
pub struct NestedRefusal(Box<CompileRefusal>);

impl NestedRefusal {
    /// Hold `refusal`.
    pub fn new(refusal: CompileRefusal) -> Self {
        Self(Box::new(refusal))
    }

    /// The held refusal, boxed.
    pub fn into_boxed(mut self) -> Box<CompileRefusal> {
        std::mem::replace(&mut self.0, Box::new(CompileRefusal::Omitted(Vec::new())))
    }
}

impl From<Box<CompileRefusal>> for NestedRefusal {
    fn from(refusal: Box<CompileRefusal>) -> Self {
        Self(refusal)
    }
}

impl AsRef<CompileRefusal> for NestedRefusal {
    fn as_ref(&self) -> &CompileRefusal {
        &self.0
    }
}

impl std::fmt::Display for NestedRefusal {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(&*self.0, formatter)
    }
}

impl std::ops::Deref for NestedRefusal {
    type Target = CompileRefusal;
    fn deref(&self) -> &CompileRefusal {
        &self.0
    }
}

impl Drop for NestedRefusal {
    /// Each held refusal is emptied of its own nested refusal before it is
    /// dropped, so the drop that follows finds nothing to descend into.
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        let mut next =
            std::mem::replace(&mut self.0, Box::new(CompileRefusal::Omitted(Vec::new())));
        while let CompileRefusal::Dependency { refusal, .. } = &mut *next {
            let inner = std::mem::replace(
                &mut refusal.0,
                Box::new(CompileRefusal::Omitted(Vec::new())),
            );
            drop(next);
            next = inner;
        }
    }
}

impl CompileRefusal {
    #[implements("FR-356-AC-14")]
    fn dependency_leaf(&self) -> &Self {
        let mut current = self;
        while let Self::Dependency { refusal, .. } = current {
            current = refusal;
        }
        current
    }

    /// The limit this refusal reports, directly or through the library
    /// dependency chain whose innermost refusal it is.
    #[implements("FR-356-AC-14")]
    #[implements("FR-255-AC-1", "FR-255-AC-50")]
    pub fn limit(&self) -> Option<&LimitExceeded> {
        match self.dependency_leaf() {
            Self::Limit(limit) => Some(limit),
            Self::Link(LinkRefusal::SourceCapture(refusal)) => refusal.limit(),
            Self::Link(LinkRefusal::DependencyEmission { refusal, .. }) => {
                refusal.as_deref()?.limit()
            }
            Self::Emit(refusal, _) => refusal.limit(),
            _ => None,
        }
    }

    /// The common FR-286 stop record for this refusal, when it reached a
    /// named bound. This is projected from the refusal's typed cause and is
    /// the only public limit payload.
    pub fn stop_record(&self) -> Option<StopRecord> {
        self.causes().into_iter().find_map(|cause| cause.stop)
    }

    /// This refusal's message with a reached limit's advice rendered for
    /// `request` (FR-255-AC-2), keeping the library prefix of a dependency
    /// chain. Every other refusal renders as its `Display`.
    #[implements("FR-255-AC-2", "FR-356-AC-14")]
    #[implements("FR-255-AC-50", "FSpec-FR-461-AC-1")]
    pub fn render_for(&self, request: fsl_foundation::diagnostic::RequestKind) -> String {
        let mut rendered = String::new();
        let mut leaf = self;
        while let Self::Dependency { path, refusal } = leaf {
            use std::fmt::Write;
            write!(rendered, "the library {} refused: ", display_path(path))
                .expect("writing a dependency prefix to a String");
            leaf = refusal;
        }
        let message = match leaf {
            Self::Limit(limit) => limit.render(request).to_string(),
            Self::Link(LinkRefusal::DependencyEmission { identity, .. })
                if request == fsl_foundation::diagnostic::RequestKind::Replay =>
            {
                match leaf.limit() {
                    Some(limit) => format!(
                        "the dependency {identity} refused: {}",
                        limit.render(request)
                    ),
                    None => leaf.to_string(),
                }
            }
            Self::Emit(refusal, _) if refusal.limit().is_some() => refusal
                .limit()
                .expect("guarded reached producer limit")
                .render(request)
                .to_string(),
            other => other.to_string(),
        };
        rendered.push_str(&message);
        rendered
    }

    /// The catalog code of this refusal: the stage cause's own.
    #[implements("FR-356-AC-14")]
    pub fn code(&self) -> Code {
        match self.dependency_leaf() {
            Self::CheckerRefusalCustody { .. } => Code::RuntimeInvariant,
            Self::UnitList(refusal) => refusal.code(),
            Self::Source(diagnostic) => diagnostic.code,
            Self::SourceDiagnostics { diagnostics } => diagnostics
                .first()
                .map_or(Code::RuntimeInvariant, |diagnostic| diagnostic.code),
            Self::Forms { failure, .. } => failure.catalog_code(),
            Self::Intake { refusal, .. } => refusal.cause.code(),
            Self::OperationClause { failure, .. } | Self::TypeInvariant { failure, .. } => {
                match failure {
                    ClauseTextRefusal::Source(diagnostic) => diagnostic.code,
                    ClauseTextRefusal::Forms(failure) => failure.catalog_code(),
                    ClauseTextRefusal::NotOneExpression => Code::InvalidSyntax,
                }
            }
            Self::Profile { refusals, .. } => refusals.first().code(),
            Self::Extension(refusal) => refusal.code(),
            Self::Assembly { refusal } => refusal.pairs().first().first().cause.code(),
            Self::Check { refusals } => refusals.head().refusal.cause.code(),
            Self::DependencyInput(refusal) => refusal.code(),
            Self::Import { refusal, .. } => refusal.code(),
            Self::Dependency { .. } => unreachable!("dependency_leaf removes dependency wrappers"),
            Self::Link(refusal) => refusal.code(),
            Self::Emit(refusal, _) => refusal.code(),
            Self::CanonicalIdentity(_) => Code::RuntimeInvariant,
            Self::Limit(_) => Code::StageLimitExceeded,
            // An emission path IR's pinned v2 vocabulary does not hold yet.
            Self::Omitted(_) => Code::UnsupportedProjection,
        }
    }

    /// The catalog cause tag under [`Self::code`], where the stage cause
    /// names one.
    #[implements("FR-356-AC-14")]
    #[implements("FR-255-AC-1")]
    pub fn cause(&self) -> Option<&'static str> {
        match self.dependency_leaf() {
            Self::CheckerRefusalCustody { .. } => None,
            Self::UnitList(refusal) => refusal.cause(),
            Self::Source(diagnostic) => Some(diagnostic.cause.as_str()),
            Self::Forms { failure, .. }
                if matches!(
                    &failure.cause,
                    FormsCause::NoDispatchEntry { .. } | FormsCause::UnrepresentedConstruct { .. }
                ) =>
            {
                Some("not-yet-implemented")
            }
            Self::SourceDiagnostics { diagnostics } => Some(diagnostics.first()?.cause.as_str()),
            Self::Check { refusals } => refusals.head().refusal.cause.cause(),
            Self::Assembly { refusal } => {
                Some(refusal.pairs().first().first().cause.catalog_code().cause())
            }
            Self::Profile { refusals, .. } => Some(refusals.first().cause()),
            Self::Extension(refusal) => Some(refusal.cause().as_str()),
            Self::DependencyInput(refusal) => refusal.cause(),
            Self::Import { refusal, .. } => refusal.cause(),
            Self::Dependency { .. } => unreachable!("dependency_leaf removes dependency wrappers"),
            Self::Link(refusal) => refusal
                .cause()
                .or_else(|| self.limit().map(|limit| limit.kind().catalog_cause())),
            Self::Emit(refusal, _) => refusal.cause(),
            Self::CanonicalIdentity(_) => Some("canonical-identity-encoding-failed"),
            Self::Limit(limit) => Some(limit.kind().catalog_cause()),
            Self::Intake { refusal, .. } => refusal.cause.cause(),
            Self::Forms { .. }
            | Self::OperationClause { .. }
            | Self::TypeInvariant { .. }
            | Self::Omitted(_) => None,
        }
    }

    /// FR-286 "Missing selections": the kind of thing a
    /// `missing_import`/`missing-selection` refusal says is missing, `None`
    /// for every other refusal.
    #[implements("FR-356-AC-14")]
    pub fn selection(&self) -> Option<MissingSelection> {
        match self.dependency_leaf() {
            Self::UnitList(UnitListRefusal::SiblingImport { .. }) => {
                Some(MissingSelection::SiblingUnit)
            }
            Self::Intake { refusal, .. } => match &refusal.cause {
                UnitIntakeCause::Refused(refusals) => {
                    MissingSelection::of_model_refusal(&refusals[0])
                }
                UnitIntakeCause::Limit(_)
                | UnitIntakeCause::Invariant
                | UnitIntakeCause::Stopped(_) => None,
            },
            Self::Extension(refusal) if refusal.code() == Code::MissingImport => {
                Some(MissingSelection::ExtensionDefinition)
            }
            Self::Assembly { refusal } => {
                MissingSelection::of_assembly_cause(&refusal.pairs().first().first().cause)
            }
            Self::Import {
                refusal: ImportRefusal::MissingSelection { .. },
                ..
            } => Some(MissingSelection::Library),
            _ => None,
        }
    }

    /// The typed fields of a reached limit this refusal reports: a stage
    /// limit's `kind`, `bound`, `actual` and `setting`, or a caller-budget
    /// ceiling's record: the intake size record, or a denied charge's `setting`,
    /// `limit`, `actual` and retained charge (FR-255 Behavior 1). `None`
    /// for a refusal that is no limit.
    #[implements("FR-356-AC-14")]
    #[implements("FR-255-AC-1", "FR-255-AC-50")]
    pub fn fields(&self) -> Option<std::collections::BTreeMap<&'static str, String>> {
        match self.dependency_leaf() {
            leaf @ (Self::Limit(_) | Self::Link(_) | Self::Emit(..)) => {
                leaf.limit()?.catalog_fields()
            }
            Self::Intake { refusal, .. } => limit_record_fields(&refusal.cause.stop_record()?),
            // A value limit's record names its own setting; the storage name
            // is not used.
            Self::Assembly { refusal } => refusal.errors().find_map(|error| match &error.cause {
                fsl_semantics::check::AssemblyCause::Stopped(
                    stop @ filament_exact::Stop::ValueLimit { .. },
                ) => StopRecord::from_kernel(stop.clone(), "storage.checker_bytes")
                    .ok()
                    .as_ref()
                    .and_then(limit_record_fields),
                _ => None,
            }),
            // FR-302: a family that stopped on a caller-budget ceiling
            // reports its retained charge.
            Self::Check { refusals } => {
                let mut fields = refusals
                    .head()
                    .refusal
                    .cause
                    .type_check_fields()
                    .or_else(|| {
                        refusals
                            .iter()
                            .find_map(|refusal| match refusal.cause.unwrapped() {
                                CheckCause::DispatchLink(cause) => {
                                    cause.stop.as_ref().and_then(limit_record_fields)
                                }
                                // A value limit's record names its own
                                // setting; the storage name is not used.
                                CheckCause::Stopped(
                                    stop @ filament_exact::Stop::ValueLimit { .. },
                                ) => StopRecord::from_kernel(stop.clone(), "storage.checker_bytes")
                                    .ok()
                                    .as_ref()
                                    .and_then(limit_record_fields),
                                _ => None,
                            })
                    })
                    .unwrap_or_default();
                // FR-366: a refusal in a type-level invariant names the
                // clause and the `TypeDefinition.clauses[k]` member it is at,
                // since its location is a bare expression.
                if let Some(refusal) = refusals.iter().find_map(|refusal| match &*refusal.cause {
                    CheckCause::TypeInvariant(refusal) => Some(refusal),
                    _ => None,
                }) {
                    fields.insert("clause", refusal.clause.node.clone());
                    fields.insert("member", refusal.member().to_string());
                }
                (!fields.is_empty()).then_some(fields)
            }
            _ => None,
        }
    }

    /// The stage that refused.
    #[implements("FR-356-AC-14")]
    pub fn stage(&self) -> SpineStage {
        match self.dependency_leaf() {
            Self::CheckerRefusalCustody { .. } => SpineStage::Check,
            Self::UnitList(_) => SpineStage::Intake,
            Self::Source(_) | Self::SourceDiagnostics { .. } => SpineStage::Source,
            Self::Forms { .. } => SpineStage::Forms,
            Self::Intake { refusal, .. }
                if refusal.cause.cause() == Some(MISSING_SELECTION_CAUSE) =>
            {
                SpineStage::Compile
            }
            Self::Intake { .. }
            | Self::OperationClause { .. }
            | Self::TypeInvariant { .. }
            | Self::DependencyInput(_)
            | Self::Import { .. } => SpineStage::Intake,
            Self::Dependency { .. } => unreachable!("dependency_leaf removes dependency wrappers"),
            Self::Assembly { .. } | Self::Profile { .. } | Self::Extension(_) => {
                SpineStage::Assembly
            }
            Self::Check { .. } => SpineStage::Check,
            Self::Link(_) | Self::Emit(..) | Self::Omitted(_) => SpineStage::Emit,
            Self::CanonicalIdentity(_) => SpineStage::Check,
            Self::Limit(limit) => match limit.setting() {
                // Formatting, rendering, generation and backend prepare are never compile stages.
                Setting::FormatOutputBytes
                | Setting::GenerateOutputBytes
                | Setting::GenerateSteps
                | Setting::ExportOutputBytes
                | Setting::ExportNodes
                | Setting::ExportSteps
                | Setting::ExportEvidenceMaxWallTime
                | Setting::ExportEvidenceMaxMemory
                | Setting::ExportEvidenceMaxOutput
                | Setting::ExportEvidenceMaxArtifact
                | Setting::RenderOutputBytes
                | Setting::PrepareCompileSteps
                | Setting::PrepareCodeBytes
                // A lifecycle deadline is reported through CancelCause, never a compile limit.
                | Setting::EvaluationDeadlineMs
                // S0 extraction preflight limits are represented directly by
                // OutcomeStage::S0 on the native-fence route, not by a
                // front-end compile refusal.
                | Setting::ExtractionSourceBytes
                | Setting::ExtractionLines
                // Output admission is a request-level refusal, never a compile one.
                | Setting::OutputProjectedNodes
                // Evaluator refusals use the typed execution stop record.
                | Setting::EvaluationLiveOccurrences
                | Setting::ValueIntegerBits
                | Setting::ValueDecimalDigits
                | Setting::ValueScaleExpansion
                | Setting::ValueTextInputBytes
                | Setting::ValueTextScalars
                | Setting::ValueNormalizedScalars
                | Setting::ValueUnitEdges
                | Setting::ValueValueOccurrences => {
                    unreachable!(
                        "format, render, export and prepare limits are not compile refusals"
                    )
                }
                Setting::EmitOutputBytes
                | Setting::EmitUseLocationSteps
                | Setting::EmitUseLocationStorage => SpineStage::Emit,
                Setting::S1InputBytes
                | Setting::S1Tokens
                | Setting::S1Nodes
                | Setting::S1WorkUnits
                | Setting::S1Diagnostics => SpineStage::Source,
                Setting::S3Nodes
                | Setting::S3InputBytes
                | Setting::S3Steps
                | Setting::S3RationalBits
                | Setting::S3DecimalLiteralScale
                | Setting::S3DecimalLiteralScaleTotal => SpineStage::Check,
                Setting::S3DecimalScale
                | Setting::EnvironmentAncestorSteps
                | Setting::EnvironmentSteps
                | Setting::IdentityInputBytes => SpineStage::Assembly,
                Setting::ModelDeclarationRecords
                | Setting::ModelSequenceMaximum
                | Setting::ModelDerivationFacts
                | Setting::ModelEffectiveDeclarations
                | Setting::ModelDispatchCandidates
                | Setting::ModelSteps
                | Setting::ModelAncestorSteps
                | Setting::ModelFamilySteps
                | Setting::DependencyLibraries
                | Setting::DependencyImportEdges
                | Setting::DependencySourceBytes
                | Setting::LibraryDefinitions
                | Setting::LibraryDependencyEdges
                | Setting::LibraryArtifactBytes
                | Setting::LibrarySingleArtifactBytes
                | Setting::IntakeInputBytes
                | Setting::I2InputBytes
                | Setting::I2Nodes
                | Setting::I2Edges
                | Setting::I2Occurrences
                | Setting::I2Diagnostics
                | Setting::I2NativeJoinStorage
                | Setting::I2ReadStorageBytes => SpineStage::Intake,
                // Limits of operations outside the front-end compile: no
                // front-end refusal carries one, so they name no stage of it.
                // The `temporal_evidence.*` ceilings are of this kind: a
                // temporal evidence call reports them as `Incomplete` (FR-523),
                // and the spec gives them no compile stage (FR-255), so the
                // arm only completes this exhaustive match.
                Setting::AdmissionPopulationMembers
                | Setting::AdmissionSteps
                | Setting::AdmissionAncestorSteps
                | Setting::ObservationInputBytes
                | Setting::ObservationObjects
                | Setting::ObservationValues
                | Setting::ReplayInputBytes
                | Setting::ExploreStates
                | Setting::ExploreTransitions
                | Setting::ModelCheckMaxStates
                | Setting::ModelCheckMaxTransitions
                | Setting::ModelCheckNativePrepareWorkUnits
                | Setting::ModelCheckNativePrepareCodeBytes
                | Setting::ModelCheckNativeExecutionCandidateTileRows
                | Setting::ModelCheckNativeExecutionCandidateTileBytes
                | Setting::ModelCheckNativeExecutionStagedOutputSlots
                | Setting::ModelCheckNativeExecutionStagedOutputBytes
                | Setting::ModelCheckNativeExecutionMergeWorkspaceBytes
                | Setting::ModelCheckNativeExecutionParentTaskDescriptors
                | Setting::ModelCheckMaxAutomatonStates
                | Setting::ModelCheckWitnessSamples
                | Setting::ModelCheckMaxWalkSteps
                | Setting::ModelCheckMaxWitnessSet
                | Setting::ModelCheckMaxRelationTuples
                | Setting::ModelCheckMaxLiveInstances
                | Setting::ModelCheckMaxStoreBuffer
                | Setting::ModelCheckMaxMessages
                | Setting::ModelCheckSpillMemoryCeilingBytes
                | Setting::ExpansionMaxCandidates
                | Setting::MonitorMaxWindowValues
                | Setting::MonitorRetainedPositions
                | Setting::MonitorRetainedIdentities
                | Setting::MonitorMaxActivations
                | Setting::MonitorPreparationSteps
                | Setting::TaskProductMaxWork
                | Setting::MonitorPreparationStorage
                | Setting::TemporalEvidenceFormulaNodes
                | Setting::TemporalEvidenceInstances
                | Setting::TemporalEvidencePositions
                | Setting::TemporalEvidenceValuations
                | Setting::TemporalEvidenceCaptures
                | Setting::TemporalEvidenceSupport
                | Setting::TemporalEvidenceHistorySpan
                | Setting::TemporalEvidenceEvaluationSteps
                | Setting::TemporalEvidenceLineage
                | Setting::TemporalEvidenceVisited
                | Setting::TemporalEvidenceRequestBytes
                | Setting::TemporalEvidenceResultBytes
                | Setting::TemporalEvidenceMemberBytes
                | Setting::InspectMaxViewEntries
                | Setting::SimulationMaxSteps
                | Setting::ExactProbMaxStates
                | Setting::ExactProbMaxTransitions
                | Setting::ExactProbMaxAutomatonStates
                | Setting::ExactProbMaxIterations
                | Setting::ExactProbPrecisionBits
                | Setting::ExactProbMaxPrecisionBits
                | Setting::ExactProbMaxRationalBits
                | Setting::ExactProbMaxPolicyIterations
                | Setting::ExactProbMaxWitnessPaths
                | Setting::ExactProbMaxStateEdgeVisits
                | Setting::ExactProbMaxClocks
                | Setting::ExactProbMaxClockScale
                | Setting::ExactProbMaxClockCap
                | Setting::StatisticalMaxSamples
                | Setting::StatisticalMaxDraws
                | Setting::StatisticalMaxCycleSteps
                | Setting::StatisticalMaxSampleSteps
                | Setting::ZoneCheckMaxSymbolicStates
                | Setting::ZoneCheckMaxSymbolicTransitions
                | Setting::ZoneCheckMaxAutomatonStates
                | Setting::ZoneCheckMaxZoneBytes
                | Setting::ZoneCheckMaxCheckWork
                | Setting::AnalysisRetainedBytes
                | Setting::AnalysisPackingWorkspaceBytes
                | Setting::StorageCheckerBytes
                | Setting::StorageCacheBytes
                | Setting::StorageSessionBytes
                | Setting::StorageBuilderBytes
                | Setting::CertificateCheckMaxCertificateEdges
                | Setting::CertificateCheckMaxCertificateBytes
                | Setting::CertificateCheckMaxWorkingBytes
                | Setting::CertificateCheckMaxRank
                | Setting::ScheduleMaxDemandPoints
                | Setting::HybridMaxSolverSteps
                | Setting::HybridMaxSolverTime
                | Setting::SmtEncodingMaxConstants
                | Setting::SmtEncodingMaxApplications
                | Setting::SmtEncodingMaxMonitorAtoms
                | Setting::SmtEncodingMaxMonitorStates
                | Setting::SmtEncodingMaxCandidates
                | Setting::SmtEncodingMaxScriptBytes
                | Setting::SmtMaxSolverSteps
                | Setting::SmtMaxSolverTime
                | Setting::PlanSearchMaxStates
                | Setting::PlanSearchMaxCertificateEntries
                | Setting::PlanSearchMaxStateKeyBytes
                | Setting::ProgressCoveredPositions => SpineStage::Emit,
            },
        }
    }

    /// The region of the unit this refusal concerns, when its stage records
    /// one.
    #[implements("FR-356-AC-14")]
    pub fn region(&self) -> Option<&SourceRegion> {
        match self.dependency_leaf() {
            Self::CheckerRefusalCustody { graph } => graph.unit_refusal_region(),
            Self::UnitList(refusal) => refusal.region(),
            Self::Source(diagnostic) => diagnostic.region.as_ref(),
            Self::SourceDiagnostics { diagnostics } => diagnostics
                .first()
                .and_then(|diagnostic| diagnostic.region.as_ref()),
            Self::Forms { region, .. }
            | Self::Intake { region, .. }
            | Self::Profile { region, .. }
            | Self::Import { region, .. } => region.as_ref(),
            Self::Assembly { refusal } => refusal.regions().first().and_then(Option::as_ref),
            Self::Check { refusals } => refusals.first_region(),
            Self::Dependency { .. } => unreachable!("dependency_leaf removes dependency wrappers"),
            Self::Emit(_, region) => region.as_ref(),
            Self::CanonicalIdentity(_) => None,
            Self::Limit(limit) => match limit.locus() {
                Some(Locus::Region(region)) => Some(region),
                Some(_) | None => None,
            },
            Self::OperationClause { .. }
            | Self::TypeInvariant { .. }
            | Self::DependencyInput(_)
            | Self::Extension(_)
            | Self::Link(_)
            | Self::Omitted(_) => None,
        }
    }

    /// The offending parameter's own imported origin. An outer `Some`
    /// identifies this refusal even when the parameter has no origin.
    pub fn unbounded_parameter_origin(
        &self,
    ) -> Option<Option<&fsl_semantics::check::PlanParameterOrigin>> {
        let Self::Check { refusals } = self else {
            return None;
        };
        refusals.iter().find_map(|refusal| match &*refusal.cause {
            CheckCause::PlanUnboundedParameter { origin, .. } => Some(origin.as_deref()),
            _ => None,
        })
    }

    /// The first check cause's imported path, source identity and coordinates.
    /// An outer `Some` identifies an imported subject even without coordinates;
    /// absence must not be replaced with the selecting program's region.
    #[implements("FSpec-FR-151-AC-9", "FSpec-FR-047-AC-4")]
    pub fn imported_check_origin(
        &self,
    ) -> Option<Option<(&str, &str, fsl_foundation::SourceCoordinates)>> {
        let Self::Check { refusals } = self else {
            return None;
        };
        checked_imported_origin(&refusals.head().refusal)
    }

    /// Project every retained cause as an outcome diagnostic in source or
    /// intake, assembly or checker order.
    #[implements("FSpec-FR-151-AC-9", "FSpec-FR-047-AC-4")]
    pub fn outcome_diagnostics(&self) -> Vec<crate::outcome::OutcomeDiagnostic> {
        use crate::outcome::{OutcomeDiagnostic, OutcomeLocus};

        match self {
            Self::SourceDiagnostics { diagnostics } => diagnostics
                .iter()
                .map(OutcomeDiagnostic::project_source_diagnostic)
                .collect(),
            Self::Intake { refusal, region } => match &refusal.cause {
                UnitIntakeCause::Refused(refusals) => refusals
                    .iter()
                    .map(|entry| {
                        OutcomeDiagnostic::new(
                            Some(entry.cause.as_str()),
                            entry.code.as_str(),
                            region.as_ref().map(OutcomeLocus::of_region),
                            intake_entry_message(&refusal.alias, entry),
                        )
                        .with_selection(MissingSelection::of_model_refusal(entry))
                    })
                    .collect(),
                _ => vec![OutcomeDiagnostic::from_compile_refusal(self)],
            },
            Self::Assembly { refusal } => refusal
                .iter()
                .map(|pair| {
                    let error = pair.first();
                    let region = pair.second();
                    OutcomeDiagnostic::new(
                        Some(error.cause.catalog_code().cause()),
                        error.cause.code().as_str(),
                        region.as_ref().map(OutcomeLocus::of_region),
                        assembly_error_message(&error.cause),
                    )
                    .with_selection(MissingSelection::of_assembly_cause(&error.cause))
                })
                .collect(),
            Self::Check { refusals }
                if refusals.len() > 1
                    || refusals
                        .iter()
                        .any(|refusal| checked_imported_origin(refusal).is_some()) =>
            {
                refusals
                    .iter()
                    .map(|located| checked_diagnostic(&located.refusal, located.region.as_ref()))
                    .collect()
            }
            _ => vec![OutcomeDiagnostic::from_compile_refusal(self)],
        }
    }
}

/// Internal operations on [`CompileRefusal`] used by higher replay layers.
#[doc(hidden)]
pub trait CompileRefusalExt: Sized {
    /// Whether this refusal is closure-level (ADR-015 D-1): the top-level
    /// compile reports it unwrapped, wherever in the closure it arose.
    fn is_closure_level(&self) -> bool;
}

impl CompileRefusalExt for CompileRefusal {
    fn is_closure_level(&self) -> bool {
        matches!(
            self,
            Self::DependencyInput(_)
                | Self::Import {
                    refusal: ImportRefusal::Cycle { .. },
                    ..
                }
        )
    }
}

/// FR-480's pre-S3 refusal from validating a supplied source-unit list.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum UnitListRefusal {
    /// The package supplied no source units.
    #[error("invalid_package/invalid-value: a source-unit list must not be empty")]
    Empty,
    /// Two request positions name the same source owner.
    #[error(
        "invalid_package/conflicting-definition: source units at positions {first} and {second} share owner {authority}/{identity}"
    )]
    DuplicateOwner {
        /// Earlier request position.
        first: usize,
        /// Later request position.
        second: usize,
        /// Shared authority.
        authority: String,
        /// Shared identity.
        identity: String,
    },
    /// A supplied library source has the owner of a source unit.
    #[error(
        "invalid_package/conflicting-definition: library {library} shares source owner {authority}/{identity} with unit {unit}"
    )]
    LibraryOwner {
        /// Request position of the unit.
        unit: usize,
        /// Supplied library identity.
        library: String,
        /// Shared authority.
        authority: String,
        /// Shared identity.
        identity: String,
    },
    /// Unit headers disagree on language, edition, or ordered profile identities.
    #[error(
        "invalid_package/conflicting-definition: headers of {first_unit:?} ({first_header:?}) and {second_unit:?} ({second_header:?}) differ"
    )]
    HeaderConflict {
        /// Identity of the first unit.
        first_unit: Box<SourceIdentity>,
        /// Header span in the first unit.
        first_header: Span,
        /// Identity of the conflicting unit.
        second_unit: Box<SourceIdentity>,
        /// Header span in the conflicting unit.
        second_header: Span,
        /// Region of the conflicting unit's header.
        region: Option<SourceRegion>,
    },
    /// A native declaration name is repeated across distinct units.
    #[error(
        "ambiguous_declaration/ambiguous-name: `{name}` is declared at unit {first_unit:?} ({first_span:?}) and unit {second_unit:?} ({second_span:?})"
    )]
    DuplicateName {
        /// The repeated declared spelling.
        name: String,
        /// Identity of the unit holding the first declaration.
        first_unit: Box<SourceIdentity>,
        /// Span of the first declaration in its source.
        first_span: Span,
        /// Identity of the unit holding the later declaration.
        second_unit: Box<SourceIdentity>,
        /// Span of the later declaration in its source.
        second_span: Span,
    },
    /// An import names another supplied unit instead of a library.
    #[error(
        "missing_import/missing-selection: import `{identity}` at {region:?} names sibling unit {unit:?} but no library is supplied"
    )]
    SiblingImport {
        /// The import identity that matches a sibling unit.
        identity: String,
        /// Identity of the sibling unit.
        unit: Box<SourceIdentity>,
        /// Region of the import identity in the importing unit.
        region: Option<SourceRegion>,
    },
}

impl UnitListRefusal {
    /// Catalog code for the refusal.
    pub fn code(&self) -> Code {
        match self {
            Self::Empty
            | Self::DuplicateOwner { .. }
            | Self::LibraryOwner { .. }
            | Self::HeaderConflict { .. } => Code::InvalidPackage,
            Self::DuplicateName { .. } => Code::AmbiguousDeclaration,
            Self::SiblingImport { .. } => Code::MissingImport,
        }
    }

    /// Catalog cause for the refusal.
    pub fn cause(&self) -> Option<&'static str> {
        Some(match self {
            Self::Empty => "invalid-value",
            Self::DuplicateOwner { .. }
            | Self::LibraryOwner { .. }
            | Self::HeaderConflict { .. } => "conflicting-definition",
            Self::DuplicateName { .. } => "ambiguous-name",
            Self::SiblingImport { .. } => "missing-selection",
        })
    }

    /// Source region carried by a refusal, when it identifies an offending
    /// unit header or import.
    pub fn region(&self) -> Option<&SourceRegion> {
        match self {
            Self::HeaderConflict { region, .. } | Self::SiblingImport { region, .. } => {
                region.as_ref()
            }
            Self::Empty
            | Self::DuplicateOwner { .. }
            | Self::LibraryOwner { .. }
            | Self::DuplicateName { .. } => None,
        }
    }
}

/// The catalogued cause of a model whose package the request omits.
const MISSING_SELECTION_CAUSE: &str = "missing-selection";

/// A dependency path written `a -> b -> c`.
fn display_path(path: &[LibraryName]) -> String {
    path.iter()
        .map(LibraryName::as_str)
        .collect::<Vec<_>>()
        .join(" -> ")
}

/// Which source of a compile a [`DependencyInputRefusal`] names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SourceHolder {
    /// The unit being compiled.
    Unit,
    /// The supplied library of this identity.
    Library(LibraryName),
}

/// Why a dependency input was refused (ADR-015 D-1), naming both offending
/// libraries or the empty field. Closure-level: the compile reports it
/// unwrapped and at no source region.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum DependencyInputRefusal {
    /// A library is supplied under the empty identity
    /// (`invalid_identifier`, [`HostCause::SelectionIdentity`]).
    #[error("invalid_identifier: a library from source {} has an empty identity", .labels.identity)]
    EmptyIdentity {
        /// The library's source labels.
        labels: Box<SourceIdentity>,
    },
    /// Two libraries are supplied under one identity
    /// (`invalid_package`/`conflicting-definition`).
    #[error(
        "invalid_package/conflicting-definition: {identity} is supplied from {} and from {}",
        .first.identity,
        .second.identity
    )]
    DuplicateIdentity {
        /// The identity supplied twice.
        identity: LibraryName,
        /// The first library's source labels.
        first: Box<SourceIdentity>,
        /// The second library's source labels.
        second: Box<SourceIdentity>,
    },
    /// A library's source has the authority and identity of the unit's or
    /// of another library's source: one owner per compile (ADR-013 O-04)
    /// (`invalid_package`/`conflicting-definition`).
    #[error(
        "invalid_package/conflicting-definition: the library {second} has the source owner {authority}/{identity} of {}",
        match .first { SourceHolder::Unit => "the unit".to_owned(), SourceHolder::Library(name) => format!("the library {name}") }
    )]
    SharedOwner {
        /// The source that holds the owner first.
        first: SourceHolder,
        /// The library whose source repeats it.
        second: LibraryName,
        /// The shared source authority.
        authority: String,
        /// The shared source identity.
        identity: String,
    },
    /// An internal-list value names no supplied library.
    #[error("invalid_request: refinement_internals names unsupplied library {identity}")]
    UnknownRefinementInternals {
        /// The unmatched library identity.
        identity: String,
    },
    /// A caller-selected division law names no supplied library.
    #[error("invalid_request: integer_division names unsupplied library {identity}")]
    UnknownIntegerDivision {
        /// The unmatched library identity.
        identity: String,
    },
    /// A multi-source library was supplied without any source units.
    #[error("invalid_package/invalid-value: library {identity} has no source units")]
    EmptyLibraryUnits {
        /// The library identity.
        identity: String,
    },
    /// A unit listed for a library declares a different library identity.
    #[error(
        "invalid_package/conflicting-definition: source {} is listed under library {library} but declares {declared}",
        .source_labels.identity
    )]
    LibraryIdentityMismatch {
        /// The library identity whose source list contains the unit.
        library: LibraryName,
        /// The library identity declared by the source list entry.
        declared: String,
        /// The mismatched unit's source labels.
        source_labels: Box<SourceIdentity>,
    },
}

impl DependencyInputRefusal {
    /// The catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::EmptyIdentity { .. } => Code::InvalidIdentifier,
            Self::DuplicateIdentity { .. }
            | Self::SharedOwner { .. }
            | Self::LibraryIdentityMismatch { .. } => Code::InvalidPackage,
            Self::EmptyLibraryUnits { .. } => Code::InvalidPackage,
            Self::UnknownRefinementInternals { .. } => Code::InvalidRequest,
            Self::UnknownIntegerDivision { .. } => Code::InvalidRequest,
        }
    }

    /// The host cause of an `invalid_identifier` refusal.
    pub fn host_cause(&self) -> Option<HostCause> {
        match self {
            Self::EmptyIdentity { .. } => Some(HostCause::SelectionIdentity),
            Self::DuplicateIdentity { .. }
            | Self::SharedOwner { .. }
            | Self::LibraryIdentityMismatch { .. }
            | Self::EmptyLibraryUnits { .. } => None,
            Self::UnknownRefinementInternals { .. } | Self::UnknownIntegerDivision { .. } => {
                Some(HostCause::SelectionIdentity)
            }
        }
    }

    /// The catalog cause of an `invalid_package` refusal.
    pub fn cause(&self) -> Option<&'static str> {
        match self {
            Self::DuplicateIdentity { .. }
            | Self::SharedOwner { .. }
            | Self::LibraryIdentityMismatch { .. } => Some("conflicting-definition"),
            Self::EmptyLibraryUnits { .. } => Some("invalid-value"),
            Self::EmptyIdentity { .. }
            | Self::UnknownRefinementInternals { .. }
            | Self::UnknownIntegerDivision { .. } => None,
        }
    }
}

/// Why the S4 source resolution refused an `import` (ADR-015 D-1).
#[derive(Debug, thiserror::Error)]
pub enum ImportRefusal {
    /// Step 1: the import names a library whose compile is in progress
    /// (`invalid_package`/`definition-cycle`). Closure-level.
    #[error("invalid_package/definition-cycle: {}", display_path(.path))]
    Cycle {
        /// The identity path, from the library the cycle returns to, back
        /// to it.
        path: Vec<LibraryName>,
    },
    /// Step 3: no library is supplied under the import's identity
    /// (`missing_import`/`missing-selection`).
    #[error("missing_import/missing-selection: no library is supplied as {identity}")]
    MissingSelection {
        /// The identity the import names.
        identity: LibraryName,
    },
    /// Step 4: charging the import graph reached a [`DependencyLimits`](crate::limits::spine_limits::DependencyLimits)
    /// ceiling, naming the limit kind, bound, counter and setting
    /// (`stage_limit_exceeded`, FR-099).
    #[error("{0}")]
    Limit(LimitExceeded),
    /// An import names the empty identity, which the parser never admits:
    /// a broken invariant (`runtime_invariant`).
    #[error("runtime_invariant: an admitted import names the empty library identity")]
    UnnamedImport,
    /// Step 5: the I2 read of the library's emitted bytes built no import
    /// view.
    #[error("the I2 read of {identity} refused: {refusal}")]
    View {
        /// The library identity.
        identity: LibraryName,
        /// The read's refusal or reached ceiling.
        refusal: Box<ImportViewRefusal>,
    },
}

impl ImportRefusal {
    /// The catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::Cycle { .. } => Code::InvalidPackage,
            Self::MissingSelection { .. } => Code::MissingImport,
            Self::Limit(_) => Code::StageLimitExceeded,
            Self::UnnamedImport => Code::RuntimeInvariant,
            Self::View { refusal, .. } => refusal.code(),
        }
    }

    /// The catalog cause, where the catalog names one.
    pub fn cause(&self) -> Option<&'static str> {
        match self {
            Self::Cycle { .. } => Some("definition-cycle"),
            Self::MissingSelection { .. } => Some("missing-selection"),
            Self::Limit(limit) => Some(limit.kind().catalog_cause()),
            Self::UnnamedImport => None,
            Self::View { .. } => None,
        }
    }
}
