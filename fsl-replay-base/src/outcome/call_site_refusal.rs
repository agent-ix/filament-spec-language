// SPDX-License-Identifier: AGPL-3.0-or-later
//! Why a call site was not named: [`CallSiteRefusal`] and the names a
//! selection spells. The spine's `call_site` produces it; the outcome
//! diagnostic reads it.

use filament_exact::{Identifier, Stop};
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::source::provenance::SourceRegion;
use fsl_foundation::stop_record::StopRecord;
use fsl_foundation::{Code, PopulationRef, QualifiedName};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;

use crate::outcome::front_end_refusal::{intake_message, CompileRefusal, DependencyInputRefusal};
use crate::proof_result::{DeclineCode, ProofRefusalCause, TerminalValue};
use crate::shared_wire::diagnostic::stop_record_catalog;

/// A function a library declares: the `library` the unit imports by its
/// [`LibraryName`] (ADR-015 D-3) and the `function`'s [`Identifier`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImportedFunctionName {
    /// The library, as the unit's `import` names it.
    pub library: LibraryName,
    /// The function the library declares.
    pub function: Identifier,
}

impl std::fmt::Display for ImportedFunctionName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}::{}", self.library.as_str(), self.function.as_str())
    }
}

/// A state field `M::T.f`: the `model` alias `M`, an object type `T` of
/// that model, and a field `f` of `T`'s effective attribute set, declared
/// by `T` or inherited from a supertype.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FieldName {
    /// The model alias `M`.
    pub model: Identifier,
    /// The object type `T` the field is named through.
    pub object: Identifier,
    /// The field `f`.
    pub field: Identifier,
}

impl std::fmt::Display for FieldName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}::{}.{}",
            self.model.as_str(),
            self.object.as_str(),
            self.field.as_str()
        )
    }
}

/// A state clause of the unit, by its declared name: the name FR-106's
/// `ClauseSelection` and a state-clause counterexample name it by.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseName(pub Identifier);

impl std::fmt::Display for ClauseName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0.as_str())
    }
}

/// FR-115: the operation a `Frame` selection names, `M::T::op`: model
/// alias `M`, object type `T` and operation `op`, as FR-104 spells a
/// clause's operation. [`SourceCheckedGraph::resolve_operation`](fsl_semantics::check::SourceCheckedGraph::resolve_operation) resolves it once
/// against the compiled package.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperationName {
    /// The model alias `M`.
    pub model: Identifier,
    /// The object type `T`.
    pub object: Identifier,
    /// The operation `op`.
    pub operation: Identifier,
}

impl std::fmt::Display for OperationName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}::{}::{}",
            self.model.as_str(),
            self.object.as_str(),
            self.operation.as_str()
        )
    }
}

/// Why `call_site` named no call site.
#[derive(Debug, thiserror::Error)]
pub enum CallSiteRefusal {
    /// The unit's own source did not compile: S1, S2, a header profile, the
    /// assembler, the checker, the link step or the emitter refused it.
    /// Carries the refusal's catalog code and rendered message; the stage
    /// and region detail live only in `fsl_replay::spine`, which this
    /// facade does not expose.
    #[error("the source did not compile: {message}")]
    Compile {
        /// The compile refusal's catalog code.
        code: Code,
        /// The compile refusal's rendered message.
        message: String,
        /// The refusal's catalog cause, `None` when it names none.
        cause: Option<&'static str>,
        /// FR-286 "Missing selections": the kind of thing a `missing_import`
        /// refusal says is missing.
        selection: Option<crate::outcome::hint::MissingSelection>,
        /// The region the spine's `CompileRefusal` names for its first
        /// refusal (FR-121), or `None` when it names none. A check refusal
        /// located at an expression spans exactly that expression's bytes.
        region: Option<SourceRegion>,
    },
    /// A `model` declaration of the unit selects a domain package that the
    /// supplied `packages` do not admit (I1).
    #[error("domain package intake refused `model {alias}`: {message}")]
    ModelIntake {
        /// The `model` declaration's alias.
        alias: String,
        /// The intake refusal's catalog code.
        code: Code,
        /// The intake refusal's rendered message.
        message: String,
        /// The refusal's catalog cause, `None` when it names none.
        cause: Option<&'static str>,
        /// FR-286 "Missing selections": the kind of thing a `missing_import`
        /// refusal says is missing.
        selection: Option<crate::outcome::hint::MissingSelection>,
    },
    /// The supplied `dependencies` refused against the unit: a library
    /// shares the unit's source owner (ADR-013 O-04).
    #[error("the dependency input refused: {0}")]
    DependencyInput(DependencyInputRefusal),
    /// One of the unit's own `import`s did not resolve against the supplied
    /// `dependencies` (ADR-015 D-1): no library is supplied under its
    /// identity, its version or digest disagrees, or the imports form a
    /// cycle or a diamond. Carries the resolution's catalog code and
    /// rendered message.
    #[error("{message}")]
    Import {
        /// The import resolution refusal's catalog code.
        code: Code,
        /// The import resolution refusal's rendered message.
        message: String,
        /// The refusal's catalog cause, `None` when it names none.
        cause: Option<&'static str>,
        /// FR-286 "Missing selections": the kind of thing a `missing_import`
        /// refusal says is missing.
        selection: Option<crate::outcome::hint::MissingSelection>,
    },
    /// A supplied library, resolved through the unit's imports, did not
    /// compile.
    #[error("the library {} refused: {message}", display_path(.path))]
    Dependency {
        /// The library identities from the unit's import down to the
        /// library that refused, that library last.
        path: Vec<LibraryName>,
        /// The library's own refusal's catalog code.
        code: Code,
        /// The library's own refusal's rendered message.
        message: String,
        /// The refusal's catalog cause, `None` when it names none.
        cause: Option<&'static str>,
        /// FR-286 "Missing selections": the kind of thing a `missing_import`
        /// refusal says is missing.
        selection: Option<crate::outcome::hint::MissingSelection>,
    },
    /// `selection` names no function of the compiled `package`. Never a
    /// bare `QualifiedName` (FR-088-AC-6, TC-258): paired with the package
    /// it was looked up in, mirroring `ReplayRefusal::UnknownFunction`.
    #[error(
        "missing_declaration/missing-name: package {package} declares no function {selection}",
        selection = .selection.render_dotted()
    )]
    UnknownFunction {
        /// The name `call_site` was given.
        selection: QualifiedName,
        /// The compiled package's name.
        package: LibraryName,
    },
    /// `selection` names no operation frame of the compiled `package`: its
    /// model alias or object type does not resolve, the operation resolves
    /// to no single operation, or no clause or attempt of the unit names it
    /// (FR-105 emits no frame for it). Paired with the package, as
    /// [`Self::UnknownFunction`] is (FR-088-AC-6).
    #[error(
        "missing_declaration/missing-name: package {package} holds no operation frame {selection}"
    )]
    UnknownOperation {
        /// The operation `call_site` was given.
        selection: OperationName,
        /// The compiled package's name.
        package: LibraryName,
    },
    /// `selection`'s owner `T` names a declaration of the compiled `package`
    /// that is not an object type, a process or a state machine (a record
    /// value type, an event type, a persistence interface, an enum, a
    /// population, ...), so it declares no operation (FR-121). Mirrors FSpec
    /// FR-323's refusal of such a `frame_operation.object`. Paired with the
    /// package, as [`Self::UnknownFunction`] is (FR-088-AC-6).
    #[error(
        "invalid_model_binding/malformed-declaration: package {package} declares {selection}'s owner as no object type, process or state machine"
    )]
    NotAnOperationOwner {
        /// The operation `call_site` was given.
        selection: OperationName,
        /// The compiled package's name.
        package: LibraryName,
    },
    /// `selection`'s operation name resolves, in its owner's effective view,
    /// to declarations of two supertypes neither of which hides the other
    /// (FSpec FR-342). Decided before the operation's frame is looked for,
    /// so an ambiguous name is never an [`Self::UnknownOperation`]. Paired
    /// with the package, as [`Self::UnknownFunction`] is (FR-088-AC-6).
    #[error(
        "ambiguous_declaration/ambiguous-name: package {package} exposes operation {selection} through two supertypes"
    )]
    AmbiguousOperation {
        /// The operation `call_site` was given.
        selection: OperationName,
        /// The compiled package's name.
        package: LibraryName,
    },
    /// `selection` names no state clause of the compiled `package`. Paired
    /// with the package, as [`Self::UnknownFunction`] is (FR-088-AC-6).
    #[error(
        "missing_declaration/missing-name: package {package} declares no state clause {selection}"
    )]
    UnknownClause {
        /// The clause name `call_site` was given.
        selection: ClauseName,
        /// The compiled package's name.
        package: LibraryName,
    },
    /// `selection` names no state field of the compiled `package`: its model
    /// alias or object type does not resolve, or the object type's
    /// effective attribute set has no field of that name. Paired with the
    /// package, as [`Self::UnknownFunction`] is (FR-088-AC-6).
    #[error("missing_declaration/missing-name: package {package} declares no field {selection}")]
    UnknownField {
        /// The field `call_site` was given.
        selection: FieldName,
        /// The compiled package's name.
        package: LibraryName,
    },
    /// `selection` names no population of the compiled `package`: its model
    /// alias does not resolve, or its domain package declares no population
    /// of that artifact id. Paired with the package, as
    /// [`Self::UnknownFunction`] is (FR-088-AC-6).
    #[error(
        "missing_declaration/missing-name: package {package} declares no population {selection}"
    )]
    UnknownPopulation {
        /// The population `call_site` was given.
        selection: PopulationRef,
        /// The compiled package's name.
        package: LibraryName,
    },
    /// `selection` names a library that no `import` of the unit names: one
    /// supplied but imported by nothing, imported only through another
    /// library, or not supplied. Paired with the unit's compiled package, as
    /// [`Self::UnknownFunction`] is; the pair ADR-015 D-1 step 3 gives an
    /// import no supplied library selects.
    #[error("missing_import/missing-selection: package {package} imports no library {}", .selection.library)]
    UnknownImport {
        /// The imported function `call_site` was given.
        selection: ImportedFunctionName,
        /// The unit's compiled package name.
        package: LibraryName,
    },
    /// `selection`'s library declares no function of that name. Paired with
    /// the library's package name.
    #[error(
        "missing_declaration/missing-name: package {package} declares no function {selection}"
    )]
    UnknownImportedFunction {
        /// The imported function `call_site` was given.
        selection: ImportedFunctionName,
        /// The library's package name.
        package: LibraryName,
    },
    /// `selection`'s function has a parameter or result type that is not
    /// package-independent, so ADR-015 D-5 refuses a use of it as an
    /// imported name. Paired with the library's package name.
    #[error(
        "ill_typed/operator-ineligible: package {package} function {selection} has a package-dependent signature"
    )]
    NotImportable {
        /// The imported function `call_site` was given.
        selection: ImportedFunctionName,
        /// The library's package name.
        package: LibraryName,
    },
    /// A broken invariant: the compiled package's own function node for a
    /// selected function is not itself a function node, or its parameter
    /// count does not match its checked signature, or a declared parameter
    /// or clause name is not itself a valid `Identifier`, or an operation's
    /// declaring object is no declaration of the selected model alias.
    #[error("internal fault in {}: {}", .0.stage(), .0.invariant())]
    Fault(InternalFault),
    /// A bound, deadline or cancellation stopped the search for the call
    /// site. It is no refusal of the request and no verdict (R7).
    #[error("the call-site search stopped")]
    Stopped(Box<StopRecord>),
    /// The kernel stopped call-site selection without a portable route stop
    /// record. Keep the original kernel stop intact through the caller.
    #[error("the kernel stopped call-site selection: {0:?}")]
    KernelStop(Stop),
}

impl CallSiteRefusal {
    /// The catalog code of this refusal, from the closed catalog
    /// `ReplayRefusal::code` draws on: the same code `replay`
    /// gives the same refusal. A compile, intake, import or library refusal
    /// keeps the code of the refusal it was built from, as
    /// `ReplayRefusal::Recompile` does.
    #[implements("FR-121-AC-17", "FR-277-AC-4")]
    pub fn code(&self) -> Code {
        match self {
            Self::Compile { code, .. }
            | Self::ModelIntake { code, .. }
            | Self::Import { code, .. }
            | Self::Dependency { code, .. } => *code,
            Self::DependencyInput(refusal) => refusal.code(),
            Self::UnknownFunction { .. }
            | Self::UnknownOperation { .. }
            | Self::UnknownClause { .. }
            | Self::UnknownField { .. }
            | Self::UnknownPopulation { .. }
            | Self::UnknownImportedFunction { .. } => Code::MissingDeclaration,
            Self::UnknownImport { .. } => Code::MissingImport,
            Self::NotImportable { .. } => Code::IllTyped,
            Self::NotAnOperationOwner { .. } => Code::InvalidModelBinding,
            Self::AmbiguousOperation { .. } => Code::AmbiguousDeclaration,
            Self::Fault(_) => Code::RuntimeInvariant,
            Self::Stopped(record) => stop_record_catalog(record).0,
            Self::KernelStop(stop) => crate::shared_wire::diagnostic::kernel_stop_catalog(stop).0,
        }
    }

    /// The catalog cause under [`Self::code`], where the refusal names one.
    #[implements("FR-121-AC-17", "FR-277-AC-4")]
    pub fn cause(&self) -> Option<&'static str> {
        match self {
            Self::DependencyInput(refusal) => refusal.cause(),
            Self::UnknownFunction { .. }
            | Self::UnknownOperation { .. }
            | Self::UnknownClause { .. }
            | Self::UnknownField { .. }
            | Self::UnknownPopulation { .. }
            | Self::UnknownImportedFunction { .. } => Some("missing-name"),
            Self::UnknownImport { .. } => Some("missing-selection"),
            Self::NotImportable { .. } => Some("operator-ineligible"),
            Self::NotAnOperationOwner { .. } => Some("malformed-declaration"),
            Self::AmbiguousOperation { .. } => Some("ambiguous-name"),
            Self::Compile { cause, .. }
            | Self::ModelIntake { cause, .. }
            | Self::Import { cause, .. }
            | Self::Dependency { cause, .. } => *cause,
            Self::Fault(_) => None,
            Self::Stopped(record) => Some(stop_record_catalog(record).1),
            Self::KernelStop(stop) => {
                Some(crate::shared_wire::diagnostic::kernel_stop_catalog(stop).1)
            }
        }
    }

    /// FR-286 "Missing selections": the kind of thing a
    /// `missing_import`/`missing-selection` refusal says is missing, `None`
    /// for every other refusal.
    pub fn selection(&self) -> Option<crate::outcome::hint::MissingSelection> {
        match self {
            Self::UnknownImport { .. } => {
                Some(crate::outcome::hint::MissingSelection::UnimportedLibrary)
            }
            Self::Compile { selection, .. }
            | Self::ModelIntake { selection, .. }
            | Self::Import { selection, .. }
            | Self::Dependency { selection, .. } => *selection,
            _ => None,
        }
    }
}

impl From<CompileRefusal> for CallSiteRefusal {
    /// Sort a spine compile refusal by whose input it concerns: the unit's
    /// own source, the domain packages, the dependency input, an import, or
    /// a supplied library.
    fn from(refusal: CompileRefusal) -> Self {
        let code = refusal.code();
        let cause = refusal.cause();
        let selection = refusal.selection();
        match refusal {
            CompileRefusal::Intake { refusal, .. } => Self::ModelIntake {
                message: intake_message(&refusal.cause),
                alias: refusal.alias,
                code,
                cause,
                selection,
            },
            CompileRefusal::DependencyInput(input) => Self::DependencyInput(input),
            CompileRefusal::UnitList(refusal) => Self::Compile {
                code,
                cause,
                selection,
                region: refusal.region().cloned(),
                message: refusal.to_string(),
            },
            CompileRefusal::Import { refusal, .. } => Self::Import {
                code,
                cause,
                selection,
                message: refusal.to_string(),
            },
            CompileRefusal::Dependency { path, refusal } => Self::Dependency {
                path,
                code,
                cause,
                selection,
                message: refusal.to_string(),
            },
            refusal @ (CompileRefusal::Source(_)
            | CompileRefusal::SourceDiagnostics { .. }
            | CompileRefusal::Forms { .. }
            | CompileRefusal::OperationClause { .. }
            | CompileRefusal::TypeInvariant { .. }
            | CompileRefusal::Profile { .. }
            | CompileRefusal::Extension(_)
            | CompileRefusal::Assembly { .. }
            | CompileRefusal::Check { .. }
            | CompileRefusal::CheckerRefusalCustody { .. }
            | CompileRefusal::Link(_)
            | CompileRefusal::Emit(..)
            | CompileRefusal::CanonicalIdentity(_)
            | CompileRefusal::Limit(_)
            | CompileRefusal::Omitted(_)) => Self::Compile {
                code,
                cause,
                selection,
                region: refusal.region().cloned(),
                message: refusal.to_string(),
            },
        }
    }
}

/// A dependency path written `a -> b -> c`.
fn display_path(path: &[LibraryName]) -> String {
    path.iter()
        .map(LibraryName::as_str)
        .collect::<Vec<_>>()
        .join(" -> ")
}

/// FR-121's call-site-refusal row, for a refusal before any backend run: the
/// obligation's own input is refused, so a non-fault refusal settles
/// `Declined` with cause `InvalidInput` and the refusal's own code
/// ([`CallSiteRefusal::code`]); [`CallSiteRefusal::Fault`] settles
/// [`TerminalValue::Failed`], so a defect stays a tool failure. A stop settles
/// `incomplete` with its stop record: no verdict.
impl From<&CallSiteRefusal> for TerminalValue {
    #[implements("FR-121-AC-17", "FR-277-AC-4")]
    fn from(refusal: &CallSiteRefusal) -> Self {
        match refusal {
            CallSiteRefusal::Fault(_) => Self::Failed,
            CallSiteRefusal::Stopped(record) => {
                Self::Incomplete(crate::result::terminal_data::IncompleteCause::Stopped {
                    stop: record.clone(),
                })
            }
            CallSiteRefusal::KernelStop(stop) => Self::Incomplete(
                crate::result::terminal_data::IncompleteCause::KernelStopped(stop.clone()),
            ),
            CallSiteRefusal::Compile { .. }
            | CallSiteRefusal::ModelIntake { .. }
            | CallSiteRefusal::DependencyInput(_)
            | CallSiteRefusal::Import { .. }
            | CallSiteRefusal::Dependency { .. }
            | CallSiteRefusal::UnknownFunction { .. }
            | CallSiteRefusal::UnknownOperation { .. }
            | CallSiteRefusal::NotAnOperationOwner { .. }
            | CallSiteRefusal::AmbiguousOperation { .. }
            | CallSiteRefusal::UnknownClause { .. }
            | CallSiteRefusal::UnknownField { .. }
            | CallSiteRefusal::UnknownPopulation { .. }
            | CallSiteRefusal::UnknownImport { .. }
            | CallSiteRefusal::UnknownImportedFunction { .. }
            | CallSiteRefusal::NotImportable { .. } => Self::Declined {
                cause: ProofRefusalCause::InvalidInput,
                code: DeclineCode::Fsl(refusal.code()),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use filament_exact::{Needed, PhysicalStop, Stop};
    use ix_trace_rs::trace;

    use super::CallSiteRefusal;
    use crate::proof_result::TerminalValue;
    use crate::result::terminal_data::IncompleteCause;

    #[trace("FR-069-AC-4", "FR-277-AC-4")]
    #[test]
    fn physical_call_site_stop_survives_terminal_conversion() {
        let stop = Stop::Physical(PhysicalStop::Capacity {
            requested: Needed::Exact(83),
        });
        let refusal = CallSiteRefusal::KernelStop(stop.clone());

        let TerminalValue::Incomplete(IncompleteCause::KernelStopped(actual)) =
            TerminalValue::from(&refusal)
        else {
            panic!("a physical stop remains incomplete and carries the raw stop")
        };
        assert_eq!(actual, stop);
        assert_eq!(refusal.code(), fsl_foundation::Code::ResourceExhausted);
        assert_eq!(refusal.cause(), Some("reservation-size-overflow"));
        assert_eq!(
            crate::proof_result::IncompleteCauseExt::measured_bytes(
                &IncompleteCause::KernelStopped(stop),
            ),
            0,
        );
    }
}
