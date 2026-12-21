// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checked-package handoff writer (FR-517, FR-518): [`write()`] compiles a
//! complete-V1 unit in process through [`crate::package_inputs`], reads the
//! emitted package back through Contract IR's reader, and writes a new
//! directory holding the package, the exact input bytes, the selection
//! sidecar ([`CheckedHandoffSelection`]) and, on request, the adverse mutation corpus.
//!
//! The sidecar is derived from the in-process checked unit and the request,
//! never from the emitted bytes; the one join to the emitted bytes is the wire
//! id of each node the checked unit names. [`CheckedHandoffSelection::check`] compares an
//! admitted package with it through the borrowed
//! [`filament_contract_model::CheckedPackageV2`] surface, so a consumer parses
//! and compares with no copy of the format. The corpus edits package bytes
//! only to mutate them; every verdict on a package comes from
//! `read_checked_package` and [`CheckedHandoffSelection::check`].

//! # A downstream consumer
//!
//! The default `fsl-command` build exposes [`write()`] and
//! [`CheckedHandoffSelection::check`] at this public surface:
//!
//! ```no_run
//! use fsl_command::checked_handoff::{
//!     write, CheckedHandoffRequest, CheckedHandoffSelection,
//! };
//! fn handoff(request: &CheckedHandoffRequest, directory: &std::path::Path) {
//!     write(request, directory).expect("the handoff is written");
//!     let sidecar = std::fs::read(directory.join("selection.json")).unwrap();
//!     let _selection = CheckedHandoffSelection::read(&sidecar).expect("a sidecar");
//! }
//! # fn main() {}
//! ```
//!
//! The writer's internals are not part of that surface:
//!
//! ```compile_fail
//! use fsl_command::checked_handoff::tree::Files;
//! ```

mod corpus;
mod inventory;
mod selection;
mod source_check;
mod source_file;
mod tree;

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;

use filament_contract_model::{
    CheckedPackageDispatchResult, CheckedPackageEvidence, CheckedPackageReadLimits,
    CheckedPackageRefusal, CheckedPackageV2,
};
use ix_trace_rs::implements;

use crate::package_inputs::{self, EmittedPackageInputs};

pub use corpus::{Expected, ReaderRefusal, Stage};
pub use inventory::{Inventory, InventoryReadError, InventoryRow, InventorySource};
pub use selection::{CheckedHandoffSelection, SelectionAxis, SelectionReadError, SelectionRefusal};

/// The format of `selection.json`.
pub const SELECTION_FORMAT: &str =
    fsl_foundation::wire_format::WireFormat::HandoffSelection.as_str();

/// The format of `inventory.json`.
pub const INVENTORY_FORMAT: &str =
    fsl_foundation::wire_format::WireFormat::HandoffInventory.as_str();

/// The format of `mutations/manifest.json`.
pub const MUTATIONS_FORMAT: &str =
    fsl_foundation::wire_format::WireFormat::HandoffMutations.as_str();

const DEPENDENCIES_FORMAT: &str =
    fsl_foundation::wire_format::WireFormat::HandoffDependencies.as_str();

#[derive(serde::Serialize)]
struct DependencyManifest<'a> {
    format: &'static str,
    dependencies: Vec<DependencyRow<'a>>,
}

#[derive(serde::Serialize)]
struct DependencyRow<'a> {
    identity: &'a str,
    directory: String,
}

fn json_file(value: &impl serde::Serialize, what: &'static str) -> Result<Vec<u8>, Error> {
    let mut bytes =
        serde_json::to_vec_pretty(value).map_err(|source| Error::Encode { what, source })?;
    bytes.push(b'\n');
    Ok(bytes)
}

struct DependencyArtifact {
    emission: Arc<fsl_package_base::Emission>,
    package: Arc<CheckedPackageV2>,
}

/// Which adverse corpus the writer adds (FR-518).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Corpus {
    /// No `mutations/` directory.
    None,
    /// Every case of FR-518 that applies to the package's clock kinds.
    Standard,
}

/// What [`write()`] compiles and writes.
#[derive(Debug)]
pub struct CheckedHandoffRequest {
    /// The unit, its libraries, its domain package documents, the package
    /// name, the accepted execution points and the clock configuration of
    /// each temporal clause, as [`package_inputs::emit`] takes them. Its
    /// `out` member is not used.
    pub emit: package_inputs::Request,
    /// The corpus to add.
    pub corpus: Corpus,
    /// The finite work and logical-storage ceilings of the identity file's
    /// native joins (FR-531, FR-358). The writer owns no default: the caller
    /// states them, and one budget of them serves the write.
    pub native_join: fsl_package_base::NativeJoinLimits,
}

/// A stable code for an [`Error`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ErrorCode {
    /// The caller stopped handoff preparation.
    Cancelled,
    /// The requested path exists.
    Exists,
    /// The compiler refused the request or an input could not be read.
    Compile,
    /// Contract IR's reader refused or could not finish reading the package.
    Reader,
    /// A bound or the caller's cancellation stopped a read or write.
    Stopped,
    /// The admitted package differs from the in-process checked unit.
    ReadBackDiffers,
    /// A corpus case does not get the refusal its table row declares.
    CaseMismatch,
    /// A library could not be admitted as evidence.
    Dependency,
    /// A file label cannot name a file inside the directory.
    Label,
    /// A file could not be written.
    Io,
    /// A sidecar or manifest could not be encoded.
    Encode,
    /// The checked unit holds a value the sidecar cannot name.
    Unnameable,
    /// The caller's native join work or storage ceiling was consumed.
    NativeJoinExhausted,
    /// A file of a handoff directory could not be read.
    Read,
    /// A handoff directory's `selection.json` is not a sidecar of this format.
    Sidecar,
    /// A copied source file's digest differs from its `selection.json` row.
    SourceDigestDiffers,
    /// The admitted package locates its nodes in other sources than the
    /// ones the sidecar names.
    SourceIdentityDiffers,
}

/// Why no directory was written.
#[derive(Debug, thiserror::Error)]
pub enum Error {
    /// The original caller cancellation cause.
    #[error("handoff preparation was cancelled: {0:?}")]
    Cancelled(filament_exact::CancelCause),
    /// The requested path exists; its contents are untouched.
    #[error("{path} exists")]
    Exists {
        /// The requested path.
        path: String,
    },
    /// The compiler refused the request or an input could not be read.
    #[error("{0}")]
    Compile(#[from] package_inputs::Error),
    /// Contract IR's reader refused the emitted package.
    #[error(
        "the reader refused the emitted package: {}",
        fsl_package::refusal_text::checked_package_refusal_text(
            .0,
            fsl_package::refusal_text::checked_package_cause_spelling(.0).as_deref()
        )
    )]
    ReaderRefused(Box<CheckedPackageRefusal>),
    /// Contract IR's reader reached a limit before a conclusion.
    #[error("the reader reached a limit: {0}")]
    ReaderIncomplete(String),
    /// Contract IR's reader had no operation catalog to read the package against.
    #[error("the reader had no operation catalog: {0}")]
    ReaderCatalogUnavailable(String),
    /// A value limit, storage bound or the caller's cancellation stopped a
    /// read or write before a conclusion; nothing was judged.
    #[error("handoff preparation stopped: {0:?}")]
    Stopped(filament_exact::Stop),
    /// The admitted package differs from the in-process checked unit.
    #[error("the admitted package differs from the checked unit: {detail}")]
    ReadBackDiffers {
        /// What differs.
        detail: String,
    },
    /// The admitted package departs from a sidecar row on one typed axis.
    #[error("the admitted package differs from the selection: {0}")]
    SelectionMismatch(#[from] SelectionRefusal),
    /// A corpus case does not get the refusal its table row declares.
    #[error("case {identity} does not get its declared refusal")]
    CaseMismatch {
        /// The case identity.
        identity: String,
    },
    /// A library the unit imports could not be admitted as evidence.
    #[error("library {identity} cannot be admitted as evidence: {detail}")]
    Dependency {
        /// The library identity.
        identity: String,
        /// Why.
        detail: String,
    },
    /// A file label cannot name a file inside the directory.
    #[error("`{label}` cannot name a file inside the handoff directory")]
    Label {
        /// The label.
        label: String,
    },
    /// A file could not be written.
    #[error("cannot write {path}: {source}")]
    Io {
        /// The path.
        path: String,
        /// The I/O failure.
        source: std::io::Error,
    },
    /// A sidecar or manifest could not be encoded.
    #[error("cannot encode {what}: {source}")]
    Encode {
        /// The file.
        what: &'static str,
        /// The failure.
        source: serde_json::Error,
    },
    /// The checked unit holds a value the sidecar cannot name.
    #[error("the checked unit has no {what}")]
    Unnameable {
        /// The missing value.
        what: String,
    },
    /// The request's native join work or storage ceiling was consumed while
    /// joining the selected identities (FR-358). The stage diagnostic keeps
    /// IR's native refusal; it is not an unnameable value.
    #[error("the native join budget was consumed: {0}")]
    NativeJoinExhausted(Box<fsl_package_base::NativeJoinLimitError>),
    /// A file of the handoff directory could not be read, or is over its
    /// byte ceiling.
    #[error("cannot read {path}: {source}")]
    Read {
        /// The file.
        path: String,
        /// The I/O failure.
        source: std::io::Error,
    },
    /// The handoff directory's `selection.json` does not parse.
    #[error("{0}")]
    Sidecar(#[from] SelectionReadError),
    /// A copied unit or library file does not have the digest its row records
    /// (FR-665-AC-7).
    #[error("{path} does not have the digest selection.json records")]
    SourceDigestDiffers {
        /// The file, relative to the handoff directory.
        path: String,
    },
    /// The admitted package locates its occurrences in other sources than the
    /// ones the sidecar names (FR-665-AC-7).
    #[error("checked-package.json locates its occurrences in sources other than the listed ones")]
    SourceIdentityDiffers,
}

impl Error {
    /// The emitted package's wire graph does not read, so nothing in it has
    /// a name.
    fn unreadable_graph(error: fsl_package_base::wire_id::WireGraphError) -> Self {
        Self::Unnameable {
            what: error.to_string(),
        }
    }
}

/// The wire graph of the checked-package `bytes`, under the route's bounds and
/// storage.
fn package_graph(
    bytes: &[u8],
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<fsl_package_base::wire_id::WireGraph, Error> {
    let value: serde_json::Value = serde_json::from_slice(bytes).map_err(|error| {
        Error::unreadable_graph(fsl_package_base::wire_id::WireGraphError::Document(error))
    })?;
    fsl_package_base::wire_id::WireGraph::of_package_value(
        &value,
        exec.bounds(),
        exec.storage().budget(),
    )
    .map_err(Error::unreadable_graph)
}

impl Error {
    /// The stable code of this error.
    #[implements("FR-665-AC-7")]
    pub fn code(&self) -> ErrorCode {
        match self {
            Self::Cancelled(_) => ErrorCode::Cancelled,
            Self::Exists { .. } => ErrorCode::Exists,
            Self::Compile(_) => ErrorCode::Compile,
            Self::ReaderRefused(_)
            | Self::ReaderIncomplete(_)
            | Self::ReaderCatalogUnavailable(_) => ErrorCode::Reader,
            Self::Stopped(_) => ErrorCode::Stopped,
            Self::ReadBackDiffers { .. } | Self::SelectionMismatch(_) => ErrorCode::ReadBackDiffers,
            Self::CaseMismatch { .. } => ErrorCode::CaseMismatch,
            Self::Dependency { .. } => ErrorCode::Dependency,
            Self::Label { .. } => ErrorCode::Label,
            Self::Io { .. } => ErrorCode::Io,
            Self::Encode { .. } => ErrorCode::Encode,
            Self::Unnameable { .. } => ErrorCode::Unnameable,
            Self::NativeJoinExhausted(_) => ErrorCode::NativeJoinExhausted,
            Self::Read { .. } => ErrorCode::Read,
            Self::Sidecar(_) => ErrorCode::Sidecar,
            Self::SourceDigestDiffers { .. } => ErrorCode::SourceDigestDiffers,
            Self::SourceIdentityDiffers => ErrorCode::SourceIdentityDiffers,
        }
    }

    /// The wire-safe name used by `filament-outcome/1` inspect refusals.
    #[implements("FR-665-AC-7")]
    pub fn code_name(&self) -> &'static str {
        match self.code() {
            ErrorCode::Cancelled => "cancelled",
            ErrorCode::Exists => "handoff-exists",
            ErrorCode::Compile => "handoff-compile",
            ErrorCode::Reader => "handoff-reader",
            ErrorCode::Stopped => "stopped",
            ErrorCode::ReadBackDiffers => "handoff-read-back-differs",
            ErrorCode::CaseMismatch => "handoff-case-mismatch",
            ErrorCode::Dependency => "handoff-dependency",
            ErrorCode::Label => "handoff-label",
            ErrorCode::Io => "handoff-io",
            ErrorCode::Encode => "handoff-encode",
            ErrorCode::Unnameable => "handoff-unnameable",
            ErrorCode::NativeJoinExhausted => "handoff-native-join-exhausted",
            ErrorCode::Read => "handoff-read",
            ErrorCode::Sidecar => "handoff-sidecar",
            ErrorCode::SourceDigestDiffers => "handoff-source-digest-differs",
            ErrorCode::SourceIdentityDiffers => "handoff-source-identity-differs",
        }
    }
}

/// The stages a package passes through, and the disk it is written to. The
/// production implementation, [`RealEnvironment`], calls Contract IR's reader and
/// [`CheckedHandoffSelection::check`] and writes real files; a test replaces one of them to
/// inject a refusal or a failure.
pub trait Environment {
    /// Read `bytes` as a checked package.
    fn read(
        &self,
        bytes: &[u8],
        limits: fsl_package_base::V2ReadLimits,
        evidence: &CheckedPackageEvidence,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<CheckedPackageDispatchResult, filament_exact::Stop>;

    /// Compare an admitted package with the sidecar.
    fn check(
        &self,
        selection: &CheckedHandoffSelection,
        package: &CheckedPackageV2,
    ) -> Result<(), SelectionRefusal>;

    /// Write `contents` to a new file at `path`; the `index`th write of one
    /// tree.
    fn write_file(&self, index: usize, path: &Path, contents: &[u8]) -> std::io::Result<()>;

    /// Copy a staged file using the operation's cancellation handle.
    fn write_file_with_cancel(
        &self,
        index: usize,
        path: &Path,
        contents: &[u8],
        cancel: &filament_exact::Cancel,
    ) -> std::io::Result<()> {
        if cancel.cause().is_some() {
            return Err(std::io::ErrorKind::Interrupted.into());
        }
        self.write_file(index, path, contents)
    }
}

/// The real stages and the real disk.
#[derive(Clone, Copy, Debug, Default)]
pub struct RealEnvironment;

impl Environment for RealEnvironment {
    fn read(
        &self,
        bytes: &[u8],
        limits: fsl_package_base::V2ReadLimits,
        evidence: &CheckedPackageEvidence,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<CheckedPackageDispatchResult, filament_exact::Stop> {
        fsl_package::read_checked_package_with_extensions_bounded(
            bytes,
            evidence,
            &fsl_semantics::library::bundle::DefinitionCatalog::default(),
            limits,
            bounds,
            storage,
        )
    }

    fn check(
        &self,
        selection: &CheckedHandoffSelection,
        package: &CheckedPackageV2,
    ) -> Result<(), SelectionRefusal> {
        selection.check(package)
    }

    fn write_file(&self, _index: usize, path: &Path, contents: &[u8]) -> std::io::Result<()> {
        std::fs::write(path, contents)
    }

    fn write_file_with_cancel(
        &self,
        _index: usize,
        path: &Path,
        contents: &[u8],
        cancel: &filament_exact::Cancel,
    ) -> std::io::Result<()> {
        use std::io::Write as _;
        let mut file = std::fs::File::create(path)?;
        for block in contents.chunks(64 * 1024) {
            if cancel.cause().is_some() {
                return Err(std::io::ErrorKind::Interrupted.into());
            }
            file.write_all(block)?;
        }
        file.sync_all()
    }
}

/// The read limits the writer uses for every read it makes.
pub const READ_LIMITS: CheckedPackageReadLimits = CheckedPackageReadLimits::bounded();

/// Compile `request` and write its handoff directory at `directory`, a path
/// that does not exist yet. See the module documentation for the layout.
#[ix_trace_rs::implements("NFR-141-AC-10")]
pub fn write(request: &CheckedHandoffRequest, directory: &Path) -> Result<(), Error> {
    let parser = fsl_cst::ParserContext::new();
    write_with(&parser, request, directory, &RealEnvironment)
}

/// [`write()`] over `environment`, which a test replaces to inject a refusal or
/// a failure.
#[ix_trace_rs::implements("NFR-141-AC-10")]
pub fn write_with(
    parser: &fsl_cst::ParserContext,
    request: &CheckedHandoffRequest,
    directory: &Path,
    environment: &dyn Environment,
) -> Result<(), Error> {
    if tree::exists(directory) {
        return Err(Error::Exists {
            path: directory.display().to_string(),
        });
    }
    let compiled = package_inputs::compile(parser, &request.emit)?;
    let cancel = filament_exact::Cancel::new();
    stage_compiled(request, directory, environment, compiled, None, &cancel)?.publish(directory)
}

pub(crate) use tree::StagedTree;

fn poll_cancel(cancel: &filament_exact::Cancel) -> Result<(), Error> {
    cancel
        .cause()
        .map_or(Ok(()), |cause| Err(Error::Cancelled(cause)))
}

/// Write a handoff from the checked inputs and package already produced by
/// `native-compile/1`. The byte equality guard runs before read-back or any
/// filesystem write.
pub(crate) fn stage_compiled_from_command(
    request: &CheckedHandoffRequest,
    directory: &Path,
    compiled: EmittedPackageInputs,
    expected_package: &[u8],
    source_file: &str,
    cancel: &filament_exact::Cancel,
) -> Result<StagedTree, Error> {
    poll_cancel(cancel)?;
    if tree::exists(directory) {
        return Err(Error::Exists {
            path: directory.display().to_string(),
        });
    }
    let package_bytes = compiled.emitted.package().bytes();
    if package_bytes != expected_package {
        return Err(Error::ReadBackDiffers {
            detail: "the command package differs from the retained checked package".to_owned(),
        });
    }
    stage_compiled(
        request,
        directory,
        &RealEnvironment,
        compiled,
        Some(source_file),
        cancel,
    )
}

#[implements("FR-517-AC-36")]
fn stage_compiled(
    request: &CheckedHandoffRequest,
    directory: &Path,
    environment: &dyn Environment,
    compiled: EmittedPackageInputs,
    command_source_file: Option<&str>,
    cancel: &filament_exact::Cancel,
) -> Result<StagedTree, Error> {
    poll_cancel(cancel)?;
    // The staging route's root: the default value limits over the caller's
    // cancellation handle, with the route's builder storage.
    let bounds = route_bounds(cancel);
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let bytes = compiled.emitted.package().bytes().to_vec();
    let (evidence, dependencies) = acquire_evidence(&compiled, &exec)?;
    poll_cancel(cancel)?;
    let limits = fsl_package_base::V2ReadLimits::bounded(1 << 24)
        .with_artifact_bytes(usize::try_from(READ_LIMITS.bytes).unwrap_or(usize::MAX));
    let package = admit(
        environment
            .read(&bytes, limits, &evidence, exec.bounds(), exec.storage().budget())
            .map_err(Error::Stopped)?,
    )?;
    let selection = CheckedHandoffSelection::derive(
        &compiled,
        &request.emit,
        &bytes,
        command_source_file,
        &exec,
    )?;
    environment
        .check(&selection, &package)
        .map_err(|refusal| Error::ReadBackDiffers {
            detail: refusal.to_string(),
        })?;
    poll_cancel(cancel)?;
    let mut files = tree::Files::new();
    files.insert("checked-package.json", bytes.clone())?;
    let plans = fsl_package::emit_verification_plans(
        compiled.checked.package(),
        exec.bounds(),
        exec.storage().budget(),
    )
    .map_err(|refusal| Error::ReadBackDiffers {
        detail: refusal.to_string(),
    })?;
    for (index, plan) in plans.iter().enumerate() {
        poll_cancel(cancel)?;
        files.insert(
            &format!("verification-plans/{index}.json"),
            fsl_package::write_verification_plan(plan).map_err(|error| Error::ReadBackDiffers {
                detail: error.to_string(),
            })?,
        )?;
    }
    insert_inputs(
        &mut files,
        &compiled,
        &request.emit.source,
        command_source_file,
    )?;
    files.insert("selection.json", selection.to_bytes()?)?;
    files.insert("inventory.json", inventory_file(&compiled, &bytes, &exec)?)?;
    let mut budget = request.native_join.budget();
    let manifest = DependencyManifest {
        format: DEPENDENCIES_FORMAT,
        dependencies: dependencies
            .keys()
            .enumerate()
            .map(|(index, identity)| DependencyRow {
                identity,
                directory: format!("dependencies/{index}"),
            })
            .collect(),
    };
    files.insert(
        "dependencies.json",
        json_file(&manifest, "dependencies.json")?,
    )?;
    for (index, (_, dependency)) in dependencies.iter().enumerate() {
        poll_cancel(cancel)?;
        let directory = format!("dependencies/{index}");
        files.insert(
            &format!("{directory}/checked-package.json"),
            dependency.emission.package().bytes().to_vec(),
        )?;
        files.insert(
            &format!("{directory}/identities.json"),
            emission_identity_file(
                &dependency.emission,
                &dependency.package,
                &mut budget,
                request.native_join,
                &exec,
            )?,
        )?;
        files.insert(
            &format!("{directory}/equality.json"),
            emission_equality_file(
                &dependency.emission,
                &dependency.package,
                &mut budget,
                request.native_join,
                &exec,
            )?,
        )?;
    }
    files.insert(
        "identities.json",
        identity_file(&compiled, &package, &mut budget, request.native_join, &exec)?,
    )?;
    poll_cancel(cancel)?;
    files.insert(
        "equality.json",
        equality_file(
            &compiled,
            request,
            &package,
            &mut budget,
            request.native_join,
            &exec,
        )?,
    )?;
    if request.corpus == Corpus::Standard {
        poll_cancel(cancel)?;
        let cases = corpus::build(
            &bytes,
            &selection,
            &evidence,
            environment,
            &exec,
        )?;
        for (path, contents) in cases.files()? {
            files.insert(&path, contents)?;
        }
    }
    poll_cancel(cancel)?;
    tree::stage(directory, &files, environment, cancel)
}

/// The admitted package of a read, or the reader's refusal.
pub(super) fn admit(read: CheckedPackageDispatchResult) -> Result<Box<CheckedPackageV2>, Error> {
    match read {
        CheckedPackageDispatchResult::AdmittedV2(package) => Ok(package),
        CheckedPackageDispatchResult::Refused(refusal) => {
            Err(Error::ReaderRefused(Box::new(refusal)))
        }
        CheckedPackageDispatchResult::Incomplete(incomplete) => Err(Error::ReaderIncomplete(
            fsl_package::refusal_text::checked_package_incomplete_text(&incomplete),
        )),
        CheckedPackageDispatchResult::CatalogUnavailable(unavailable) => {
            Err(Error::ReaderCatalogUnavailable(unavailable.to_string()))
        }
        CheckedPackageDispatchResult::Stopped(stop) => Err(Error::Stopped(stop)),
    }
}

/// A handoff directory compiled back in process ([`compile()`]): the checked
/// package its sources compile to, the package Contract IR's reader admits
/// from `checked-package.json`, and the domain package documents. The two
/// packages are one package: [`compile()`] returns this only when the
/// recompiled bytes equal the file.
#[derive(Debug)]
pub struct CompiledHandoff {
    compiled: EmittedPackageInputs,
    admitted: Box<CheckedPackageV2>,
    sources: fsl_analyze::analyze::SourceProvision,
}

impl CompiledHandoff {
    /// The in-process checked package.
    pub fn checked(&self) -> &fsl_package::CheckedPackage {
        self.compiled.checked.package()
    }

    /// The package Contract IR's reader admits from `checked-package.json`.
    pub fn admitted(&self) -> &CheckedPackageV2 {
        &self.admitted
    }

    /// FR-056's package input: the directory's domain package documents by
    /// the identity each declares.
    pub fn packages(&self) -> &fsl_semantics::model::intake::ModelPackageInput {
        &self.compiled.packages
    }

    /// The source bytes used for the in-process compilation, keyed by the
    /// checked package's declared source identities.
    pub fn sources(&self) -> &fsl_analyze::analyze::SourceProvision {
        &self.sources
    }

    /// The ceiling on each package emission the compile made
    /// (`emit.output_bytes`), which an analysis of the package reuses.
    pub fn emit_limits(&self) -> fsl_package_base::EmitLimits {
        self.compiled.emit
    }
}

/// Compile the handoff directory at `directory` back in process: read
/// `selection.json`, compile the unit, library and domain package files it
/// names with its package name, execution points and clock selections through
/// the entry [`write()`] compiles through, and read `checked-package.json`
/// with Contract IR's reader and the evidence [`write()`] assembles.
///
/// # Errors
///
/// [`Error::Read`] for a file that cannot be read or is over its ceiling,
/// [`Error::Sidecar`] for a sidecar that does not parse, [`Error::Label`] for
/// a sidecar path outside the directory or a label the writer does not give,
/// [`Error::Compile`] for the compiler's refusal, [`Error::ReadBackDiffers`]
/// when the recompiled bytes are not `checked-package.json` or the admitted
/// package departs from the sidecar, and the reader's refusals.
#[ix_trace_rs::implements("NFR-141-AC-10")]
pub fn compile(directory: &Path) -> Result<CompiledHandoff, Error> {
    let parser = fsl_cst::ParserContext::new();
    let package_ceiling = usize::try_from(READ_LIMITS.bytes).unwrap_or(usize::MAX);
    let selection =
        CheckedHandoffSelection::read(&tree::read(directory, "selection.json", package_ceiling)?)?;
    let bytes = tree::read(directory, "checked-package.json", package_ceiling)?;
    let inputs = selection
        .inputs(|file| tree::read(directory, file, fsl_foundation::source::MAX_SOURCE_BYTES))?;
    let named_selections = inputs.temporal_selections.clone();
    let compiled = package_inputs::compile_inputs(&parser, inputs)?;
    if compiled.emitted.package().bytes() != bytes.as_slice() {
        return Err(Error::ReadBackDiffers {
            detail: "the sources compile to bytes other than checked-package.json".to_owned(),
        });
    }
    let evidence = read_evidence(&compiled)?;
    let bounds = route_bounds(&filament_exact::Cancel::new());
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let admitted = read_catalog_bound(&bytes, &evidence, &exec)?;
    selection
        .check(&admitted)
        .map_err(Error::SelectionMismatch)?;
    let mut sources = fsl_analyze::analyze::SourceProvision::default().with_temporal_selections(
        package_inputs::clock_selections(&compiled.checked, &named_selections)?,
    );
    let unit_source = compiled.checked.source().identity();
    let unit_ref = fsl_foundation::source::provenance::RawSourceRef::new(
        unit_source.authority.clone(),
        unit_source.identity.clone(),
    )
    .map_err(|_| Error::ReadBackDiffers {
        detail: "the checked source identity is invalid".to_owned(),
    })?;
    sources.insert(&unit_ref, compiled.source.clone());
    for library in &compiled.libraries {
        let source = fsl_foundation::source::provenance::RawSourceRef::new(
            library.source.authority.clone(),
            library.source.identity.clone(),
        )
        .map_err(|_| Error::ReadBackDiffers {
            detail: "a checked library source identity is invalid".to_owned(),
        })?;
        sources.insert(&source, library.bytes.clone());
    }
    Ok(CompiledHandoff {
        compiled,
        admitted,
        sources,
    })
}

/// Verify a handoff directory: read `checked-package.json` with the strict
/// reader, bound to a definition catalog with no extension definition, using
/// the evidence its named inputs compile to, then check the admitted package
/// against the selection sidecar.
///
/// The command's inspect/read-back surface uses this entry point; the return
/// value retains the admitted package and the checked in-process package for
/// callers that need them.
#[ix_trace_rs::implements("NFR-141-AC-10")]
#[implements("FR-665-AC-2", "FR-665-AC-6", "FR-665-AC-7")]
pub fn verify(directory: &Path) -> Result<Box<CheckedPackageV2>, Error> {
    let parser = fsl_cst::ParserContext::new();
    let _ = std::fs::read_dir(directory).map_err(|source| Error::Read {
        path: directory.display().to_string(),
        source,
    })?;
    let package_ceiling = usize::try_from(READ_LIMITS.bytes).unwrap_or(usize::MAX);
    let selection =
        CheckedHandoffSelection::read(&tree::read(directory, "selection.json", package_ceiling)?)?;
    let inputs = selection
        .inputs(|file| tree::read(directory, file, fsl_foundation::source::MAX_SOURCE_BYTES))?;
    let bytes = tree::read(directory, "checked-package.json", package_ceiling)?;
    let compiled = package_inputs::compile_inputs(&parser, inputs)?;
    let evidence = read_evidence(&compiled)?;
    let bounds = route_bounds(&filament_exact::Cancel::new());
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let admitted = read_catalog_bound(&bytes, &evidence, &exec)?;
    selection
        .check(&admitted)
        .map_err(Error::SelectionMismatch)?;
    let expected = read_catalog_bound(compiled.emitted.package().bytes(), &evidence, &exec)?;
    source_check::check_sources(&admitted, &expected)?;
    Ok(admitted)
}

/// The strict read of bytes this process did not necessarily write, bound to
/// a catalog with no extension definition: a handoff supplies none.
fn read_catalog_bound(
    bytes: &[u8],
    evidence: &CheckedPackageEvidence,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<Box<CheckedPackageV2>, Error> {
    use filament_contract_model::CheckedPackageDispatchResult as Read;
    let limits = fsl_package_base::V2ReadLimits::bounded(1 << 24)
        .with_artifact_bytes(usize::try_from(READ_LIMITS.bytes).unwrap_or(usize::MAX));
    let read = fsl_package::read_checked_package_with_extensions_bounded(
        bytes,
        evidence,
        &fsl_semantics::library::bundle::DefinitionCatalog::default(),
        limits,
        exec.bounds(),
        exec.storage().budget(),
    )
    .map_err(Error::Stopped)?;
    match read {
        Read::AdmittedV2(package) => Ok(package),
        Read::Refused(refusal) => Err(Error::ReaderRefused(Box::new(refusal))),
        Read::Incomplete(incomplete) => Err(Error::ReaderIncomplete(
            fsl_package::refusal_text::checked_package_incomplete_text(&incomplete),
        )),
        Read::CatalogUnavailable(unavailable) => {
            Err(Error::ReaderCatalogUnavailable(unavailable.to_string()))
        }
        Read::Stopped(stop) => Err(Error::Stopped(stop)),
    }
}

/// `inventory.json` (FR-517 "The inventory file"): `fsl_inventory` over the
/// in-process unit, joined to the wire node ids of the emitted `bytes`.
fn inventory_file(
    compiled: &EmittedPackageInputs,
    bytes: &[u8],
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<Vec<u8>, Error> {
    let outcome = compiled
        .inventory
        .as_ref()
        .map_err(|what| Error::Unnameable {
            what: format!("inventory: {what}"),
        })?;
    Inventory::derive(outcome, bytes, exec)?.to_bytes()
}

/// `identities.json` (FR-531 "The identity file"): the selected model identity
/// rows of the in-process unit that join the admitted `package`, in the order
/// the emitter holds them.
fn identity_file(
    compiled: &EmittedPackageInputs,
    package: &filament_contract_model::CheckedPackageV2,
    budget: &mut filament_contract_model::NativeJoinBudget,
    limits: fsl_package_base::NativeJoinLimits,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<Vec<u8>, Error> {
    emission_identity_file(compiled.emitted.emission(), package, budget, limits, exec)
}

fn emission_identity_file(
    emission: &fsl_package_base::Emission,
    package: &CheckedPackageV2,
    budget: &mut filament_contract_model::NativeJoinBudget,
    limits: fsl_package_base::NativeJoinLimits,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<Vec<u8>, Error> {
    let unnameable = |what: String| Error::Unnameable { what };
    fsl_package::identity_rows(emission, package, budget)
        .map_err(|refused| match refused {
            fsl_package::IdentityFileRefusal::Rows(rows) => match limits.refusal(rows, budget) {
                Some(denial) => Error::NativeJoinExhausted(Box::new(denial)),
                None => unnameable("adapter budget denial has no unpaid charge".to_owned()),
            },
            fsl_package::IdentityFileRefusal::Native(native)
                if fsl_semantics::model::intake::is_native_budget_denial(&native) =>
            {
                match limits.refusal(native, budget) {
                    Some(denial) => Error::NativeJoinExhausted(Box::new(denial)),
                    None => unnameable("native budget denial has no unpaid charge".to_owned()),
                }
            }
            other => unnameable(format!("identity file: {other}")),
        })?
        .to_bytes(package, exec.bounds(), exec.storage().budget())
        .map_err(|refused| match refused {
            fsl_package::IdentityFileRefusal::Rows(rows) => rows
                .stop()
                .cloned()
                .map(Error::Stopped)
                .unwrap_or_else(|| unnameable(format!("identity file: {rows}"))),
            other => unnameable(format!("identity file: {other}")),
        })
}

/// `equality.json` (FR-531 "The equality file"): the producer's equality
/// witness rows of the in-process unit, written empty when the unit holds no
/// equality application, in the order the emitter holds them.
fn equality_file(
    compiled: &EmittedPackageInputs,
    _request: &CheckedHandoffRequest,
    package: &filament_contract_model::CheckedPackageV2,
    budget: &mut filament_contract_model::NativeJoinBudget,
    limits: fsl_package_base::NativeJoinLimits,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<Vec<u8>, Error> {
    emission_equality_file(compiled.emitted.emission(), package, budget, limits, exec)
}

fn emission_equality_file(
    emission: &fsl_package_base::Emission,
    package: &CheckedPackageV2,
    budget: &mut filament_contract_model::NativeJoinBudget,
    limits: fsl_package_base::NativeJoinLimits,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<Vec<u8>, Error> {
    let unnameable = |what: String| Error::Unnameable { what };
    fsl_package::equality_witness(emission, package, budget)
        .map_err(|error| match limits.refusal(error, budget) {
            Some(denial) => Error::NativeJoinExhausted(Box::new(denial)),
            None => unnameable("equality adapter refused without a resource denial".to_owned()),
        })?
        .to_bytes(package, exec.bounds(), exec.storage().budget())
        .map_err(|refused| match refused {
            fsl_package::EqualityFileRefusal::Stopped(stop) => Error::Stopped(stop),
            other => unnameable(format!("equality file: {other}")),
        })
}

/// The exact input bytes under `sources/` and `models/`.
#[implements("FR-517-AC-34", "FR-517-AC-35")]
fn insert_inputs(
    files: &mut tree::Files,
    compiled: &EmittedPackageInputs,
    source: &Path,
    command_source_file: Option<&str>,
) -> Result<(), Error> {
    let unit_file = source_file::unit_file(source, command_source_file)?;
    files.insert(&unit_file, compiled.source.clone())?;
    for library in &compiled.libraries {
        files.insert(
            &source_file::library_file(&library.path)?,
            library.bytes.clone(),
        )?;
    }
    for (index, model) in compiled.models.iter().enumerate() {
        files.insert(&format!("models/{index}.json"), model.clone())?;
    }
    Ok(())
}

/// The evidence Contract IR's reader needs to read the package `request`
/// compiles to.
#[ix_trace_rs::implements("NFR-141-AC-10")]
pub fn evidence(request: &CheckedHandoffRequest) -> Result<CheckedPackageEvidence, Error> {
    let parser = fsl_cst::ParserContext::new();
    read_evidence(&package_inputs::compile(&parser, &request.emit)?)
}

/// The compiler's evidence, the domain package documents the writer holds,
/// and the admitted package of every library the unit imports.
fn read_evidence(compiled: &EmittedPackageInputs) -> Result<CheckedPackageEvidence, Error> {
    // A read of a handoff directory takes no cancellation handle.
    let bounds = route_bounds(&filament_exact::Cancel::new());
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    acquire_evidence(compiled, &exec).map(|(evidence, _)| evidence)
}

/// The bounds of a handoff route: the default value limits over `cancel`.
fn route_bounds(cancel: &filament_exact::Cancel) -> filament_exact::Bounds {
    fsl_replay_spine::route::route_bounds(fsl_replay_base::limits::default_value_limits(), cancel)
}

#[implements("FR-640-AC-17")]
fn acquire_evidence(
    compiled: &EmittedPackageInputs,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<(CheckedPackageEvidence, BTreeMap<String, DependencyArtifact>), Error> {
    use fsl_semantics::model::intake::ReadFailure;
    let (documents, original_bytes) = fsl_model_intake::package_input_with_original_bytes(
        compiled.models.iter().map(Vec::as_slice),
        exec.bounds(),
        exec.storage().budget(),
    )
    .map_err(|failure| match failure {
        ReadFailure::Refused(refused) => Error::Unnameable {
            what: format!(
                "domain package documents: {} ({}): {}",
                refused.code, refused.cause, refused.detail
            ),
        },
        ReadFailure::Stopped(stop) => Error::Stopped(stop),
    })?;
    let mut evidence = compiled.emitted.evidence().clone();
    supply_documents(&mut evidence, &documents, &original_bytes, "the unit")?;
    let root = compiled.checked.package();
    let mut artifacts: BTreeMap<String, DependencyArtifact> = BTreeMap::new();
    // The root's closure, each library as the root linked it.
    for selected in root.dependency_selections().keys() {
        let identity = selected.as_str().to_owned();
        let emission = fsl_package::dependency_emission(root, selected)
            .cloned()
            .ok_or_else(|| Error::Dependency {
                identity: identity.clone(),
                detail: "the checked acquisition retained no library emission".to_owned(),
            })?;
        let package = compiled
            .checked
            .admitted_libraries()
            .shared_package(selected)
            .ok_or_else(|| Error::Dependency {
                identity: identity.clone(),
                detail: "the checked acquisition retained no library admission".to_owned(),
            })?;
        artifacts.insert(identity, DependencyArtifact { emission, package });
    }
    insert_direct_dependencies(root, &artifacts, &mut evidence)?;
    Ok((evidence, artifacts))
}

fn insert_direct_dependencies(
    package: &fsl_package::CheckedPackage,
    artifacts: &BTreeMap<String, DependencyArtifact>,
    evidence: &mut CheckedPackageEvidence,
) -> Result<(), Error> {
    for (identity, _) in package.direct_dependency_selections() {
        let artifact = artifacts
            .get(identity.as_str())
            .ok_or_else(|| Error::Dependency {
                identity: identity.as_str().to_owned(),
                detail: "selected dependency was not admitted".to_owned(),
            })?;
        evidence
            .insert_dependency_package(identity.as_str(), Arc::clone(&artifact.package))
            .map_err(|conflict| Error::Dependency {
                identity: identity.as_str().to_owned(),
                detail: conflict.to_string(),
            })?;
    }
    Ok(())
}

#[implements("FR-517-AC-2")]
fn supply_documents(
    evidence: &mut CheckedPackageEvidence,
    documents: &fsl_semantics::model::intake::ModelPackageInput,
    original_bytes: &BTreeMap<String, Vec<u8>>,
    owner: &str,
) -> Result<(), Error> {
    for (identity, document) in documents {
        let bytes = original_bytes
            .get(identity)
            .cloned()
            .unwrap_or_else(|| document.to_json_bytes());
        evidence
            .insert_domain_package_document(identity.as_str(), bytes)
            .map_err(|conflict| Error::Dependency {
                identity: owner.to_owned(),
                detail: conflict.to_string(),
            })?;
    }
    Ok(())
}

#[cfg(test)]
mod dependency_projection_tests {
    use ix_trace_rs::trace;
    #[test]
    #[trace("FR-517-AC-2", "FR-850-AC-12", "TC-1312", "TC-2410")]
    fn source_protocol_projection_uses_each_imported_librarys_retained_witnesses() {
        use super as checked_handoff;
        use super::package_inputs;
        use std::path::Path;
        let directory = tempfile::tempdir().unwrap();
        let model = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .join("tests/fixtures/spine-model.semantic-ir.json");
        let source = directory.path().join("unit.native");
        let library = directory.path().join("library.native");
        std::fs::write(
            &source,
            r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile p = "filament.protocol.finite-global/v1";
import "test/ready" as L;
model M = "acme/orders";
protocol Flow using p over (input: M::Widget) on origin {
    role R on M::Widget;
    run sequence Main { event Tick by R as (tick: Boolean) { L::Ready(tick) }; }
    finish End as (outcome: Boolean) { L::Ready(outcome) };
}
"#,
        )
        .unwrap();
        std::fs::write(
            &library,
            r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
predicate Ready using v (ready: Boolean): Boolean { ready }
"#,
        )
        .unwrap();
        let request = checked_handoff::CheckedHandoffRequest {
            emit: package_inputs::Request {
                source,
                package_name: "ready-protocol".to_owned(),
                models: vec![model],
                libraries: vec![("test/ready".to_owned(), library)],
                execution_points: None,
                temporal_selections: vec![],
                out: None,
            },
            corpus: checked_handoff::Corpus::None,
            native_join: fsl_package_base::NativeJoinLimits::new(1 << 40, 1 << 28),
        };
        let handoff = directory.path().join("handoff");
        checked_handoff::write(&request, &handoff)
            .expect("the protocol writes its dependency artifacts");
        let compiled = checked_handoff::compile(&handoff)
            .expect("the explicit source entry recompiles the same protocol");
        let emission = compiled.compiled.emitted.shared_emission();
        let read = fsl_package::read_evaluation_emission(
            compiled.checked(),
            emission,
            fsl_semantics::library::LibraryName::of_package(compiled.admitted()),
            compiled.packages(),
            fsl_package_base::V2ReadLimits::bounded(1 << 28),
            compiled.emit_limits(),
            fsl_package::SourceWitnessSupplier::new(emission),
        )
        .expect("the same admitted closure supplies the source evaluation view");
        let view = read.evaluation_view().expect(
            "imported predicates in event and finish slots project through their own package",
        );
        assert!(view.is_reader_backed());
        assert!(view.is_for_package(compiled.checked()));
    }
}

#[cfg(test)]
mod message_tests {
    use super::Error;
    use filament_contract_model::{
        CheckedPackageRefusal, CheckedPackageRefusalCause, CheckedPackageRefusalCode,
        CheckedPackageRefusalData, CheckedPackageRefusalLocation,
    };

    /// The reader's refusal and a bounded stop keep their typed messages
    /// without exposing a debug structure of the refusal.
    #[test]
    fn reader_refusal_and_bounded_stop_keep_their_messages() {
        let bounds = fsl_replay_spine::route::route_bounds(
            fsl_replay_base::limits::default_value_limits(),
            &filament_exact::Cancel::new(),
        );
        let storage = filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 24);
        let refusal = Error::ReaderRefused(Box::new(
            CheckedPackageRefusal::from_data(CheckedPackageRefusalData {
            code: CheckedPackageRefusalCode::InvalidPackage,
            loci: vec![CheckedPackageRefusalLocation {
                path: None,
                source_region: None,
            }],
            cause: Some(CheckedPackageRefusalCause::StaleNodeKey),
            locus: None,
            contract_version: None,
            document_pointer: None,
            extension_detail: None,
            protocol_detail: None,
            type_argument_detail: None,
            selected_function_name: None,
            clause_occurrence: None,
        }, &bounds, &storage)
            .expect("the refusal fits test storage"),
        ))
        .to_string();
        assert_eq!(
            refusal,
            "the reader refused the emitted package: a package member fails validation \
             (cause stale-node-key)"
        );
        let stop = Error::Stopped(filament_exact::Stop::Cancelled {
            cause: filament_exact::CancelCause::Requested,
        })
        .to_string();
        assert_eq!(
            stop,
            "handoff preparation stopped: Cancelled { cause: Requested }"
        );
    }
}
