// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed errors for the workspace xtask gates.
use std::{fmt, io, path::PathBuf};

use ix_trace_rs::implements;

use crate::refinement::report::Verdict;

/// A stable cause for an FR-353 qualification refusal.
#[implements("FR-353-AC-5", "FR-353-AC-6")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum QualificationCause {
    /// The default qualification scope resolved to no capabilities.
    EmptyScope,
    /// Native analysis was selected without its production Driver host.
    MissingAnalysisHost,
    /// The named I11 fixture requires its actual isolated integration caller.
    MissingI11Caller,
}

impl fmt::Display for QualificationCause {
    #[implements("FR-353-AC-5", "FR-353-AC-6", "FR-1061-AC-6")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyScope => f.write_str("empty-scope"),
            Self::MissingAnalysisHost => f.write_str("missing-analysis-host"),
            Self::MissingI11Caller => f.write_str("missing-i11-caller"),
        }
    }
}

/// The resolved input location associated with an FR-353 qualification refusal.
#[implements("FR-353-AC-5", "FR-353-AC-6")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum QualificationLocus {
    /// The capability set selected by the qualification scope resolver.
    ResolvedScope,
    /// The production native-analysis operation required by the selected run.
    AnalysisHost,
    /// The isolated integration caller required by the named I11 fixture.
    I11Caller,
}

impl fmt::Display for QualificationLocus {
    #[implements("FR-353-AC-5", "FR-353-AC-6", "FR-1061-AC-6")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ResolvedScope => f.write_str("resolved-scope"),
            Self::AnalysisHost => f.write_str("analysis-host"),
            Self::I11Caller => f.write_str("i11-caller"),
        }
    }
}

/// Stable failure category, independent of message prose.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Code {
    /// A command-line usage refusal.
    Usage,
    /// A filesystem read/write failure.
    Io,
    /// The `cargo xtask seam-probe` build/comparison failed.
    SeamProbe,
    /// The `cargo xtask string-edge` scan found an unmarked, un-allow-listed
    /// occurrence.
    StringEdge,
    /// The `cargo xtask string-edge` scan could not complete (FR-064-AC-9):
    /// the scanner refused a root, rule or source.
    StringEdgeScan,
    /// FR-068 TC-172/TC-176's resolved import-graph scan
    /// (`xtask::import_graph`) could not parse a source file.
    ImportGraph,
    /// FR-080-AC-3: `cargo xtask route-lint` found a `static`,
    /// `OnceLock` or `thread_local!` item in the `#185` registry module.
    RouteLint,
    /// FR-255: `cargo xtask limit-literals` found a literal limit the allowlist
    /// does not name, or an allowance no site needs.
    LimitLiterals,
    /// QSL-4185: `cargo xtask trace-ids` found a cited criterion id no spec
    /// row defines.
    TraceIds,
    /// QSL-4184: `cargo xtask function-size` found a non-test function over the limit.
    FunctionSize,
    /// FR-270: `cargo xtask checked-input` found a stage entry that takes,
    /// or a stage crate function that rebuilds, a pre-check representation.
    CheckedInput,
    /// FR-272: `cargo xtask canonical-types` found a misplaced or duplicate
    /// tag, a second definition, a re-export or a copy of a canonical type.
    CanonicalTypes,
    /// `cargo metadata` could not be run or read.
    Metadata,
    /// The local FSpec conformance gate failed.
    Conformance,
    /// FR-761 consumer-facade input or metadata error.
    ConsumerFacades,
    /// FR-911/FR-912 consumer-facade test gate input error.
    FacadeTests,
    /// QSL#157: `cargo xtask test-suites` found an undeclared empty suite or
    /// a wrong declaration, or `cargo` itself failed.
    TestSuites,
    /// FR-344: a refinement gate's report could not be written as JSON.
    Refinement,
    /// FR-353: qualification arguments or corpus were refused before execution.
    Qualification,
    /// FR-765: a checkout `cargo xtask examples-check` needs is not named or
    /// not present.
    ExamplesCheckInput,
    /// FR-765: the driver examples gate could not run or failed.
    ExamplesCheck,
    /// QSL-2853: a merge-gate path or test filter could not produce a recipe.
    MergeGateRecipe,
    /// `cargo xtask proofs` could not run Kani or a harness failed.
    Proofs,
}

impl Code {
    fn as_str(self) -> &'static str {
        match self {
            Self::Usage => "usage",
            Self::Io => "io",
            Self::SeamProbe => "seam-probe",
            Self::StringEdge => "string-edge",
            Self::StringEdgeScan => "string-edge-scan",
            Self::ImportGraph => "import-graph",
            Self::RouteLint => "route-lint",
            Self::LimitLiterals => "limit-literals",
            Self::TraceIds => "trace-ids",
            Self::FunctionSize => "function-size",
            Self::CheckedInput => "checked-input",
            Self::CanonicalTypes => "canonical-types",
            Self::Metadata => "metadata",
            Self::Conformance => "conformance",
            Self::ConsumerFacades => "consumer-facades",
            Self::FacadeTests => "facade-tests",
            Self::TestSuites => "test-suites",
            Self::Refinement => "refinement",
            Self::Qualification => "qualify",
            Self::ExamplesCheckInput => "examples-check-input",
            Self::ExamplesCheck => "examples-check",
            Self::MergeGateRecipe => "merge-gate-recipe",
            Self::Proofs => "proofs",
        }
    }
}

impl fmt::Display for Code {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// One concrete error type for this crate's filesystem and subprocess boundaries.
#[derive(Debug, thiserror::Error)]
pub enum Error {
    /// A command-line invocation was malformed.
    #[error("usage: {0}")]
    Usage(&'static str),
    /// A required conformance cargo invocation could not be spawned.
    #[error("conformance: cannot spawn cargo for {selection}: {source}")]
    ConformanceSpawn {
        /// The exact test selection.
        selection: &'static str,
        /// The spawn failure.
        #[source]
        source: io::Error,
    },
    /// A required conformance test failed or did not produce its evidence.
    #[error("conformance: {selection}: {reason}")]
    ConformanceCheck {
        /// The exact test selection.
        selection: &'static str,
        /// The refusal cause.
        reason: String,
    },
    /// The canonicalized local CI graph could not be launched.
    #[error("conformance: cannot launch the local CI graph: {source}")]
    ConformanceCiSpawn {
        /// The process spawn failure.
        #[source]
        source: io::Error,
    },
    /// A lane in the canonicalized local CI graph failed.
    #[error("conformance: local CI graph exited with {status}")]
    ConformanceCiFailed {
        /// The child Make process status.
        status: std::process::ExitStatus,
    },
    /// FR-765: the variable naming a checkout examples-check needs is unset.
    #[error("examples-check: {var} is not set; name a {repository} checkout (clone agent-ix/{repository} next to this repository)")]
    ExamplesCheckUnset {
        /// The variable.
        var: &'static str,
        /// The repository the checkout is of.
        repository: &'static str,
    },
    /// FR-765: the folder a variable names is not a checkout of its repository.
    #[error("examples-check: no {repository} checkout at {path} ({var}): {missing} is missing; clone agent-ix/{repository} there or set {var}")]
    ExamplesCheckMissing {
        /// The variable.
        var: &'static str,
        /// The repository the checkout is of.
        repository: &'static str,
        /// The folder the variable names.
        path: PathBuf,
        /// The first identifying file the folder lacks.
        missing: &'static str,
    },
    /// FR-765: the driver gate could not be launched.
    #[error("examples-check: cannot launch the driver examples gate: {source}")]
    ExamplesCheckSpawn {
        /// The process spawn failure.
        #[source]
        source: io::Error,
    },
    /// FR-765: the driver gate passed without reporting that it built `fsl`
    /// from this checkout.
    #[error("examples-check: the driver examples gate did not report building fsl from {language}{}; the sibling driver may predate the FSL_LANGUAGE_DIR build (driver FR-021-AC-7), so update it", reported.as_ref().map(|path| format!(" (it reported {path})")).unwrap_or_default())]
    ExamplesCheckUnverified {
        /// This language checkout.
        language: PathBuf,
        /// The other checkout the gate reported, if it reported one.
        reported: Option<String>,
    },
    /// FR-765: the driver gate failed with this checkout's `fsl`.
    #[error("examples-check: the driver examples gate failed with {status}")]
    ExamplesCheckFailed {
        /// The child cargo status.
        status: std::process::ExitStatus,
    },
    /// QSL-2853: a merge-gate path or filter could not produce a verified recipe.
    #[error("merge-gate-recipe: {0}")]
    MergeGateRecipe(String),
    /// `cargo kani` is not installed.
    #[error("proofs: `cargo kani` is not installed; install the Kani verifier so `cargo kani` is on PATH")]
    ProofsKaniMissing,
    /// Kani reported a failing harness, or a failed run.
    #[error("proofs: `cargo kani` for {package} failed ({reason}):\n{tail}")]
    ProofsFailed {
        /// The package whose harnesses were run.
        package: String,
        /// Why the run failed: its exit status or its failure count.
        reason: String,
        /// The last lines of its output.
        tail: String,
    },
    /// A crate that holds harnesses ran none, so the gate proved nothing.
    #[error("proofs: `cargo kani` ran no harness for {package}; a crate that holds a `#[kani::proof]` harness must run at least one")]
    ProofsNoHarnesses {
        /// The package whose run reported no harness.
        package: String,
    },
    /// The workspace metadata could not be read, or no crate holds a harness.
    #[error("proofs: {0}")]
    ProofsMetadata(String),
    /// A filesystem read or write failed.
    #[error("{path}: {source}")]
    Io {
        /// The path the operation was attempted against.
        path: PathBuf,
        /// The underlying I/O failure.
        #[source]
        source: io::Error,
    },
    /// `cargo` itself could not be spawned to run the seam-probe build.
    #[error("cannot spawn cargo for the seam probe: {source}")]
    SeamProbeSpawn {
        /// The underlying spawn failure.
        #[source]
        source: io::Error,
    },
    /// An E0004 diagnostic named a source line, but that file could not be
    /// read back to resolve the line to its enclosing item.
    #[error(
        "seam-probe: cannot read {path} to resolve an E0004 line to its enclosing item: {source}"
    )]
    SeamProbeReadSource {
        /// The source file an E0004 location pointed at.
        path: PathBuf,
        /// The underlying read failure.
        #[source]
        source: io::Error,
    },
    /// The normal (non-probe) build failed to compile, so nothing else the
    /// probe checks is meaningful until that build succeeds on its own.
    #[error("seam-probe: the normal (non-probe) build failed to compile; nothing else about the probe is meaningful until it succeeds. stderr:\n{stderr}")]
    SeamProbeNormalBuildFailed {
        /// The failed build's captured stderr.
        stderr: String,
    },
    /// The normal (non-probe) build failed under `--offline` because its
    /// registry cache was cold -- not a genuine compile error. A warm
    /// (non-`--offline`) build must run first.
    #[error("seam-probe: the normal (non-probe) build did not compile -- it failed dependency resolution under --offline (a cold registry cache, not a genuine compile error). Run a warm (non---offline) build first, then retry. stderr:\n{stderr}")]
    SeamProbeOfflineRegistryUnavailable {
        /// The failed build's captured stderr.
        stderr: String,
    },
    /// The normal (non-probe) build reported E0004 at one or more
    /// locations. FR-063-AC-3 requires every probe-marked seam to be
    /// unreachable outside the probe build, so any E0004 in the normal
    /// build is itself a defect.
    #[error("seam-probe: the normal (non-probe) build reported E0004 at: {locations}; the probe variant must be unreachable outside the probe build (FR-063-AC-3)")]
    SeamProbeNormalBuildHasE0004 {
        /// The E0004 locations the normal build reported.
        locations: String,
    },
    /// A probe build compiled cleanly. It must instead fail with E0004 at
    /// every checked-in seam location in that package, or the probe is not
    /// exhaustive. Names the package or packages and the checked-in
    /// locations no probe build reported (FR-063-AC-2, TC-161 step 4).
    #[error(
        "seam-probe: the probe build of {packages} succeeded; it must fail with E0004 at every \
         checked-in seam location -- expected-but-missing: {expected_but_missing}"
    )]
    SeamProbeBuildUnexpectedlySucceeded {
        /// The packages whose probe build compiled.
        packages: String,
        /// Checked-in locations no probe build reported.
        expected_but_missing: String,
    },
    /// The checked-in seam list and the probe build's actual E0004
    /// locations disagree.
    #[error(
        "seam-probe: checked-in list and the probe build's E0004 locations differ -- \
         unexpected-but-present: {unexpected_but_present}; expected-but-missing: {expected_but_missing}"
    )]
    SeamProbeMismatch {
        /// Locations the checked-in list did not expect, but the probe
        /// build reported anyway.
        unexpected_but_present: String,
        /// Locations the checked-in list expected, but the probe build did
        /// not report.
        expected_but_missing: String,
    },
    /// The `string-edge` scan found one or more un-marked, un-allow-listed
    /// string comparisons or matches; `summary` lists them.
    #[error("{summary}")]
    StringEdgeFound {
        /// The findings, formatted for display.
        summary: String,
    },
    /// The `fsl-string-edge` scanner could not complete: a request, rule,
    /// read or parse failure. Never a clean result.
    #[error(transparent)]
    StringEdgeScan(#[from] fsl_string_edge::Error),
    /// A source file could not be parsed as Rust source by
    /// `xtask::import_graph`'s resolver (TC-172/TC-176).
    #[error("import-graph: cannot parse {path} as Rust source: {source}")]
    ImportGraphParse {
        /// The file that failed to parse.
        path: PathBuf,
        /// The underlying parse failure.
        #[source]
        source: syn::Error,
    },
    /// The registry module could not be parsed as Rust source by
    /// `xtask::route_lint`.
    #[error("route-lint: cannot parse {path} as Rust source: {source}")]
    RouteLintParse {
        /// The file that failed to parse.
        path: PathBuf,
        /// The underlying parse failure.
        #[source]
        source: syn::Error,
    },
    /// `xtask::route_lint` found one or more `static`, `OnceLock` or
    /// `thread_local!` items in the registry module; `summary` lists them.
    #[error("{summary}")]
    RouteLintFound {
        /// The findings, formatted for display.
        summary: String,
    },
    /// `xtask::limit_literals` found a literal limit the allowlist does not
    /// name, or an allowance with no site; `summary` lists them.
    #[error("{summary}")]
    LimitLiteralsFound {
        /// The differences, one per line.
        summary: String,
    },
    /// `xtask::trace_ids` found a cited criterion id that no spec row defines;
    /// `summary` lists the sites.
    #[error("{summary}")]
    TraceIdsFound {
        /// The sites, one per line, then the count.
        summary: String,
    },
    /// `xtask::function_size` found a non-test function over the line limit,
    /// or a source that does not parse; `summary` lists them.
    #[error("{summary}")]
    FunctionSizeFound {
        /// The functions, one per line.
        summary: String,
    },
    /// `xtask::checked_input` found one or more `signature` or
    /// `reconstruction` violations; `summary` lists them.
    #[error("{summary}")]
    CheckedInputFound {
        /// The findings, one per line.
        summary: String,
    },
    /// `cargo metadata` could not be spawned.
    #[error("canonical-types: cannot spawn cargo metadata: {source}")]
    CanonicalTypesSpawn {
        /// The underlying spawn failure.
        #[source]
        source: io::Error,
    },
    /// `cargo metadata` exited non-zero.
    #[error("canonical-types: cargo metadata failed. stderr:\n{stderr}")]
    CanonicalTypesCargoMetadata {
        /// Its captured stderr.
        stderr: String,
    },
    /// `cargo metadata`'s output is not JSON.
    #[error("canonical-types: cargo metadata output is not JSON: {source}")]
    CanonicalTypesMetadataJson {
        /// The underlying parse failure.
        #[source]
        source: serde_json::Error,
    },
    /// `cargo metadata`'s output lacks a member the scan reads.
    #[error("canonical-types: cargo metadata output has no {what}")]
    CanonicalTypesMetadata {
        /// The missing member.
        what: &'static str,
    },
    /// FR-272-AC-9: the file that owns a wire type does not resolve to exactly
    /// one scanned file, so the wire rules cannot be applied.
    #[error("canonical-types: the owner of `{owner}` (module `{module}` of crate `{krate}`) resolves to {found} scanned files, not one")]
    CanonicalTypesWireOwner {
        /// The wire type whose owner file is sought.
        owner: String,
        /// The crate the type's path names.
        krate: String,
        /// The module path inside the crate.
        module: String,
        /// How many scanned files the path resolves to.
        found: usize,
    },
    /// FR-761: an input file could not be read.
    #[error("consumer-facades: cannot read {path}: {source}")]
    ConsumerFacadesRead {
        /// The path that could not be read.
        path: String,
        /// The read failure.
        #[source]
        source: io::Error,
    },
    /// FR-761: the pinned standard did not publish the inventory file.
    #[error("consumer-facades: pinned standard has no {0}")]
    ConsumerFacadesInventoryMissing(&'static str),
    /// FR-761: a JSON input was invalid.
    #[error("consumer-facades: input is not JSON: {source}")]
    ConsumerFacadesJson {
        /// The parse failure.
        #[source]
        source: serde_json::Error,
    },
    /// FR-761: Cargo metadata could not be launched.
    #[error("consumer-facades: cannot spawn cargo metadata: {source}")]
    ConsumerFacadesMetadataSpawn {
        /// The underlying spawn failure.
        #[source]
        source: io::Error,
    },
    /// FR-761: Cargo metadata failed.
    #[error("consumer-facades: cargo metadata failed. stderr:\n{stderr}")]
    ConsumerFacadesMetadataFailed {
        /// Captured standard error.
        stderr: String,
    },
    /// FR-761: Cargo metadata output is not JSON.
    #[error("consumer-facades: cargo metadata output is not JSON: {source}")]
    ConsumerFacadesMetadataJson {
        /// The parse failure.
        #[source]
        source: serde_json::Error,
    },
    /// FR-761: Cargo metadata omitted a required field.
    #[error("consumer-facades: cargo metadata output has no {0}")]
    ConsumerFacadesMetadataMissing(&'static str),
    /// FR-911/FR-912 facade-test input, parse, or inventory error.
    #[error("facade-tests: {0}")]
    FacadeTestsRefusal(String),
    /// `xtask::canonical_types` found one or more violations; `summary`
    /// lists them.
    #[error("{summary}")]
    CanonicalTypesFound {
        /// The findings, one per line.
        summary: String,
    },
    /// `cargo xtask test-suites` named a lane `make ci` does not define.
    #[error("test-suites: unknown lane {lane:?}; the lanes are: {known}")]
    TestSuitesUnknownLane {
        /// The lane named (empty when none was).
        lane: String,
        /// The defined lanes, comma separated.
        known: String,
    },
    /// A known lane was given a different package or feature selection from
    /// the `make ci` invocation whose empty suites it declares.
    #[error("test-suites: lane {lane:?} requires its declared package and feature selection")]
    TestSuitesLaneMismatch {
        /// The named lane.
        lane: &'static str,
    },
    /// `cargo xtask test-suites` could not run or read a `cargo` process.
    #[error("test-suites: {what}: {source}")]
    TestSuitesIo {
        /// What was being done.
        what: &'static str,
        /// The underlying failure.
        #[source]
        source: io::Error,
    },
    /// `cargo test --no-run --message-format=json` printed messages the guard
    /// cannot take suite identities from.
    #[error("test-suites: cannot read cargo's build messages: {source}")]
    TestSuitesArtifacts {
        /// What was wrong with them.
        #[source]
        source: crate::test_suites::ArtifactError,
    },
    /// The cargo arguments select a run the guard cannot list the suites of.
    #[error("test-suites: {argument} is not supported: {reason}")]
    TestSuitesUnsupportedSelection {
        /// The refused argument.
        argument: String,
        /// Why the guard cannot list that selection's suites.
        reason: &'static str,
    },
    /// A `--package` names no package of the workspace.
    #[error("test-suites: no workspace package is named {name}")]
    TestSuitesUnknownPackage {
        /// The name given.
        name: String,
    },
    /// `cargo` exited unsuccessfully; this error exits with its status.
    #[error("test-suites: `{step}` failed ({})", .status.map_or_else(|| "killed by a signal".to_owned(), |code| format!("exit status {code}")))]
    TestSuitesCargoFailed {
        /// The cargo invocation.
        step: &'static str,
        /// Its exit status, when it exited rather than being killed.
        status: Option<i32>,
    },
    /// `cargo xtask test-suites` found one or more suite findings;
    /// `summary` lists them.
    #[error("{summary}")]
    TestSuitesFound {
        /// The findings, one per line.
        summary: String,
    },
    /// FR-344: a refinement gate's report could not be encoded as JSON.
    #[error("refinement: cannot encode the report: {source}")]
    RefinementReport {
        /// The encoding failure.
        #[source]
        source: serde_json::Error,
    },
    /// FR-340: the run-time versioning corpus could not be generated.
    #[error("refinement: cannot generate the corpus at {path}: {source}")]
    RefinementCorpus {
        /// The model file or corpus path that failed.
        path: String,
        /// The I/O failure.
        #[source]
        source: std::io::Error,
    },
    /// FR-489: a production linked-provider snapshot could not be built.
    #[error("refinement: cannot build the production provider registry: {source}")]
    RefinementRegistryBuild {
        /// The descriptor-source or registration failure.
        #[source]
        source: crate::refinement::layering::RegistryBuildError,
    },
    /// FR-345-AC-9: the layering CLI's run is not the expected
    /// no-negotiation run.
    #[error("refinement-layering: {mismatch}")]
    LayeringUnexpectedRun {
        /// Why the run is not the expected one.
        mismatch: crate::refinement::layering_check::Mismatch,
    },
    /// FR-353: corpus preflight or invocation refused before any vector ran.
    #[error("qualify: {0}")]
    QualificationRefusal(String),
    /// FR-353-AC-5: the resolved default scope contains no capabilities.
    #[error("qualify: {cause} at {locus}")]
    QualificationScopeRefusal {
        /// The stable reason the scope was refused.
        cause: QualificationCause,
        /// The resolved input location to which the refusal applies.
        locus: QualificationLocus,
    },
    /// A selected native analysis operation or I11 fixture has no required host.
    #[error("qualify: {cause} at {locus}")]
    QualificationHostRefusal {
        /// The stable reason qualification cannot execute.
        cause: QualificationCause,
        /// The missing production operation.
        locus: QualificationLocus,
    },
}

impl Error {
    /// Build an [`Error::Io`] for a failed read/write at `path`.
    pub fn io(path: impl Into<PathBuf>, source: io::Error) -> Self {
        Self::Io {
            path: path.into(),
            source,
        }
    }

    /// This error's stable failure category, independent of its message text.
    #[implements("FR-353-AC-5", "FR-353-AC-6")]
    pub fn code(&self) -> Code {
        match self {
            Self::Usage(_) => Code::Usage,
            Self::ConformanceSpawn { .. }
            | Self::ConformanceCheck { .. }
            | Self::ConformanceCiSpawn { .. }
            | Self::ConformanceCiFailed { .. } => Code::Conformance,
            Self::Io { .. } => Code::Io,
            Self::SeamProbeSpawn { .. }
            | Self::SeamProbeReadSource { .. }
            | Self::SeamProbeNormalBuildFailed { .. }
            | Self::SeamProbeOfflineRegistryUnavailable { .. }
            | Self::SeamProbeNormalBuildHasE0004 { .. }
            | Self::SeamProbeBuildUnexpectedlySucceeded { .. }
            | Self::SeamProbeMismatch { .. } => Code::SeamProbe,
            Self::StringEdgeFound { .. } => Code::StringEdge,
            Self::StringEdgeScan(_) => Code::StringEdgeScan,
            Self::ImportGraphParse { .. } => Code::ImportGraph,
            Self::RouteLintParse { .. } | Self::RouteLintFound { .. } => Code::RouteLint,
            Self::LimitLiteralsFound { .. } => Code::LimitLiterals,
            Self::TraceIdsFound { .. } => Code::TraceIds,
            Self::FunctionSizeFound { .. } => Code::FunctionSize,
            Self::CheckedInputFound { .. } => Code::CheckedInput,
            Self::CanonicalTypesFound { .. } => Code::CanonicalTypes,
            Self::CanonicalTypesSpawn { .. }
            | Self::CanonicalTypesCargoMetadata { .. }
            | Self::CanonicalTypesMetadataJson { .. }
            | Self::CanonicalTypesMetadata { .. }
            | Self::CanonicalTypesWireOwner { .. } => Code::Metadata,
            Self::ConsumerFacadesRead { .. }
            | Self::ConsumerFacadesInventoryMissing(_)
            | Self::ConsumerFacadesJson { .. }
            | Self::ConsumerFacadesMetadataSpawn { .. }
            | Self::ConsumerFacadesMetadataFailed { .. }
            | Self::ConsumerFacadesMetadataJson { .. }
            | Self::ConsumerFacadesMetadataMissing(_) => Code::ConsumerFacades,
            Self::FacadeTestsRefusal(_) => Code::FacadeTests,
            Self::TestSuitesUnknownLane { .. }
            | Self::TestSuitesLaneMismatch { .. }
            | Self::TestSuitesUnsupportedSelection { .. }
            | Self::TestSuitesUnknownPackage { .. } => Code::Usage,
            Self::TestSuitesIo { .. } | Self::TestSuitesArtifacts { .. } => Code::Io,
            Self::TestSuitesCargoFailed { .. } | Self::TestSuitesFound { .. } => Code::TestSuites,
            Self::RefinementReport { .. }
            | Self::RefinementCorpus { .. }
            | Self::RefinementRegistryBuild { .. }
            | Self::LayeringUnexpectedRun { .. } => Code::Refinement,
            Self::QualificationRefusal(_)
            | Self::QualificationScopeRefusal { .. }
            | Self::QualificationHostRefusal { .. } => Code::Qualification,
            Self::ExamplesCheckUnset { .. } | Self::ExamplesCheckMissing { .. } => {
                Code::ExamplesCheckInput
            }
            Self::ExamplesCheckSpawn { .. }
            | Self::ExamplesCheckFailed { .. }
            | Self::ExamplesCheckUnverified { .. } => Code::ExamplesCheck,
            Self::MergeGateRecipe(_) => Code::MergeGateRecipe,
            Self::ProofsKaniMissing
            | Self::ProofsFailed { .. }
            | Self::ProofsNoHarnesses { .. }
            | Self::ProofsMetadata(_) => Code::Proofs,
        }
    }

    /// Distinguish usage/environment failure (2) from a genuine content
    /// finding (1).
    ///
    /// A failed `cargo` exits with its own status, so a failing test run is
    /// not mistaken for a finding.
    #[implements("FR-353-AC-6")]
    pub fn exit_code(&self) -> u8 {
        if let Self::TestSuitesCargoFailed {
            status: Some(status),
            ..
        } = self
        {
            return u8::try_from(*status)
                .ok()
                .filter(|status| *status != 0)
                .unwrap_or(1);
        }
        match self.code() {
            Code::SeamProbe
            | Code::StringEdge
            | Code::ImportGraph
            | Code::RouteLint
            | Code::LimitLiterals
            | Code::TraceIds
            | Code::FunctionSize
            | Code::CheckedInput
            | Code::CanonicalTypes
            | Code::Conformance
            | Code::TestSuites
            | Code::MergeGateRecipe
            | Code::Proofs
            | Code::ExamplesCheck => 1,
            Code::Usage | Code::Io | Code::Metadata | Code::StringEdgeScan => 2,
            Code::ConsumerFacades => 2,
            Code::FacadeTests => 2,
            Code::Qualification => 2,
            Code::ExamplesCheckInput => 2,
            // FSpec FR-301's tool-failure code: the gate could not report.
            Code::Refinement => Verdict::ToolFailure.exit_code(),
        }
    }
}

/// This crate's own `Result` alias, fixed to [`Error`].
pub type Result<T> = std::result::Result<T, Error>;
