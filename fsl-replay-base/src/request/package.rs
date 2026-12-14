// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete raw checked-package input retained until native admission.

use super::{PackageMemberCause, ReplayRequestRefusal};
use crate::identity::SourceRefWire;
use filament_canonical::{Document, Node, NodeRef, ReadError};
use filament_contract_model::CheckedRefinementInternal;
use filament_contract_model::{
    read_checked_package, CheckedPackageDispatchResult, CheckedPackageEvidence,
    CheckedPackageIncomplete, CheckedPackageReadLimits, CheckedPackageRefusal, CheckedPackageV2,
};
use ix_trace_rs::implements;

/// A complete raw checked-package document, without an admission claim.
///
/// The package is read as one JSON document, but only what replay reads
/// outside admission stays in memory: the `name`, `contract_version`, `lock`
/// and `temporal_bindings` members and the facts of each `function` node.
/// Original bytes are retained unchanged so native admission still sees
/// noncanonical numbers and spellings.
#[derive(Clone)]
pub struct ReplayPackage {
    /// The root members replay reads; the semantic graph is not held.
    document: Document,
    /// Every `function` node of the semantic graph, read once.
    functions: Vec<FunctionRecord>,
    bytes: Vec<u8>,
}

impl std::fmt::Debug for ReplayPackage {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("ReplayPackage")
            .field("input_bytes", &self.bytes.len())
            .finish()
    }
}

impl PartialEq for ReplayPackage {
    fn eq(&self, other: &Self) -> bool {
        self.bytes == other.bytes
    }
}

impl Eq for ReplayPackage {}

impl ReplayPackage {
    /// Read one complete raw JSON document under the caller's byte ceiling.
    /// This checks JSON syntax only, not the checked-package contract.
    pub fn read(bytes: &[u8], max_input_bytes: u64) -> Result<Self, ReadError> {
        let full = filament_canonical::read(bytes, max_input_bytes)?;
        let functions = Self::function_records(&full);
        let document = retained_members(&full, bytes.len())?;
        drop(full);
        let mut retained = Vec::new();
        retained
            .try_reserve(bytes.len())
            .map_err(|_| ReadError::Allocation {
                requested: bytes.len(),
            })?;
        retained.extend_from_slice(bytes);
        Ok(Self {
            document,
            functions,
            bytes: retained,
        })
    }

    /// The original bytes passed to the native checked-package reader.
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Admit the complete original document using caller-supplied genuine
    /// evidence and native limits. No partial admitted package is returned.
    pub fn admit(
        &self,
        evidence: &CheckedPackageEvidence,
        limits: CheckedPackageReadLimits,
    ) -> Result<Box<CheckedPackageV2>, ReplayPackageAdmissionRefusal> {
        match read_checked_package(&self.bytes, limits, evidence) {
            CheckedPackageDispatchResult::AdmittedV2(package) => Ok(package),
            CheckedPackageDispatchResult::Refused(refusal) => {
                Err(ReplayPackageAdmissionRefusal::from_native(refusal))
            }
            CheckedPackageDispatchResult::Incomplete(limit) => {
                Err(ReplayPackageAdmissionRefusal::Incomplete(limit))
            }
            CheckedPackageDispatchResult::CatalogUnavailable(error) => {
                Err(ReplayPackageAdmissionRefusal::CatalogUnavailable(error))
            }
            CheckedPackageDispatchResult::HostAllocationFailed(failure) => {
                Err(ReplayPackageAdmissionRefusal::HostAllocationFailed(failure))
            }
        }
    }



    test_support_public!(pub(crate),
    /// FR-098-AC-34: every `function` node of a package document, in node
    /// order: its position, its node id, the single-segment name it declares
    /// (a declared function; a clause function declares none) and its
    /// recorded `check_mode` spelling. A node id leaves out `check_mode`, so
    /// the same function has the same id in the proving package and in its
    /// recompile.
    fn function_records(document: &Document) -> Vec<FunctionRecord> {
        let Some(Node::Array(nodes)) = member(document.root(), "semantic_graph")
            .and_then(|graph| member(graph, "nodes"))
            .map(|nodes| nodes.node())
        else {
            return Vec::new();
        };
        nodes
            .enumerate()
            .filter(|(_, node)| {
                matches!(
                    member(*node, "node_tag").map(|tag| tag.node()),
                    Some(Node::String(tag))
                        if filament_contract_model::CheckedNodeTag::from_wire(tag)
                            == Some(filament_contract_model::CheckedNodeTag::Function)
                )
            })
            .map(|(position, node)| FunctionRecord {
                position,
                // Only the small identity subtree is encoded. An encoding failure
                // cannot match a genuine emitted function ID.
                node_id: member(node, "node_id")
                    .map(|id| {
                        filament_canonical::to_vec(&id, filament_canonical::Limits::new(u64::MAX))
                            .unwrap_or_default()
                    })
                    .unwrap_or_else(|| b"null".to_vec()),
                name: member(node, "declaration")
                    .and_then(|declaration| member(declaration, "qualified_name"))
                    .and_then(|names| match names.node() {
                        Node::Array(mut names) if names.len() == 1 => names.next(),
                        _ => None,
                    })
                    .and_then(|name| match name.node() {
                        Node::String(name) => Some(name.to_owned()),
                        _ => None,
                    }),
                mode: member(node, "check_mode").and_then(|mode| match mode.node() {
                    Node::String(mode) => Some(mode.to_owned()),
                    _ => None,
                }),
            })
            .collect()
    }
    );


    /// The package name and the source references its lock names.
    pub fn name_and_sources(
        &self,
    ) -> Result<(String, Vec<crate::DefinitionSourceRef>), ReplayRequestRefusal> {
        let Descriptor { name, sources, .. } = self.descriptor()?;
        Ok((
            name,
            sources
                .into_iter()
                .map(crate::DefinitionSourceRef::from_wire)
                .collect(),
        ))
    }

}

/// Internal operations on [`ReplayPackage`] used by higher replay layers.
#[doc(hidden)]
pub trait ReplayPackageExt: Sized {
    /// The `function` nodes of the package's semantic graph, in node order.
    fn functions(&self) -> &[FunctionRecord];
    /// The checked package's identity and document-type contract version,
    /// read from its original document.
    fn package_id(&self) -> Result<crate::identity::PackageId, ReplayRequestRefusal>;
    /// FR-640 "Behavior", FR-640-AC-8: the `clocks` object the package's
    /// `temporal_bindings` rows record, each row's `clock_name` naming a
    /// member whose value is the row's `clock`. A row bound by a model
    /// binding name (`model-steps`, `model-time`) was derived from the model
    /// and is no member. The replay recompile compiles with exactly these
    /// configurations, so it runs under the clocks the proof ran under; the
    /// recompiled package's admission against these bytes judges every row.
    fn clocks(
        &self,
    ) -> Result<crate::shared_wire::request_clocks::RequestClocks, ReplayRequestRefusal>;
    fn dependency_clock_pointer(
        &self,
        clock_name: &str,
        cause: fsl_package_base::ClockSelectionCause,
    ) -> Option<String>;
    fn is_program_source(
        &self,
        source: &fsl_foundation::source::provenance::RawSourceRef,
    ) -> bool;
    /// FR-098-AC-34: the recorded mode of each declared function, by name,
    /// which the recompile checks that function's body under. A node whose
    /// member is absent or not `linked`/`kernel` selects nothing: the
    /// native reader refuses it at admission (FR-952-AC-4).
    fn function_modes(
        &self,
    ) -> std::collections::BTreeMap<String, filament_semantic_value::checking::CheckMode>;
    /// FR-098-AC-34, FR-952: the check mode the replay recompile requests for
    /// function bodies, read from the `check_mode` member of the package's
    /// `function` nodes. A function body checked under `Kernel` records
    /// `kernel`; a declared clause function (`precondition`, `invariant`)
    /// records `linked` whatever mode was requested. The checker applies the
    /// requested mode to bodies only and always checks a declared clause
    /// under `Linked`, so a recompile under the mode a `kernel` node records
    /// reproduces each function's own mode: the bodies `Kernel`, every
    /// declared clause `Linked`. A package with no `kernel` node is
    /// recompiled `Linked`. A node whose member is
    /// absent or not `linked`/`kernel` selects nothing here: the native
    /// reader refuses it at admission (FR-952-AC-4), after the recompile.
    fn check_mode(&self) -> filament_semantic_value::checking::CheckMode;
    fn descriptor(&self) -> Result<Descriptor, ReplayRequestRefusal>;
}

impl ReplayPackageExt for ReplayPackage {
    fn functions(&self) -> &[FunctionRecord] {
        &self.functions
    }
    #[implements("FR-404-AC-2", "FR-404-AC-5")]
    fn package_id(&self) -> Result<crate::identity::PackageId, ReplayRequestRefusal> {
        let root = self.document.root();
        let identity = string(required(root, "name", "/package")?, "/package/name")?.to_owned();
        let version = string(
            required(root, "contract_version", "/package")?,
            "/package/contract_version",
        )?
        .to_owned();
        Ok(crate::identity::PackageId::from_package_members(
            identity, version,
        ))
    }
    fn clocks(
        &self,
    ) -> Result<crate::shared_wire::request_clocks::RequestClocks, ReplayRequestRefusal> {
        const ROWS: &str = "/package/temporal_bindings";
        let mut members = std::collections::BTreeMap::new();
        if let Some(rows) = member(self.document.root(), "temporal_bindings") {
            for (index, row) in array(rows, ROWS)?.enumerate() {
                let pointer = format!("{ROWS}/{index}");
                let name = string(
                    required(row, "clock_name", &pointer)?,
                    &format!("{pointer}/clock_name"),
                )?;
                if fsl_package_base::is_model_binding_name(name) {
                    continue;
                }
                let at = format!("{pointer}/clock");
                let clock = serde_json::from_value(json_value(
                    required(row, "clock", &pointer)?,
                    CLOCK_OBJECT_LEVELS,
                ))
                .map_err(|_| field_refusal(&at, PackageMemberCause::WrongKind))?;
                members.entry(name.to_owned()).or_insert(clock);
            }
        }

        // FR-640-AC-11: a dependency's clock selection belongs to the
        // proving package's lock, not to its program `temporal_bindings`.
        // The dependency rows take precedence if the same role is also used
        // by the program; replay uses one configuration per role across the
        // checked closure.
        const DEPENDENCY_ROWS: &str = "/package/lock/dependency_clock_selections";
        let mut dependency_members = std::collections::BTreeMap::new();
        if let Some(lock) = member(self.document.root(), "lock") {
            if let Some(rows) = member(lock, "dependency_clock_selections") {
                for (index, row) in array(rows, DEPENDENCY_ROWS)?.enumerate() {
                    let pointer = format!("{DEPENDENCY_ROWS}/{index}");
                    let name = string(
                        required(row, "clock_name", &pointer)?,
                        &format!("{pointer}/clock_name"),
                    )?;
                    let clock_at = format!("{pointer}/clock");
                    let clock = serde_json::from_value(json_value(
                        required(row, "clock", &pointer)?,
                        CLOCK_OBJECT_LEVELS,
                    ))
                    .map_err(|_| field_refusal(&clock_at, PackageMemberCause::WrongKind))?;
                    dependency_members.insert(name.to_owned(), clock);
                }
            }
        }
        let Some(lock) = member(self.document.root(), "lock") else {
            return crate::shared_wire::request_clocks::RequestClocks::new(members).map_err(|invalid| {
                field_refusal(
                    &format!("{ROWS}/{}", invalid.clock),
                    PackageMemberCause::WrongKind,
                )
            });
        };
        let Some(source_rows) = member(lock, "sources") else {
            return crate::shared_wire::request_clocks::RequestClocks::new(members).map_err(|invalid| {
                field_refusal(
                    &format!("{ROWS}/{}", invalid.clock),
                    PackageMemberCause::WrongKind,
                )
            });
        };
        let source_rows = array(source_rows, "/package/lock/sources")?;
        let source = source_rows
            .into_iter()
            .next()
            .ok_or_else(|| field_refusal("/package/lock/sources", PackageMemberCause::Missing))?;
        let authority = string(
            required(source, "authority", "/package/lock/sources/0")?,
            "/package/lock/sources/0/authority",
        )?
        .to_owned();
        let identity = string(
            required(source, "identity", "/package/lock/sources/0")?,
            "/package/lock/sources/0/identity",
        )?
        .to_owned();
        crate::shared_wire::request_clocks::RequestClocks::for_replay(
            (authority, identity),
            members,
            dependency_members,
        )
            .map_err(|invalid| {
                field_refusal(
                    &format!("{ROWS}/{}", invalid.clock),
                    PackageMemberCause::WrongKind,
                )
            })
    }
    fn dependency_clock_pointer(
        &self,
        clock_name: &str,
        cause: fsl_package_base::ClockSelectionCause,
    ) -> Option<String> {
        use fsl_package_base::ClockSelectionCause;
        const ROOT: &str = "/package/lock/dependency_clock_selections";
        if cause == ClockSelectionCause::MissingClockSelection {
            return Some(ROOT.to_owned());
        }
        let rows = member(self.document.root(), "lock")
            .and_then(|lock| member(lock, "dependency_clock_selections"))?;
        let rows = match rows.node() {
            Node::Array(rows) => rows,
            _ => return None,
        };
        rows.into_iter().enumerate().find_map(|(index, row)| {
            let name = match member(row, "clock_name")?.node() {
                Node::String(name) => name,
                _ => return None,
            };
            (name == clock_name).then(|| match cause {
                ClockSelectionCause::ClockKindMismatch => {
                    format!("{ROOT}/{index}/clock/kind")
                }
                ClockSelectionCause::UnusedClockSelection => format!("{ROOT}/{index}"),
                _ => ROOT.to_owned(),
            })
        })
    }
    fn is_program_source(
        &self,
        source: &fsl_foundation::source::provenance::RawSourceRef,
    ) -> bool {
        let Some(lock) = member(self.document.root(), "lock") else {
            return true;
        };
        let Some(rows) = member(lock, "sources") else {
            return true;
        };
        let Ok(rows) = array(rows, "/package/lock/sources") else {
            return true;
        };
        let Some(first) = rows.into_iter().next() else {
            return true;
        };
        let authority = member(first, "authority").and_then(|node| match node.node() {
            Node::String(value) => Some(value),
            _ => None,
        });
        let identity = member(first, "identity").and_then(|node| match node.node() {
            Node::String(value) => Some(value),
            _ => None,
        });
        authority == Some(source.authority()) && identity == Some(source.identity())
    }
    #[ix_trace_rs::string_edge]
    fn function_modes(
        &self,
    ) -> std::collections::BTreeMap<String, filament_semantic_value::checking::CheckMode> {
        use filament_semantic_value::checking::CheckMode;
        self.functions
            .iter()
            .filter_map(|record| {
                let mode = match record.mode.as_deref()? {
                    "linked" => CheckMode::Linked,
                    "kernel" => CheckMode::Kernel,
                    _ => return None,
                };
                Some((record.name.clone()?, mode))
            })
            .collect()
    }
    fn check_mode(&self) -> filament_semantic_value::checking::CheckMode {
        use filament_semantic_value::checking::CheckMode;
        let kernel = self
            .functions
            .iter()
            .any(|record| record.mode.as_deref() == Some("kernel"));
        if kernel {
            CheckMode::Kernel
        } else {
            CheckMode::Linked
        }
    }
    fn descriptor(&self) -> Result<Descriptor, ReplayRequestRefusal> {
        let root = self.document.root();
        let name = string(required(root, "name", "/package")?, "/package/name")?.to_owned();
        let lock = required(root, "lock", "/package")?;
        let sources_node = required(lock, "sources", "/package/lock")?;
        let sources = array(sources_node, "/package/lock/sources")?
            .enumerate()
            .map(|(index, source)| {
                let pointer = format!("/package/lock/sources/{index}");
                Ok((
                    string(
                        required(source, "authority", &pointer)?,
                        &format!("{pointer}/authority"),
                    )?
                    .to_owned(),
                    string(
                        required(source, "identity", &pointer)?,
                        &format!("{pointer}/identity"),
                    )?
                    .to_owned(),
                ))
            })
            .collect::<Result<Vec<_>, ReplayRequestRefusal>>()?;
        let refinement_internals = member(lock, "refinement_internals")
            .map(|rows| read_internals(rows, "/package/lock/refinement_internals"))
            .transpose()?;
        Ok(Descriptor {
            name,
            sources,
            refinement_internals,
        })
    }
}

#[doc(hidden)]
pub struct Descriptor {
    #[doc(hidden)]
    pub name: String,
    #[doc(hidden)]
    pub sources: Vec<SourceRefWire>,
    #[doc(hidden)]
    pub refinement_internals: Option<Vec<CheckedRefinementInternal>>,
}

fn read_internals(
    value: NodeRef<'_>,
    pointer: &str,
) -> Result<Vec<CheckedRefinementInternal>, ReplayRequestRefusal> {
    array(value, pointer)?
        .enumerate()
        .map(|(index, row)| {
            let pointer = format!("{pointer}/{index}");
            let refinement = string(
                required(row, "refinement", &pointer)?,
                &format!("{pointer}/refinement"),
            )?
            .into();
            let internal = array(
                required(row, "internal", &pointer)?,
                &format!("{pointer}/internal"),
            )?
            .enumerate()
            .map(|(index, value)| {
                string(value, &format!("{pointer}/internal/{index}")).map(Into::into)
            })
            .collect::<Result<Vec<_>, _>>()?;
            Ok(CheckedRefinementInternal {
                refinement,
                internal,
            })
        })
        .collect()
}

fn required<'document>(
    value: NodeRef<'document>,
    key: &str,
    pointer: &str,
) -> Result<NodeRef<'document>, ReplayRequestRefusal> {
    if !matches!(value.node(), Node::Object(_)) {
        return Err(field_refusal(pointer, PackageMemberCause::WrongKind));
    }
    member(value, key)
        .ok_or_else(|| field_refusal(&format!("{pointer}/{key}"), PackageMemberCause::Missing))
}

fn string<'document>(
    value: NodeRef<'document>,
    pointer: &str,
) -> Result<&'document str, ReplayRequestRefusal> {
    match value.node() {
        Node::String(text) => Ok(text),
        _ => Err(field_refusal(pointer, PackageMemberCause::WrongKind)),
    }
}

fn array<'document>(
    value: NodeRef<'document>,
    pointer: &str,
) -> Result<filament_canonical::Items<'document>, ReplayRequestRefusal> {
    match value.node() {
        Node::Array(values) => Ok(values),
        _ => Err(field_refusal(pointer, PackageMemberCause::WrongKind)),
    }
}

fn field_refusal(pointer: &str, cause: PackageMemberCause) -> ReplayRequestRefusal {
    ReplayRequestRefusal::PackageMember {
        pointer: pointer.to_owned(),
        cause,
    }
}

/// The native refusal or resource stop while admitting a replay's package.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ReplayPackageAdmissionRefusal {
    /// The native reader rejected the whole package, retaining all native data.
    #[error("replay package refused at {pointer}: {reason}", pointer = package_pointer(.refusal.loci.first().and_then(|locus| locus.path.as_ref()).map(|path| path.as_str())), reason = refusal_reason(.refusal, .cause.as_deref()))]
    Refused {
        /// The complete native refusal.
        refusal: Box<CheckedPackageRefusal>,
        /// The native serde-owned cause spelling, retained without a copied catalog.
        cause: Option<Box<str>>,
    },
    /// The native cause no longer has its published unit-variant wire shape.
    #[error("native checked-package cause is not its catalogued string: {reason}", reason = refusal_reason(.refusal, None))]
    Catalog {
        /// The original refusal, never replaced by a fabricated native failure.
        refusal: Box<CheckedPackageRefusal>,
    },
    /// The native reader exhausted a caller-selected package-read ceiling.
    #[error("replay package read exhausted its {} limit at {} (bound {}, consumed {})", limit_word(.0.limit_kind), package_pointer(.0.path.as_ref().map(|path| path.as_str())), .0.limit, .0.consumed)]
    Incomplete(CheckedPackageIncomplete),
    /// The native reader's operation catalog is unreadable; nothing was judged.
    #[error("replay package reader catalog unavailable: {0}")]
    CatalogUnavailable(filament_contract_model::CatalogReadError),
    /// The host refused an allocation the read had admitted: a tool fault, not a
    /// judgement of the package.
    #[error(
        "host allocation failed while reading the package {}: requested {} bytes after {} bytes were admitted",
        stage_words(.0.stage),
        .0.requested,
        .0.consumed
    )]
    HostAllocationFailed(filament_contract_model::CheckedPackageHostAllocationFailed),
}

impl ReplayPackageAdmissionRefusal {
    fn from_native(refusal: CheckedPackageRefusal) -> Self {
        let cause = match refusal.cause {
            None => None,
            Some(cause) => match serde_json::to_value(cause) {
                Ok(serde_json::Value::String(spelling)) => Some(spelling.into_boxed_str()),
                _ => {
                    return Self::Catalog {
                        refusal: Box::new(refusal),
                    };
                }
            },
        };
        Self::Refused {
            refusal: Box::new(refusal),
            cause,
        }
    }

    /// The FSL catalog mapping of the native reader's typed result.
    #[must_use]
    pub fn code(&self) -> fsl_foundation::Code {
        match self {
            Self::Refused { refusal, .. } => {
                fsl_package_read::checked_package_refusal_code(refusal.code)
            }
            Self::Catalog { .. } | Self::CatalogUnavailable(_) => {
                fsl_foundation::Code::RuntimeInvariant
            }
            Self::Incomplete(_) => fsl_foundation::Code::StageLimitExceeded,
            Self::HostAllocationFailed(_) => fsl_foundation::Code::RuntimeInvariant,
        }
    }

    /// The stage limit this refusal reached, naming its setting, bound and
    /// attempted count, when it is a reader ceiling (FR-255-AC-58).
    #[must_use]
    pub fn limit(&self) -> Option<fsl_foundation::diagnostic::LimitExceeded> {
        match self {
            Self::Incomplete(incomplete) => Some(fsl_package_read::internal::package_admission::incomplete_limit(incomplete)),
            _ => None,
        }
    }

    /// The native reader's cause, without rewriting its vocabulary.
    #[must_use]
    pub fn cause(&self) -> Option<&str> {
        match self {
            Self::Refused { cause, .. } => cause.as_deref(),
            Self::Catalog { .. }
            | Self::CatalogUnavailable(_)
            | Self::Incomplete(_)
            | Self::HostAllocationFailed(_) => None,
        }
    }

    /// The primary native pointer prefixed with the request's package member.
    #[must_use]
    pub fn pointer(&self) -> String {
        let path = match self {
            Self::Refused { refusal, .. } | Self::Catalog { refusal } => {
                refusal.loci.first().and_then(|locus| locus.path.as_ref())
            }
            Self::Incomplete(limit) => limit.path.as_ref(),
            Self::CatalogUnavailable(_) | Self::HostAllocationFailed(_) => None,
        };
        package_pointer(path.map(|path| path.as_str()))
    }
}

pub(super) fn member<'document>(
    value: NodeRef<'document>,
    name: &str,
) -> Option<NodeRef<'document>> {
    let Node::Object(members) = value.node() else {
        return None;
    };
    members
        .into_iter()
        .find(|(key, _)| *key == name)
        .map(|(_, value)| value)
}

fn package_pointer(native: Option<&str>) -> String {
    format!("/package{}", native.unwrap_or_default())
}

/// What the native reader found wrong with the package, in words, followed by
/// the native cause spelling when it has one.
fn refusal_reason(refusal: &CheckedPackageRefusal, cause: Option<&str>) -> String {
    use filament_contract_model::CheckedPackageRefusalCode as Code;
    let mut reason = match refusal.code {
        Code::UnknownContractVersion => match refusal.contract_version.as_deref() {
            Some(version) => format!("the contract version `{version}` is not one this reader knows"),
            None => "the contract version is not one this reader knows".to_owned(),
        },
        Code::MalformedWire => "the package is not a readable checked-package document".to_owned(),
        Code::DuplicateMember => "an object repeats a member name".to_owned(),
        Code::UnknownMember => "an object carries a member the package format does not have".to_owned(),
        Code::NoncanonicalWire => {
            "the package bytes are not canonical JSON; write the package exactly as `fsl compile` wrote it".to_owned()
        }
        Code::UnknownRequiredCapability => "the package requires a capability this reader does not hold".to_owned(),
        Code::InvalidSemanticGraph => "the package's semantic graph is invalid".to_owned(),
        Code::InvalidSourceMap => "the package's source map is invalid or incomplete".to_owned(),
        Code::UnsupportedNodeTag => "the package's semantic graph holds a node kind this reader does not know".to_owned(),
        Code::UnsupportedConstruct => "the package holds a construct this reader does not support".to_owned(),
        Code::MissingDeclaration => "the package names a declaration it does not declare".to_owned(),
        Code::InvalidModelBinding => "the package binds a model member it may not bind".to_owned(),
        Code::InvalidPackage => "an operation in the package is not a catalogued operation".to_owned(),
        Code::IllTyped => "an operation in the package is applied to a value of the wrong type".to_owned(),
        Code::AmbiguousDeclaration => "two declarations of the package have one name".to_owned(),
        Code::MissingImport => "a domain package the package selects was not supplied".to_owned(),
        Code::UnknownProfile => "a temporal clause names an unknown profile".to_owned(),
        Code::WrongSnapshot => "the package does not match the supplied snapshot".to_owned(),
        Code::InvalidTimedModel => "the package's timed model is invalid".to_owned(),
    };
    if let Some(cause) = cause {
        reason.push_str(&format!(" (cause {cause})"));
    }
    if let Some(pointer) = &refusal.document_pointer {
        reason.push_str(&format!(" at document member {}", pointer.as_str()));
    }
    reason
}

/// The word for a native package-read ceiling.
fn limit_word(limit: filament_contract_model::CheckedPackageLimit) -> &'static str {
    use filament_contract_model::CheckedPackageLimit as Limit;
    match limit {
        Limit::Bytes => "bytes",
        Limit::Nodes => "nodes",
        Limit::Edges => "edges",
        Limit::Occurrences => "occurrences",
        Limit::Diagnostics => "diagnostics",
        Limit::Work => "work",
    }
}

/// The words for the native read stage a host allocation failed in.
fn stage_words(stage: filament_contract_model::PackageReadStage) -> &'static str {
    use filament_contract_model::PackageReadStage as Stage;
    match stage {
        Stage::Envelope => "bytes",
        Stage::Canonical => "canonical comparison",
        Stage::WireDecode => "wire decode",
        Stage::WireChecks => "wire checks",
        Stage::NodeIndex => "node index",
        Stage::Lock => "lock and dependencies",
        Stage::ModelDocument => "model document",
        Stage::Graph => "semantic graph",
        Stage::SourceMap => "source map",
        Stage::Equivalence => "equivalence occurrences",
        Stage::Extension => "extension regions",
        Stage::Capabilities => "capability report",
        Stage::Diagnostics => "diagnostics",
        Stage::OperationEffects => "operation effects",
        Stage::OperationBodies => "operation bodies",
        Stage::CheckedTermData => "checked term data",
        Stage::TypeInvariantForms => "type invariant forms",
        Stage::Retained => "retained structures",
    }
}

/// The objects a clock configuration nests: itself, and an exact number
/// inside it.
const CLOCK_OBJECT_LEVELS: u8 = 2;

/// A clock configuration node as JSON: its objects and strings, which are
/// every member a configuration has. Any other node, and an object below
/// [`CLOCK_OBJECT_LEVELS`], becomes `null`, which no configuration admits; so
/// the tree this builds, and every walk of it, is as deep as a configuration
/// and no deeper, whatever the request nests there (ADR-030 D-1).
fn json_value(value: NodeRef<'_>, levels: u8) -> serde_json::Value {
    match value.node() {
        Node::String(text) => serde_json::Value::String(text.to_owned()),
        Node::Object(members) => levels
            .checked_sub(1)
            .map_or(serde_json::Value::Null, |below| {
                serde_json::Value::Object(
                    members
                        .into_iter()
                        .map(|(key, value)| (key.to_owned(), json_value(value, below)))
                        .collect(),
                )
            }),
        Node::Null | Node::Bool(_) | Node::Number(_) | Node::Array(_) => serde_json::Value::Null,
    }
}

#[cfg(test)]
mod tests;

/// A `function` node of a package document (FR-098-AC-34).
#[derive(Clone, Debug, Eq, PartialEq)]
#[doc(hidden)]
pub struct FunctionRecord {
    /// The node's position in `/semantic_graph/nodes`.
    #[doc(hidden)]
    pub position: usize,
    /// The node id, as its canonical JSON spelling.
    #[doc(hidden)]
    pub node_id: Vec<u8>,
    /// The name a declared function declares; `None` for a clause function.
    pub(crate) name: Option<String>,
    /// The recorded `check_mode` spelling, when present.
    #[doc(hidden)]
    pub mode: Option<String>,
}

/// A document holding only the root members of `full` that replay reads after
/// the read: `lock`, `name` and `temporal_bindings`, each as it stands. A
/// root that is not an object stays a non-object, which those readers refuse
/// as they did before. Numbers are re-spelled canonically, which no reader of
/// these members observes (`json_value` reads a number as null).
fn retained_members(full: &Document, input_len: usize) -> Result<Document, ReadError> {
    let allocation = |_| ReadError::Allocation {
        requested: input_len,
    };
    let root = full.root();
    if !matches!(root.node(), Node::Object(_)) {
        return filament_canonical::read(b"null", u64::MAX);
    }
    let mut bytes = vec![b'{'];
    for key in ["contract_version", "lock", "name", "temporal_bindings"] {
        let Some(value) = member(root, key) else {
            continue;
        };
        if bytes.len() > 1 {
            bytes.push(b',');
        }
        bytes.extend_from_slice(format!("\"{key}\":").as_bytes());
        bytes.extend(
            filament_canonical::to_vec(&value, filament_canonical::Limits::new(u64::MAX))
                .map_err(allocation)?,
        );
    }
    bytes.push(b'}');
    filament_canonical::read(&bytes, u64::MAX)
}
