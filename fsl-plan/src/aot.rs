// SPDX-License-Identifier: AGPL-3.0-or-later
//! The owned, versioned plan projection used by generated Rust crates.

mod activation;
mod call;
mod embedded;
mod evaluation;
mod execution;
pub mod framing;
mod operands;
mod operations;
mod reader;
mod reader_lowering;
mod runtime;
mod validate;

use filament_exact::{NodeKey, Stop};
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::canonical_json;
use fsl_foundation::identity_text::{self, WireLimits};
use fsl_foundation::runtime_value_path_wire::OccurrenceWire;
use fsl_foundation::value_wire::ValueWireError;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::{CallKind, Function, FunctionId, OpId, Plan, Terminator};

pub use self::activation::CallFrame;
pub use self::embedded::{
    with_embedded_function, EmbeddedAuthorities, EmbeddedFunction, EmbeddedReadError,
};
pub use self::execution::ExecutionHalt;
use self::operations::FrozenOperation;
pub use self::reader::{with_reader_runtime, ReaderInput};
pub use self::reader_lowering::lower_reader_function;
pub use self::runtime::RuntimePlan;
pub use crate::executor::Executor as RuntimeState;

const VERSION: &str = "filament.aot-plan/v1";

/// A validated package or plan digest with canonical lower-case spelling.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ContentDigest([u8; 32]);

impl ContentDigest {
    /// The digest of the exact admitted package bytes.
    #[must_use]
    pub fn package(bytes: &[u8]) -> Self {
        Self(Sha256::digest(bytes).into())
    }

    /// The version-domain digest of the exact encoded projection bytes.
    #[must_use]
    pub fn plan(bytes: &[u8]) -> Self {
        let mut hash = Sha256::new();
        hash.update(VERSION.as_bytes());
        hash.update([0]);
        hash.update(bytes);
        Self(hash.finalize().into())
    }
}

impl std::fmt::Display for ContentDigest {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for byte in self.0 {
            write!(out, "{byte:02x}")?;
        }
        Ok(())
    }
}

impl std::str::FromStr for ContentDigest {
    type Err = ProjectionError;

    fn from_str(spelling: &str) -> Result<Self, Self::Err> {
        let bytes = spelling.as_bytes();
        if bytes.len() != 64 {
            return Err(ProjectionError::Binding);
        }
        let mut digest = [0; 32];
        for (pair, byte) in bytes.chunks_exact(2).zip(&mut digest) {
            let nibble = |digit| match digit {
                b'0'..=b'9' => Ok(digit - b'0'),
                b'a'..=b'f' => Ok(digit - b'a' + 10),
                _ => Err(ProjectionError::Binding),
            };
            *byte = (nibble(pair[0])? << 4) | nibble(pair[1])?;
        }
        Ok(Self(digest))
    }
}

/// A plan-projection refusal or validation failure.
#[derive(Debug, thiserror::Error)]
pub enum ProjectionError {
    /// The plan uses a construct whose runtime data is not transportable.
    #[error("unsupported AOT construct: {construct}")]
    Unsupported {
        /// Checked operation or form name.
        construct: &'static str,
        /// Checked location of the operation.
        location: Box<filament_semantic_value::location::ExpressionLocation>,
    },
    /// The byte bound refused reading or materialization.
    #[error("AOT plan exceeds its {0}-byte limit")]
    ByteLimit(usize),
    /// A different wire version was supplied.
    #[error("unsupported AOT plan version")]
    Version,
    /// Canonical bytes or checked binding did not match.
    #[error("AOT plan does not match its canonical form or checked binding")]
    Binding,
    /// A reference in the projection is invalid.
    #[error("invalid AOT plan reference: {0}")]
    Reference(&'static str),
    /// A value, location, or identity stopped under the supplied limits.
    #[error("AOT plan encoding or decoding stopped")]
    Stop(Stop),
    /// A shared checked-value or identity codec refused the representation.
    #[error("invalid AOT plan semantic value or identity: {0}")]
    Value(#[from] ValueWireError),
    /// The authoritative bytes-only package reader refused the selected function.
    #[error("AOT reader did not prepare the selected callable: {0:?}")]
    Reader(Box<fsl_package_read::CallableReadFailure>),
    /// A checked reader body used a construct outside the shared lowering.
    #[error("checked AOT body is outside lowering coverage: {0:?}")]
    Outside(Box<fsl_eval::execution::coverage::OutsideCoverage>),
    /// Translation stopped under the original preparation limits or cancellation.
    #[error("AOT plan preparation stopped: {0:?}")]
    Prepare(fsl_eval::execution::PrepareFailure),
    /// The typed JSON representation failed to decode.
    #[error("invalid AOT plan document: {0}")]
    Document(#[from] serde_json::Error),
    /// The canonical encoder refused the document.
    #[error("AOT plan canonicalization failed: {0}")]
    Canonical(#[from] canonical_json::CanonicalJsonError),
}

impl From<Stop> for ProjectionError {
    fn from(stop: Stop) -> Self {
        Self::Stop(stop)
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    occurrence: OccurrenceWire,
    function: FunctionId,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    version: String,
    package_digest: String,
    entries: Vec<Entry>,
    functions: Vec<Function>,
    identities: Vec<Option<String>>,
    operations: Vec<FrozenOperation>,
}

/// The private-schema projection and its bound checked entry points.
pub struct Projection(Document);

impl Projection {
    /// Lower the selected source functions from the graph that owns the strict E5 read.
    pub fn lower_source(
        entries: &[(&OccurrenceKey, usize)],
        read: &fsl_package::OriginalPackageRead<'_>,
        limits: &WireLimits<'_>,
        meter: &mut fsl_eval::execution::PrepareSteps<'_>,
    ) -> Result<Self, ProjectionError> {
        let read = read.admitted_read();
        let source = read.source().checker_record();
        for &(occurrence, index) in entries {
            let identity = source
                .function_identity_at(index)
                .ok_or(ProjectionError::Binding)?;
            let function = source
                .checked()
                .functions()
                .function_state(index)
                .ok_or(ProjectionError::Binding)?;
            let bound =
                source
                    .occurrences(limits.bounds, limits.storage)?
                    .any(|(node, origin, at)| {
                        &node == occurrence.node()
                            && &origin == occurrence.origin()
                            && (at == function.body().location() || node == identity)
                    });
            if !bound {
                return Err(ProjectionError::Binding);
            }
        }
        let roots = entries
            .iter()
            .map(|(_, index)| crate::Root::Function(*index))
            .collect::<Vec<_>>();
        let lowered = crate::lower(source, &roots, crate::coverage(), meter)
            .map_err(ProjectionError::Prepare)?;
        let entries = entries
            .iter()
            .zip(lowered.roots)
            .map(|(&(occurrence, _), id)| {
                id.map(|id| (occurrence, id))
                    .map_err(|outside| ProjectionError::Outside(Box::new(outside)))
            })
            .collect::<Result<Vec<_>, _>>()?;
        Self::freeze(
            lowered.plan,
            &entries,
            ContentDigest::package(read.canonical_bytes()),
            limits,
        )
    }

    /// Freeze one lowered plan and its caller-selected entries in request order.
    #[implements("FR-1059-AC-5")]
    fn freeze(
        plan: Plan<'_>,
        entries: &[(&OccurrenceKey, FunctionId)],
        package_digest: ContentDigest,
        limits: &WireLimits<'_>,
    ) -> Result<Self, ProjectionError> {
        let entries = entries
            .iter()
            .map(|(occurrence, function)| {
                limits.bounds.poll()?;
                Ok(Entry {
                    occurrence: OccurrenceWire::of(occurrence, limits)?,
                    function: *function,
                })
            })
            .collect::<Result<_, ProjectionError>>()?;
        let identities = plan
            .identities
            .iter()
            .map(|key| {
                key.as_ref()
                    .map(|key| identity_text::node_text(key, limits))
                    .transpose()
            })
            .collect::<Result<_, _>>()?;
        let operations = plan
            .ops
            .into_iter()
            .map(|op| FrozenOperation::freeze(op, limits))
            .collect::<Result<_, _>>()?;
        let document = Document {
            version: VERSION.to_owned(),
            package_digest: package_digest.to_string(),
            entries,
            functions: plan.functions,
            identities,
            operations,
        };
        document.validate(limits)?;
        Ok(Self(document))
    }

    /// Encode the projection's exact canonical bytes up to the supplied byte limit.
    #[implements("FR-1059-AC-5")]
    pub fn encode(&self, max_bytes: usize) -> Result<Vec<u8>, ProjectionError> {
        let bytes = canonical_json::encode(&self.0)?;
        if bytes.len() > max_bytes {
            return Err(ProjectionError::ByteLimit(max_bytes));
        }
        Ok(bytes)
    }

    /// Read the exact canonical projection and compare its independently supplied binding.
    #[implements("FR-1059-AC-6")]
    pub fn read(
        bytes: &[u8],
        max_bytes: usize,
        package_digest: ContentDigest,
        plan_digest: ContentDigest,
        entries: &[&OccurrenceKey],
        limits: &WireLimits<'_>,
    ) -> Result<Self, ProjectionError> {
        if bytes.len() > max_bytes {
            return Err(ProjectionError::ByteLimit(max_bytes));
        }
        limits.bounds.poll()?;
        if ContentDigest::plan(bytes) != plan_digest {
            return Err(ProjectionError::Binding);
        }
        let document: Document = serde_json::from_slice(bytes)?;
        if document.version != VERSION {
            return Err(ProjectionError::Version);
        }
        if document.package_digest != package_digest.to_string()
            || document.entries.len() != entries.len()
            || canonical_json::encode(&document)? != bytes
        {
            return Err(ProjectionError::Binding);
        }
        for (embedded, expected) in document.entries.iter().zip(entries) {
            if embedded.occurrence != OccurrenceWire::of(expected, limits)? {
                return Err(ProjectionError::Binding);
            }
        }
        document.validate(limits)?;
        Ok(Self(document))
    }

    /// The selected function ids in request order.
    pub fn entries(&self) -> impl ExactSizeIterator<Item = FunctionId> + '_ {
        self.0.entries.iter().map(|entry| entry.function)
    }

    /// The closed typed control-flow plan used by the Rust renderer.
    #[must_use]
    pub fn functions(&self) -> &[Function] {
        &self.0.functions
    }

    /// The checked source location for a rendered kernel or machine check.
    #[must_use]
    pub fn operation_location(&self, id: OpId) -> Option<ExpressionLocation> {
        self.0
            .operations
            .get(id.0)
            .map(|op| op.location.clone().read())
    }

    /// Check the current standalone runtime's entry capabilities before rendering or launch.
    /// All instruction kinds and the ordinary return, jump and branch transfers are available.
    /// Direct calls use the shared executor. Heap activations and tail calls are refused at their checked sites.
    pub fn check_embedded_function(&self) -> Result<FunctionId, ProjectionError> {
        let [entry] = self.0.entries.as_slice() else {
            return Err(ProjectionError::Reference(
                "standalone runtime expects one selected entry",
            ));
        };
        for function in &self.0.functions {
            for block in &function.blocks {
                let (construct, location) = match &block.end {
                    Terminator::Call {
                        kind: CallKind::Activation,
                        location,
                        ..
                    } => ("call requiring a heap activation", location),
                    Terminator::TailCall { location, .. } => ("tail call", location),
                    Terminator::Call {
                        kind: CallKind::Native,
                        ..
                    }
                    | Terminator::Return(_)
                    | Terminator::Jump(_)
                    | Terminator::Branch { .. } => continue,
                };
                return Err(ProjectionError::Unsupported {
                    construct,
                    location: Box::new(location.clone()),
                });
            }
        }
        Ok(entry.function)
    }

    /// Restore a selected call-frame identity using the shared structural codec.
    pub fn function_identity(
        &self,
        function: FunctionId,
        limits: &WireLimits<'_>,
    ) -> Result<Option<NodeKey>, ProjectionError> {
        self.0
            .identities
            .get(function.0)
            .ok_or(ProjectionError::Reference("function identity"))?
            .as_ref()
            .map(|key| {
                identity_text::node_from_text(key, limits)?
                    .ok_or(ProjectionError::Reference("checked function identity"))
            })
            .transpose()
    }
}

pub(crate) mod location {
    use filament_semantic_value::location::ExpressionLocation;
    use fsl_foundation::expression_location_wire::ExpressionLocationWire;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    pub(crate) fn serialize<S: Serializer>(
        location: &ExpressionLocation,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        ExpressionLocationWire::of(location).serialize(serializer)
    }

    pub(crate) fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<ExpressionLocation, D::Error> {
        Ok(ExpressionLocationWire::deserialize(deserializer)?.read())
    }
}

pub(crate) mod word {
    use serde::{Deserialize, Deserializer, Serializer};

    pub(crate) fn serialize<S: Serializer>(word: &i64, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(word)
    }

    pub(crate) fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<i64, D::Error> {
        let spelling = String::deserialize(deserializer)?;
        let word = spelling.parse::<i64>().map_err(serde::de::Error::custom)?;
        if spelling != word.to_string() {
            return Err(serde::de::Error::custom("noncanonical register word"));
        }
        Ok(word)
    }
}
