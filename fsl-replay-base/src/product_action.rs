// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-196's canonical semantic action bodies, and the admission of a
//! `FreeDelays` body at a mixed given/free workload race state (FR-202,
//! FR-204).
//!
//! [`ProductAction`] is the closed body form: `["identity",schedule]`,
//! `["post-state",product_key]`, `["terminal-stutter"]`, `["delay"]`,
//! `["enter-idle-delay"]`, `["enter-idle-tail"]`, `["idle-delay"]`, `["idle-observe"]`,
//! `["workload-resolve",schedule,delay]` and
//! `["free-delays",[[given,free],...]]`, written and read as RFC 8785 JCS
//! octets through `filament-canonical`. Parsing is syntactic only: it checks the
//! octets, the tag, the members, the decimal delays or class deltas and the
//! schedule order inside each row, and names schedules by their canonical
//! bytes. Whether a body is an enabled choice at a state is the checker's:
//! [`FreeDelaysRace`] admits digital ticks against its rederived race; the
//! region checker independently reconstructs class choices. Every body
//! refusal is `invalid_runtime_input`/`invalid-value`.

pub mod key_scope;

use ix_trace_rs::implements;
use std::cmp::Ordering;
use std::collections::BTreeSet;

use filament_canonical::{read, to_vec, Document, Encode, Limits, Node, NodeRef, Sink, Writer};
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::simulation::model::{ModelSystem, ScheduledIdentity};

/// Bodies are bounded by the bytes the caller already holds.
const LIMITS: Limits = Limits::new(u64::MAX);

/// The first member of every canonical product key (FR-196).
const PRODUCT_KEY_TAG: &str = "filament.probability-product-key/v1";

/// A complete canonical product-state key, encoded by the checker.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ProbabilityProductKey(Vec<u8>);

impl ProbabilityProductKey {
    /// Construct a key from its canonical encoding.
    pub fn from_canonical_bytes(bytes: Vec<u8>) -> Self {
        Self(bytes)
    }

    /// The canonical product-state encoding.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}

/// One row of a `FreeDelays` action (FR-196): a drawn given-delay vector and
/// the scheduler's delay for every free racing identity after that draw.
/// Given delays count the route's LCD units; free entries name ticks on the
/// digital route and classes on the region route.
#[derive(Debug, PartialEq)]
pub struct FreeDelayRow {
    /// Each racing identity whose delay a `discrete` distribution gives, with
    /// its drawn delay.
    pub given: Vec<(ScheduledIdentity, u64)>,
    /// Each racing identity whose delay no distribution gives, with the
    /// route-specific delay the scheduler chooses for it.
    pub free: Vec<(ScheduledIdentity, FreeDelay)>,
}

/// A free delay on the document's route: an integer tick on the digital
/// route, or a symbolic class of the region race chain.
/// Ticks encode as unsigned decimal strings; classes encode as an object
/// with `steps` and `rank`, each an unsigned decimal string.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum FreeDelay {
    /// Integer digital units.
    Tick(u64),
    /// Region time successors and the dense ordering within that class.
    Class(ClassDelta),
}

/// A class delta in a region race (FR-204 "Class rows").
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ClassDelta {
    /// Number of symbolic time successors from the race's starting region.
    pub steps: u32,
    /// Dense rank among identities that choose the same open class.
    pub rank: u32,
}

/// FR-196's canonical `schedule`, `[operation,receiver,arguments]`, of one
/// scheduled identity: the operation's declaration identity document, the
/// receiver's reference triple and the non-random arguments' typed canonical
/// forms. Equality and order are those of its complete JCS octets.
#[derive(Clone, Debug)]
pub struct Schedule {
    bytes: Vec<u8>,
    document: Document,
}

impl PartialEq for Schedule {
    fn eq(&self, other: &Self) -> bool {
        self.bytes == other.bytes
    }
}

impl Eq for Schedule {}

impl Encode for Schedule {
    #[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        self.document.root().encode_into(writer)
    }
}

impl PartialOrd for Schedule {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Schedule {
    fn cmp(&self, other: &Self) -> Ordering {
        self.bytes.cmp(&other.bytes)
    }
}

impl Schedule {
    /// Read the original full Schedule, including opaque clock selectors, from
    /// the shared pending-transition owner's canonical drawn payload.
    ///
    /// # Errors
    /// Malformed pending syntax and the original caller's key refusals.
    #[implements("FR-196-AC-25", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    pub fn read_pending_with_budget(
        bytes: &[u8],
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        let scope = key_scope::ModelKeyScope::new(identity, bounds, storage);
        let document = scope.read(bytes)?;
        let Node::Array(mut parts) = document.root().node() else {
            return Err(ModelKeyError::Unsupported("drawn pending Schedule"));
        };
        if parts.len() != 3
            || !matches!(
                parts.next().map(|node| node.node()),
                Some(Node::String("drawn"))
            )
        {
            return Err(ModelKeyError::Unsupported("drawn pending Schedule"));
        }
        let schedule = parts
            .next()
            .ok_or(ModelKeyError::Unsupported("drawn pending Schedule"))?;
        if !matches!(parts.next().map(|node| node.node()), Some(Node::Array(_))) {
            return Err(ModelKeyError::Unsupported("drawn pending Schedule"));
        }
        Self::from_node_with_scope(schedule, &scope)
    }
    /// Read raw Schedule octets with the actual caller's key admission.
    ///
    /// # Errors
    /// Original key cancellation, denial, syntax and encoding refusals.
    #[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
    pub fn read_canonical_with_budget(
        bytes: &[u8],
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        let scope = key_scope::ModelKeyScope::new(identity, bounds, storage);
        let document = scope.read(bytes)?;
        Self::from_node_with_scope(document.root(), &scope)
    }

    /// Read the existing raw Schedule triple from its complete canonical octets.
    /// This checks syntax and canonical identity order, not source membership.
    ///
    /// # Errors
    /// A malformed triple or noncanonical JSON encoding.
    #[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
    pub fn read_canonical(bytes: &[u8]) -> Result<Self, ProductActionRefusal> {
        let document = read_document(bytes).ok_or(ProductActionRefusal::NotCanonical)?;
        let schedule = Self::from_node(document.root())?;
        if schedule.as_bytes() != bytes {
            return Err(ProductActionRefusal::NotCanonical);
        }
        Ok(schedule)
    }

    /// The canonical schedule of `identity`, from FR-181's transition
    /// identity of the identity in `system`.
    ///
    /// # Errors
    ///
    /// [`ProductActionError::Schedule`] when the identity has no canonical
    /// transition identity in `system`.
    #[ix_trace_rs::string_edge]
    pub fn of(
        system: &ModelSystem<'_>,
        identity: &ScheduledIdentity,
    ) -> Result<Self, ProductActionError> {
        let transition = system
            .scheduled_identity_key(identity)
            .map_err(ProductActionError::Stopped)?;
        Self::from_identity_bytes(&transition)
    }

    #[ix_trace_rs::string_edge]
    fn from_identity_bytes(bytes: &[u8]) -> Result<Self, ProductActionError> {
        let transition = read_document(bytes).ok_or(ProductActionError::Schedule)?;
        let Node::Object(members) = transition.root().node() else {
            return Err(ProductActionError::Schedule);
        };
        let (mut operation, mut receiver, mut arguments) = (None, None, None);
        for (name, member) in members {
            match name {
                "operation" => operation = Some(member),
                "receiver" => receiver = Some(member),
                "arguments" => arguments = Some(member),
                _ => {}
            }
        }
        let (Some(operation), Some(receiver), Some(arguments)) = (operation, receiver, arguments)
        else {
            return Err(ProductActionError::Schedule);
        };
        let Node::String(operation) = operation.node() else {
            return Err(ProductActionError::Schedule);
        };
        let operation = read_document(operation.as_bytes()).ok_or(ProductActionError::Schedule)?;
        let bytes = to_vec(&Triple([operation.root(), receiver, arguments]), LIMITS)
            .map_err(|_| ProductActionError::Schedule)?;
        let document = read_document(&bytes).ok_or(ProductActionError::Schedule)?;
        Ok(Self { bytes, document })
    }

    /// Decode an FR-181 transition through its canonical semantic-value owner.
    ///
    /// # Errors
    /// A malformed transition identity or a refused canonical encoding.
    #[ix_trace_rs::string_edge]
    pub fn read_transition(bytes: &[u8], limits: Limits) -> Result<Self, ProductActionError> {
        #[derive(serde::Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Wire {
            #[serde(rename = "type")]
            kind: String,
            operation: String,
            receiver: Option<Box<serde_json::value::RawValue>>,
            arguments: Vec<Box<serde_json::value::RawValue>>,
        }
        if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > limits.max_bytes() {
            return Err(ProductActionError::Schedule);
        }
        let wire: Wire = serde_json::from_slice(bytes).map_err(|_| ProductActionError::Schedule)?;
        if wire.kind != "transition" {
            return Err(ProductActionError::Schedule);
        }
        let transition = filament_semantic_value::model_transition::ModelTransition::new(
            wire.operation,
            wire.receiver.map(|value| value.get().to_owned()),
            wire.arguments
                .into_iter()
                .map(|value| value.get().to_owned())
                .collect(),
            limits,
        )
        .map_err(|_| ProductActionError::Schedule)?;
        let canonical = transition
            .canonical_bytes(limits)
            .map_err(|_| ProductActionError::Schedule)?;
        if canonical != bytes {
            return Err(ProductActionError::Schedule);
        }
        Self::from_identity_bytes(&canonical)
    }

    /// Return the existing FR-181 identity of this scheduled operation.
    ///
    /// # Errors
    /// A malformed schedule or caller byte limit refusing its canonical fields.
    pub fn transition_identity(
        &self,
        limits: Limits,
    ) -> Result<filament_semantic_value::model_transition::ModelTransition, ProductActionError>
    {
        let Node::Array(parts) = self.document.root().node() else {
            return Err(ProductActionError::Schedule);
        };
        let mut parts = parts;
        let operation = parts.next().ok_or(ProductActionError::Schedule)?;
        let receiver = parts.next().ok_or(ProductActionError::Schedule)?;
        let arguments = parts.next().ok_or(ProductActionError::Schedule)?;
        let text = |node: NodeRef<'_>| {
            String::from_utf8(to_vec(&node, limits).map_err(|_| ProductActionError::Schedule)?)
                .map_err(|_| ProductActionError::Schedule)
        };
        let Node::Array(arguments) = arguments.node() else {
            return Err(ProductActionError::Schedule);
        };
        filament_semantic_value::model_transition::ModelTransition::new(
            text(operation)?,
            if matches!(receiver.node(), Node::Null) {
                None
            } else {
                Some(text(receiver)?)
            },
            arguments.map(text).collect::<Result<Vec<_>, _>>()?,
            limits,
        )
        .map_err(|_| ProductActionError::Schedule)
    }

    /// The complete JCS octets.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// A schedule member of a body: an array of exactly an operation, an
    /// object receiver and an argument array.
    fn from_node(node: NodeRef<'_>) -> Result<Self, ProductActionRefusal> {
        Self::admit_node(node)?;
        let bytes = to_vec(&node, LIMITS).map_err(|_| ProductActionRefusal::NotCanonical)?;
        let document = read_document(&bytes).ok_or(ProductActionRefusal::NotCanonical)?;
        Ok(Self { bytes, document })
    }

    #[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
    fn admit_node(node: NodeRef<'_>) -> Result<(), ProductActionRefusal> {
        let Node::Array(items) = node.node() else {
            return Err(ProductActionRefusal::Shape);
        };
        let mut items = items;
        if items.len() != 3 {
            return Err(ProductActionRefusal::Shape);
        }
        let (Some(operation), Some(receiver), Some(arguments)) =
            (items.next(), items.next(), items.next())
        else {
            return Err(ProductActionRefusal::Shape);
        };
        if !matches!(operation.node(), Node::Object(_))
            || !matches!(receiver.node(), Node::Object(_))
            || !matches!(arguments.node(), Node::Array(_))
        {
            return Err(ProductActionRefusal::Shape);
        }
        Ok(())
    }
}

/// Internal operations on [`Schedule`] used by higher replay layers.
#[doc(hidden)]
pub trait ScheduleExt: Sized {
    fn from_node_with_scope(
        node: NodeRef<'_>,
        scope: &key_scope::ModelKeyScope<'_>,
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError>;
}

impl ScheduleExt for Schedule {
    #[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
    fn from_node_with_scope(
        node: NodeRef<'_>,
        scope: &key_scope::ModelKeyScope<'_>,
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        Self::admit_node(node).map_err(|_| {
            fsl_eval::simulation::model::ModelKeyError::Unsupported("canonical Schedule triple")
        })?;
        let bytes = scope.encode(&node)?;
        let document = scope.read(&bytes)?;
        Ok(Self { bytes, document })
    }
}

/// One row of a `free-delays` body: `[given,free]`, each a list of
/// `[schedule,delay]` pairs in ascending schedule order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FreeDelayActionRow {
    /// The given racing identities with their drawn delays.
    pub given: Vec<(Schedule, u64)>,
    /// The free racing identities with the scheduler's delays.
    pub free: Vec<(Schedule, FreeDelay)>,
}

/// FR-196's closed canonical semantic action body.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProductAction {
    /// `["reset"]`: return to the conditioned instance's initial waiting state
    /// and the reset process's initial product key.
    Reset,
    /// `["identity",schedule]`.
    Identity(Schedule),
    /// `["post-state",product_key]`: the complete canonical target key.
    PostState(ProbabilityProductKey),
    /// `["terminal-stutter"]`.
    TerminalStutter,
    /// `["delay"]`: the ordinary running unit delay.
    UnitDelay,
    /// `["enter-idle-delay"]`.
    EnterIdleDelay,
    /// `["enter-idle-tail"]`: a region product's quiescent state enters its
    /// decided tail-entry state (FR-196 item 1).
    EnterIdleTail,
    /// `["idle-delay"]`.
    IdleDelay,
    /// `["idle-observe"]`.
    IdleObserve,
    /// `["workload-resolve",schedule,delay]`.
    WorkloadResolve {
        /// The first identity the workload may resolve to.
        schedule: Schedule,
        /// The digital units of delay before the resolution.
        delay: u64,
    },
    /// `["free-delays",[[given,free],...]]`.
    FreeDelays(Vec<FreeDelayActionRow>),
}

impl ProductAction {
    /// The body of a `FreeDelays` action over `rows` in `system`: each row's
    /// pairs sorted by schedule, and the rows in ascending numeric order of
    /// their given delays in `given` order (FR-196), whatever order `rows`
    /// holds them in.
    ///
    /// # Errors
    ///
    /// [`ProductActionError::Schedule`] when an identity has no canonical
    /// schedule.
    #[implements("FR-204-AC-9", "FR-204-AC-11")]
    pub fn free_delays(
        system: &ModelSystem<'_>,
        rows: &[FreeDelayRow],
    ) -> Result<Self, ProductActionError> {
        fn pairs<T: Copy>(
            system: &ModelSystem<'_>,
            list: &[(ScheduledIdentity, T)],
        ) -> Result<Vec<(Schedule, T)>, ProductActionError> {
            let mut pairs = list
                .iter()
                .map(|(identity, delay)| Ok((Schedule::of(system, identity)?, *delay)))
                .collect::<Result<Vec<_>, ProductActionError>>()?;
            pairs.sort_by(|left, right| left.0.cmp(&right.0));
            Ok::<_, ProductActionError>(pairs)
        }
        let mut body = rows
            .iter()
            .map(|row| {
                Ok(FreeDelayActionRow {
                    given: pairs(system, &row.given)?,
                    free: pairs(system, &row.free)?,
                })
            })
            .collect::<Result<Vec<_>, ProductActionError>>()?;
        body.sort_by_key(|row| delays(&row.given));
        Ok(Self::FreeDelays(body))
    }

    /// The body's complete JCS octets.
    ///
    /// # Errors
    ///
    /// [`ProductActionError::Canonical`] when a `PostState` key is not one JSON
    /// document or the body does not encode.
    #[implements("FR-204-AC-9", "FR-204-AC-11")]
    pub fn to_bytes(&self) -> Result<Vec<u8>, ProductActionError> {
        let key;
        let view = match self {
            Self::Identity(schedule) => View::Scheduled("identity", schedule),
            Self::PostState(product_key) => {
                key = read_document(product_key.as_bytes()).ok_or(ProductActionError::Canonical)?;
                View::PostState(key.root())
            }
            Self::Reset => View::Tag("reset"),
            Self::TerminalStutter => View::Tag("terminal-stutter"),
            Self::UnitDelay => View::Tag("delay"),
            Self::EnterIdleDelay => View::Tag("enter-idle-delay"),
            Self::EnterIdleTail => View::Tag("enter-idle-tail"),
            Self::IdleDelay => View::Tag("idle-delay"),
            Self::IdleObserve => View::Tag("idle-observe"),
            Self::WorkloadResolve { schedule, delay } => View::Resolve(schedule, *delay),
            Self::FreeDelays(rows) => View::Rows(rows),
        };
        to_vec(&view, LIMITS).map_err(|_| ProductActionError::Canonical)
    }

    /// Read a body from its complete JCS octets.
    ///
    /// # Errors
    ///
    /// [`ProductActionRefusal`]: octets that are not one JCS document, an
    /// unknown tag or a missing, extra or mistyped member, a noncanonical
    /// delay, or a row whose `given` or `free` pairs are not in strictly
    /// ascending schedule order.
    #[ix_trace_rs::string_edge]
    #[implements("FR-204-AC-9", "FR-204-AC-11")]
    ///
    /// The outer error is the kernel stop reading a post-state key's receiver
    /// reference under the caller's bounds.
    pub fn parse(
        bytes: &[u8],
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Result<Self, ProductActionRefusal>, filament_exact::Stop> {
        match Self::parse_bounded(bytes, bounds, storage) {
            Ok(action) => Ok(Ok(action)),
            Err(ParseFailure::Refused(refusal)) => Ok(Err(refusal)),
            Err(ParseFailure::Stopped(stop)) => Err(stop),
        }
    }

    fn parse_bounded(
        bytes: &[u8],
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, ParseFailure> {
        let document = read_document(bytes).ok_or(ProductActionRefusal::NotCanonical)?;
        if to_vec(&document.root(), LIMITS).map_err(|_| ProductActionRefusal::NotCanonical)?
            != bytes
        {
            return Err(ProductActionRefusal::NotCanonical.into());
        }
        let items = array(document.root())?;
        let Some((tag, members)) = items.split_first() else {
            return Err(ProductActionRefusal::Shape.into());
        };
        let Node::String(tag) = tag.node() else {
            return Err(ProductActionRefusal::Shape.into());
        };
        Ok(match (tag, members) {
            ("identity", [schedule]) => Self::Identity(Schedule::from_node(*schedule)?),
            ("post-state", [key]) => Self::PostState(product_key(*key, bounds, storage)??),
            ("reset", []) => Self::Reset,
            ("terminal-stutter", []) => Self::TerminalStutter,
            ("delay", []) => Self::UnitDelay,
            ("enter-idle-delay", []) => Self::EnterIdleDelay,
            ("enter-idle-tail", []) => Self::EnterIdleTail,
            ("idle-delay", []) => Self::IdleDelay,
            ("idle-observe", []) => Self::IdleObserve,
            ("workload-resolve", [schedule, delay]) => Self::WorkloadResolve {
                schedule: Schedule::from_node(*schedule)?,
                delay: decimal(*delay)?,
            },
            ("free-delays", [rows]) => Self::FreeDelays(
                array(*rows)?
                    .into_iter()
                    .map(|row| match array(row)?.as_slice() {
                        [given, free] => Ok(FreeDelayActionRow {
                            given: pairs(*given)?,
                            free: free_pairs(*free)?,
                        }),
                        _ => Err(ProductActionRefusal::Shape),
                    })
                    .collect::<Result<_, _>>()?,
            ),
            _ => return Err(ProductActionRefusal::Shape.into()),
        })
    }
}

/// One admitted row: its given and its free racing identities, borrowed from
/// the race.
type AdmittedRow<'s> = (
    Vec<(&'s ScheduledIdentity, u64)>,
    Vec<(&'s ScheduledIdentity, FreeDelay)>,
);

/// Owned copies of admitted racing identities, made under the caller's bounds.
fn copy_racers<T>(
    racers: Vec<(&ScheduledIdentity, T)>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<(ScheduledIdentity, T)>, filament_exact::Stop> {
    let mut copies = Vec::with_capacity(racers.len());
    for (identity, delay) in racers {
        copies.push((copy_identity(identity, bounds, storage)?, delay));
    }
    Ok(copies)
}

/// An owned copy of `identity`: its argument values are copied under the
/// caller's bounds.
pub fn copy_identity(
    identity: &ScheduledIdentity,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<ScheduledIdentity, filament_exact::Stop> {
    let mut arguments = Vec::with_capacity(identity.arguments.len());
    for value in &identity.arguments {
        arguments.push(value.checked_copy(bounds, storage)?);
    }
    Ok(ScheduledIdentity {
        operation: identity.operation.clone(),
        receiver: identity.receiver.clone(),
        arguments,
    })
}

/// The given delays of a row, in `given` order.
fn delays(pairs: &[(Schedule, u64)]) -> Vec<u64> {
    pairs.iter().map(|(_, delay)| *delay).collect()
}

fn read_document(bytes: &[u8]) -> Option<Document> {
    read(bytes, u64::try_from(bytes.len()).ok()?).ok()
}

fn array(node: NodeRef<'_>) -> Result<Vec<NodeRef<'_>>, ProductActionRefusal> {
    match node.node() {
        Node::Array(items) => Ok(items.collect()),
        _ => Err(ProductActionRefusal::Shape),
    }
}

/// A canonical unsigned decimal string: no sign, no leading zero.
#[ix_trace_rs::string_edge]
fn decimal(node: NodeRef<'_>) -> Result<u64, ProductActionRefusal> {
    let Node::String(text) = node.node() else {
        return Err(ProductActionRefusal::Shape);
    };
    let canonical = !text.is_empty()
        && text.bytes().all(|byte| byte.is_ascii_digit())
        && (text == "0" || !text.starts_with('0'));
    if !canonical {
        return Err(ProductActionRefusal::Delay);
    }
    text.parse().map_err(|_| ProductActionRefusal::Delay)
}

/// A `[[schedule,delay],...]` list in strictly ascending schedule order.
fn pairs(node: NodeRef<'_>) -> Result<Vec<(Schedule, u64)>, ProductActionRefusal> {
    let mut pairs: Vec<(Schedule, u64)> = Vec::new();
    for pair in array(node)? {
        let members = array(pair)?;
        let [schedule, delay] = members.as_slice() else {
            return Err(ProductActionRefusal::Shape);
        };
        let schedule = Schedule::from_node(*schedule)?;
        if pairs.last().is_some_and(|(last, _)| *last >= schedule) {
            return Err(ProductActionRefusal::ScheduleOrder);
        }
        pairs.push((schedule, decimal(*delay)?));
    }
    Ok(pairs)
}

#[implements("FR-204-AC-9", "FR-204-AC-11")]
fn free_pairs(node: NodeRef<'_>) -> Result<Vec<(Schedule, FreeDelay)>, ProductActionRefusal> {
    let mut pairs: Vec<(Schedule, FreeDelay)> = Vec::new();
    for pair in array(node)? {
        let members = array(pair)?;
        let [schedule, delay] = members.as_slice() else {
            return Err(ProductActionRefusal::Shape);
        };
        let schedule = Schedule::from_node(*schedule)?;
        if pairs.last().is_some_and(|(last, _)| *last >= schedule) {
            return Err(ProductActionRefusal::ScheduleOrder);
        }
        let delay = match delay.node() {
            Node::String(_) => FreeDelay::Tick(decimal(*delay)?),
            Node::Object(fields) => {
                let mut steps = None;
                let mut rank = None;
                for (name, value) in fields {
                    let slot = match name {
                        "steps" => &mut steps,
                        "rank" => &mut rank,
                        _ => return Err(ProductActionRefusal::Shape),
                    };
                    *slot = Some(
                        u32::try_from(decimal(value)?).map_err(|_| ProductActionRefusal::Delay)?,
                    );
                }
                FreeDelay::Class(ClassDelta {
                    steps: steps.ok_or(ProductActionRefusal::Shape)?,
                    rank: rank.ok_or(ProductActionRefusal::Shape)?,
                })
            }
            _ => return Err(ProductActionRefusal::Shape),
        };
        pairs.push((schedule, delay));
    }
    Ok(pairs)
}

/// A `post-state` member: a product-key array under its version tag.
#[ix_trace_rs::string_edge]
#[implements("FR-196-AC-15")]
/// A body read's refusal, or the kernel stop reading a receiver reference.
enum ParseFailure {
    Refused(ProductActionRefusal),
    Stopped(filament_exact::Stop),
}

impl From<ProductActionRefusal> for ParseFailure {
    fn from(refusal: ProductActionRefusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<filament_exact::Stop> for ParseFailure {
    fn from(stop: filament_exact::Stop) -> Self {
        Self::Stopped(stop)
    }
}

fn product_key(
    node: NodeRef<'_>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Result<ProbabilityProductKey, ProductActionRefusal>, filament_exact::Stop> {
    match product_key_bounded(node, bounds, storage) {
        Ok(key) => Ok(Ok(key)),
        Err(ParseFailure::Refused(refusal)) => Ok(Err(refusal)),
        Err(ParseFailure::Stopped(stop)) => Err(stop),
    }
}

fn product_key_bounded(
    node: NodeRef<'_>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<ProbabilityProductKey, ParseFailure> {
    let items = array(node)?;
    let tagged = matches!(
        items.first().map(NodeRef::node),
        Some(Node::String(PRODUCT_KEY_TAG))
    );
    if !tagged || items.len() != 8 {
        return Err(ProductActionRefusal::Shape.into());
    }
    let instance = match items[2].node() {
        Node::Null | Node::Array(_) => true,
        Node::Object(_) => {
            // Native keys use the same reference owner as their encoder.
            // Reading the reference grants no source-membership evidence.
            let bytes =
                to_vec(&items[2], LIMITS).map_err(|_| ProductActionRefusal::NotCanonical)?;
            let text = std::str::from_utf8(&bytes).map_err(|_| ProductActionRefusal::Shape)?;
            fsl_eval::simulation::model::parse_reference(text, bounds, storage)?.is_some()
        }
        _ => false,
    };
    let activation = matches!(
        items[3].node(),
        Node::Null | Node::String("waiting" | "active")
    );
    // FR-196 pairs the `on each` instance with its activation phase.
    let paired = matches!(items[2].node(), Node::Null) == matches!(items[3].node(), Node::Null);
    if !instance || !activation || !paired {
        return Err(ProductActionRefusal::Shape.into());
    }
    let bytes = to_vec(&node, LIMITS).map_err(|_| ProductActionRefusal::NotCanonical)?;
    Ok(ProbabilityProductKey::from_canonical_bytes(bytes))
}

/// `[operation,receiver,arguments]` from three document nodes.
struct Triple<'d>([NodeRef<'d>; 3]);

impl Encode for Triple<'_> {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_array()?;
        for node in &self.0 {
            node.encode_into(writer)?;
        }
        writer.end_array()
    }
}

/// What a body writes, with a `PostState` key already read.
enum View<'a> {
    Tag(&'static str),
    Scheduled(&'static str, &'a Schedule),
    PostState(NodeRef<'a>),
    Resolve(&'a Schedule, u64),
    Rows(&'a [FreeDelayActionRow]),
}

impl Encode for View<'_> {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        writer.begin_array()?;
        match self {
            Self::Tag(tag) => writer.string(tag)?,
            Self::Scheduled(tag, schedule) => {
                writer.string(tag)?;
                schedule.document.root().encode_into(writer)?;
            }
            Self::PostState(key) => {
                writer.string("post-state")?;
                key.encode_into(writer)?;
            }
            Self::Resolve(schedule, delay) => {
                writer.string("workload-resolve")?;
                schedule.document.root().encode_into(writer)?;
                writer.string(&delay.to_string())?;
            }
            Self::Rows(rows) => {
                writer.string("free-delays")?;
                writer.begin_array()?;
                for row in *rows {
                    writer.begin_array()?;
                    write_pairs(writer, &row.given)?;
                    writer.begin_array()?;
                    for (schedule, delay) in &row.free {
                        writer.begin_array()?;
                        schedule.encode_into(writer)?;
                        match delay {
                            FreeDelay::Tick(ticks) => writer.string(&ticks.to_string())?,
                            FreeDelay::Class(class) => {
                                writer.begin_object()?;
                                writer.name("rank")?;
                                writer.string(&class.rank.to_string())?;
                                writer.name("steps")?;
                                writer.string(&class.steps.to_string())?;
                                writer.end_object()?;
                            }
                        }
                        writer.end_array()?;
                    }
                    writer.end_array()?;
                    writer.end_array()?;
                }
                writer.end_array()?;
            }
        }
        writer.end_array()
    }
}

fn write_pairs<S: Sink + ?Sized>(
    writer: &mut Writer<'_, S>,
    pairs: &[(Schedule, u64)],
) -> Result<(), filament_canonical::Error> {
    writer.begin_array()?;
    for (schedule, delay) in pairs {
        writer.begin_array()?;
        schedule.document.root().encode_into(writer)?;
        writer.string(&delay.to_string())?;
        writer.end_array()?;
    }
    writer.end_array()
}

/// Why a body could not be written.
#[derive(Debug, Eq, PartialEq, thiserror::Error)]
pub enum ProductActionError {
    /// A scheduled identity has no canonical schedule in the system.
    #[error("a scheduled identity has no canonical schedule")]
    Schedule,
    /// A product key is not one JSON document, or the body does not encode.
    #[error("the action body does not encode")]
    Canonical,
    /// Writing the identity stopped on a budget of the system's expansion.
    #[error("writing the scheduled identity stopped on an expansion budget")]
    Stopped(fsl_eval::simulation::ExpansionFailure),
}

/// Why a body is not an enabled choice: every cause refuses
/// `invalid_runtime_input`/`invalid-value` ([`ProductActionRefusal::code`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ProductActionRefusal {
    /// The octets are not one JSON document equal to its own JCS encoding.
    #[error("the action body is not canonical JCS")]
    NotCanonical,
    /// An unknown tag, or a missing, extra or mistyped member.
    #[error("the action body has an unknown tag or a malformed member")]
    Shape,
    /// A delay that is not a canonical unsigned decimal string.
    #[error("a delay is not a canonical unsigned decimal string")]
    Delay,
    /// A row's `given` or `free` pairs are not in strictly ascending schedule
    /// order.
    #[error("a row's pairs are not in ascending schedule order")]
    ScheduleOrder,
    /// The body is not a `FreeDelays` action, the only choice of a mixed
    /// given/free race state.
    #[error("the action is not enabled at a mixed race state")]
    Disabled,
    /// A row's `given` does not name exactly the given racing identities.
    #[error("row {row} does not name exactly the given racing identities")]
    GivenIdentities {
        /// The zero-based row.
        row: usize,
    },
    /// A row's `free` does not name exactly the free racing identities.
    #[error("row {row} does not name exactly the free racing identities")]
    FreeIdentities {
        /// The zero-based row.
        row: usize,
    },
    /// A row's given delay is outside its identity's conditioned support.
    #[error("row {row} draws a given delay outside its support")]
    GivenOutsideSupport {
        /// The zero-based row.
        row: usize,
    },
    /// A row's free delay is outside its identity's window at the state.
    #[error("row {row} assigns a free delay outside its window")]
    FreeOutsideWindow {
        /// The zero-based row.
        row: usize,
    },
    /// A row repeats an earlier row's given vector.
    #[error("row {row} repeats a given vector")]
    RowRepeated {
        /// The zero-based row.
        row: usize,
    },
    /// The rows do not cover the conditioned given-delay support.
    #[error("the rows do not cover the given-delay support")]
    RowsMissing,
    /// The rows are not in ascending numeric order of their given delays.
    #[error("row {row} is out of numeric order")]
    RowOrder {
        /// The zero-based row.
        row: usize,
    },
}

impl ProductActionRefusal {
    /// The catalog code replay refuses with (FR-202).
    pub const fn code(&self) -> CatalogCode {
        CatalogCode::new("invalid_runtime_input", "invalid-value")
    }
}

/// A racing identity whose delay a `discrete` distribution gives.
#[derive(Debug)]
pub struct GivenRacer {
    /// The identity.
    pub identity: ScheduledIdentity,
    /// Its canonical schedule.
    pub schedule: Schedule,
    /// Its delay support conditioned on its window, in digital units.
    pub support: BTreeSet<u64>,
}

/// A racing identity whose delay no distribution gives.
#[derive(Debug)]
pub struct FreeRacer {
    /// The identity.
    pub identity: ScheduledIdentity,
    /// Its canonical schedule.
    pub schedule: Schedule,
    /// The delays of its window at the state, in digital units.
    pub window: BTreeSet<u64>,
}

/// A mixed given/free workload race state as the checker rederived it
/// (FR-204): its given racers with their conditioned supports and its free
/// racers with their windows.
#[derive(Debug)]
pub struct FreeDelaysRace {
    given: Vec<GivenRacer>,
    free: Vec<FreeRacer>,
}

/// A race with no given or no free racer, an empty support or window, or a
/// repeated schedule is not a mixed race.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("not a mixed given/free race")]
pub struct NotMixedRace;

impl FreeDelaysRace {
    /// The race of `given` and `free`, each sorted by schedule.
    ///
    /// # Errors
    ///
    /// [`NotMixedRace`].
    pub fn new(mut given: Vec<GivenRacer>, mut free: Vec<FreeRacer>) -> Result<Self, NotMixedRace> {
        given.sort_by(|left, right| left.schedule.cmp(&right.schedule));
        free.sort_by(|left, right| left.schedule.cmp(&right.schedule));
        let mut schedules: Vec<&Schedule> = given
            .iter()
            .map(|racer| &racer.schedule)
            .chain(free.iter().map(|racer| &racer.schedule))
            .collect();
        let racers = schedules.len();
        schedules.sort();
        schedules.dedup();
        let empty = given.iter().any(|racer| racer.support.is_empty())
            || free.iter().any(|racer| racer.window.is_empty());
        if given.is_empty() || free.is_empty() || empty || schedules.len() != racers {
            return Err(NotMixedRace);
        }
        Ok(Self { given, free })
    }

    /// Admit `body` as the state's `FreeDelays` action (FR-196, FR-202): it
    /// must be a `FreeDelays` body whose rows cover the conditioned
    /// given-delay support exactly once, in ascending numeric order, each
    /// naming exactly the given and the free racing identities, with each
    /// free delay in its identity's window.
    ///
    /// # Errors
    ///
    /// [`ProductActionRefusal`] naming the first failed condition; the outer
    /// error is the kernel stop copying the admitted identities under the
    /// caller's bounds.
    pub fn admit(
        &self,
        body: &ProductAction,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Result<Vec<FreeDelayRow>, ProductActionRefusal>, filament_exact::Stop> {
        let rows = match self.admitted_rows(body) {
            Ok(rows) => rows,
            Err(refusal) => return Ok(Err(refusal)),
        };
        let mut admitted = Vec::with_capacity(rows.len());
        for (given, free) in rows {
            admitted.push(FreeDelayRow {
                given: copy_racers(given, bounds, storage)?,
                free: copy_racers(free, bounds, storage)?,
            });
        }
        Ok(Ok(admitted))
    }

    /// The rows of `body` that [`Self::admit`] admits, borrowing the racing
    /// identities.
    fn admitted_rows<'s>(
        &'s self,
        body: &ProductAction,
    ) -> Result<Vec<AdmittedRow<'s>>, ProductActionRefusal> {
        let ProductAction::FreeDelays(rows) = body else {
            return Err(ProductActionRefusal::Disabled);
        };
        let mut admitted = Vec::with_capacity(rows.len());
        for (index, row) in rows.iter().enumerate() {
            let given = self.given_row(index, &row.given)?;
            let free = self.free_row(index, &row.free)?;
            admitted.push((given, free));
        }
        let vectors: Vec<Vec<u64>> = rows.iter().map(|row| delays(&row.given)).collect();
        let mut seen = BTreeSet::new();
        for (index, vector) in vectors.iter().enumerate() {
            if !seen.insert(vector) {
                return Err(ProductActionRefusal::RowRepeated { row: index });
            }
        }
        let expected = self.given.iter().try_fold(1_usize, |count, racer| {
            count.checked_mul(racer.support.len())
        });
        if expected != Some(vectors.len()) {
            return Err(ProductActionRefusal::RowsMissing);
        }
        if let Some(index) = vectors
            .windows(2)
            .position(|pair| matches!(pair, [left, right] if left > right))
        {
            return Err(ProductActionRefusal::RowOrder { row: index + 1 });
        }
        Ok(admitted)
    }

    fn given_row(
        &self,
        row: usize,
        pairs: &[(Schedule, u64)],
    ) -> Result<Vec<(&ScheduledIdentity, u64)>, ProductActionRefusal> {
        if pairs.len() != self.given.len() {
            return Err(ProductActionRefusal::GivenIdentities { row });
        }
        self.given
            .iter()
            .zip(pairs)
            .map(|(racer, (schedule, delay))| {
                if racer.schedule != *schedule {
                    return Err(ProductActionRefusal::GivenIdentities { row });
                }
                if !racer.support.contains(delay) {
                    return Err(ProductActionRefusal::GivenOutsideSupport { row });
                }
                Ok((&racer.identity, *delay))
            })
            .collect()
    }

    #[implements("FR-202-AC-8")]
    fn free_row(
        &self,
        row: usize,
        pairs: &[(Schedule, FreeDelay)],
    ) -> Result<Vec<(&ScheduledIdentity, FreeDelay)>, ProductActionRefusal> {
        if pairs.len() != self.free.len() {
            return Err(ProductActionRefusal::FreeIdentities { row });
        }
        self.free
            .iter()
            .zip(pairs)
            .map(|(racer, (schedule, delay))| {
                if racer.schedule != *schedule {
                    return Err(ProductActionRefusal::FreeIdentities { row });
                }
                let FreeDelay::Tick(ticks) = delay else {
                    return Err(ProductActionRefusal::FreeOutsideWindow { row });
                };
                if !racer.window.contains(ticks) {
                    return Err(ProductActionRefusal::FreeOutsideWindow { row });
                }
                Ok((&racer.identity, *delay))
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn parse(bytes: &[u8]) -> Result<ProductAction, ProductActionRefusal> {
        ProductAction::parse(
            bytes,
            crate::test_support::fixture_bounds(),
            crate::test_support::fixture_storage(),
        )
        .expect("the fixture bounds do not stop a parse")
    }

    const A: &str = r#"[{"op":"A"},{"o":"1"},[]]"#;
    const B: &str = r#"[{"op":"B"},{"o":"1"},[]]"#;

    fn body(rows: &str) -> String {
        format!(r#"["free-delays",{rows}]"#)
    }

    #[trace("FR-204-AC-9", "FR-204-AC-11")]
    #[test]
    fn class_deltas_round_trip_and_refuse_unknown_or_missing_members() {
        let text = body(&format!(
            r#"[[[[{A},"2"]],[[{B},{{"rank":"0","steps":"3"}}]]]]"#
        ));
        let parsed = parse(text.as_bytes()).expect("a class row");
        let ProductAction::FreeDelays(rows) = &parsed else {
            panic!("a free-delay action")
        };
        assert_eq!(
            rows[0].free[0].1,
            FreeDelay::Class(ClassDelta { steps: 3, rank: 0 })
        );
        assert_eq!(parsed.to_bytes().expect("class encoding"), text.as_bytes());
        for class in [
            r#"{"steps":"3"}"#,
            r#"{"rank":"0","steps":"3","typo":"0"}"#,
            r#"{"rank":"00","steps":"3"}"#,
            r#"{"rank":"0","steps":"4294967296"}"#,
        ] {
            let malformed = body(&format!(r#"[[[[{A},"2"]],[[{B},{class}]]]]"#));
            assert!(
                parse(malformed.as_bytes()).is_err(),
                "{class}"
            );
        }
    }

    #[trace("TC-631", "FR-196-AC-14")]
    #[test]
    fn every_body_round_trips_through_its_jcs_octets() {
        let rows = format!(r#"[[[[{A},"9"]],[[{B},"1"]]],[[[{A},"10"]],[[{B},"2"]]]]"#);
        let key = r#"["filament.probability-product-key/v1",null,null,null,["m"],null,null,null]"#;
        for text in [
            body(&rows),
            format!(r#"["identity",{A}]"#),
            format!(r#"["post-state",{key}]"#),
            r#"["terminal-stutter"]"#.to_owned(),
            r#"["delay"]"#.to_owned(),
            r#"["enter-idle-delay"]"#.to_owned(),
            r#"["enter-idle-tail"]"#.to_owned(),
            r#"["idle-delay"]"#.to_owned(),
            r#"["idle-observe"]"#.to_owned(),
            format!(r#"["workload-resolve",{B},"0"]"#),
        ] {
            let parsed = parse(text.as_bytes()).expect("a canonical body parses");
            assert_eq!(parsed.to_bytes().expect("it writes"), text.as_bytes());
        }
        let ProductAction::FreeDelays(parsed) =
            parse(body(&rows).as_bytes()).expect("parses")
        else {
            panic!("a free-delays body");
        };
        assert_eq!(
            parsed
                .iter()
                .map(|row| delays(&row.given))
                .collect::<Vec<_>>(),
            [vec![9], vec![10]]
        );
        assert_eq!(parsed[1].free[0].1, FreeDelay::Tick(2));
    }

    #[trace("TC-631", "FR-196-AC-14")]
    #[test]
    fn malformed_octets_tags_members_and_delays_refuse() {
        let refused = |text: &str| parse(text.as_bytes()).expect_err(text);
        assert_eq!(refused(r#"[ "delay"]"#), ProductActionRefusal::NotCanonical);
        assert_eq!(refused(r#"["delay""#), ProductActionRefusal::NotCanonical);
        assert_eq!(refused(r#"["drawn-timed"]"#), ProductActionRefusal::Shape);
        assert_eq!(refused(r#"["delay","1"]"#), ProductActionRefusal::Shape);
        assert_eq!(refused(r#"{"tag":"delay"}"#), ProductActionRefusal::Shape);
        assert_eq!(
            refused(&format!(r#"["workload-resolve",{B},"01"]"#)),
            ProductActionRefusal::Delay
        );
        assert_eq!(
            refused(&format!(r#"["workload-resolve",{B},1]"#)),
            ProductActionRefusal::Shape
        );
        assert_eq!(
            refused(&format!(r#"["workload-resolve",{B},"-1"]"#)),
            ProductActionRefusal::Delay
        );
        assert_eq!(
            refused(r#"["identity",[{"op":"A"},null,[]]]"#),
            ProductActionRefusal::Shape
        );
        assert_eq!(
            refused(r#"["identity",["A",{"o":"1"},[]]]"#),
            ProductActionRefusal::Shape
        );
        assert_eq!(
            refused(r#"["post-state",["other",null,null,null,null,null]]"#),
            ProductActionRefusal::Shape
        );
        // Pairs inside a row are in ascending schedule order, unique.
        assert_eq!(
            refused(&body(&format!(r#"[[[],[[{B},"1"],[{A},"1"]]]]"#))),
            ProductActionRefusal::ScheduleOrder
        );
        assert_eq!(
            refused(&body(&format!(r#"[[[],[[{A},"1"],[{A},"2"]]]]"#))),
            ProductActionRefusal::ScheduleOrder
        );
        assert_eq!(
            refused(&body(&format!(r#"[[[[{A},"1"]]]]"#))),
            ProductActionRefusal::Shape
        );
    }
}
