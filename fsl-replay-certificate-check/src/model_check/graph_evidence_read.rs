// SPDX-License-Identifier: AGPL-3.0-or-later
//! The replay boundary's reader of FSpec FR-393's `graph-evidence` document.
//! It refuses every member FR-393 "Validation" names before replay, against
//! the subject the replay rebuilt: the recompiled claim, its object instances,
//! its initial states and whether it is timed. Nothing here is taken from the
//! route that produced the document.

use filament_checked::model::state_graph::PredicateRole;
use filament_exact::{EffectiveId, ValueType};
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{
    ModelSystem, ModelTerminalDeclaration, PackageModelInput, TerminalWhen,
};
use fsl_eval::temporal::UndefinedCause;
use fsl_replay_base::outcome::locus::WireLocusExt as _;
use ix_trace_rs::implements;
use serde_json::Value;

use crate::execute::refusal::ReplayRefusal;
use crate::model_check::counterexample::ModelStep;
use crate::model_check::replay::stop_refusal;
use crate::model_check::state_graph::{
    GraphEvidence, GraphUndefined, ModelLasso, ModelPath, TrapClosure, WitnessPath,
    WitnessSourceWire,
};
use crate::outcome::WireLocus;
use crate::shared_wire::RationalObject;
use crate::spine::{ModelBindingRead, ModelStepRead, ModelTransitionRead};
use crate::written_operation::OperationIdentities;
use fsl_replay_base::model_check::graph_evidence::{
    GraphArm, GraphEvidenceDocument, GraphInstanceDocument, GraphUndefinedDocument,
    GraphWitnessDocument, ModelPathDocument, PredicateLetter,
};

/// A refusal of the evidence document, naming the member at `pointer`.
pub(super) fn invalid(pointer: impl Into<String>) -> ReplayRefusal {
    ReplayRefusal::ModelGraphEvidence {
        pointer: pointer.into(),
    }
}

/// Which claim forms the document's rules turn on.
#[derive(Clone, Copy, Debug)]
pub(super) enum EvidenceForm {
    /// A state-graph claim, with whether it is `unique path` and whether it is
    /// `always possible`.
    StateGraph {
        /// `unique path` writes `X` and `Y`.
        unique_path: bool,
        /// `always possible` writes `Q` for its `from` predicate.
        always_possible: bool,
    },
    /// A single-existential `hyper` claim, with whether its body is temporal,
    /// so its witnesses are lassos.
    SingleExistential {
        /// Each witness entry carries `loop_entry`.
        temporal: bool,
    },
}

/// Where an `undefined` arm's locus is looked up: the recompiled source
/// package, or the package route's projections.
#[derive(Clone, Copy)]
pub(super) enum OccurrenceTable<'a> {
    /// The source route's checked package.
    Source(&'a fsl_package_base::CheckedPackage),
    /// The package route's model-check input.
    Package(&'a PackageModelInput<'a>),
}

/// The subject a document is read against.
pub(super) struct EvidenceSubject<'a, 'p, 'c> {
    pub(super) system: &'a ModelSystem<'p>,
    /// The route's context: its bounds and storage bound every value the
    /// reading builds, and a stop it meets is recorded against it.
    pub(super) ctx: &'a EvalContext<'c>,
    /// How many initial states the subject's system has.
    pub(super) initial_count: usize,
    pub(super) form: EvidenceForm,
    /// The claim's occurrence: an `undefined` locus naming it names no
    /// expression.
    pub(super) claim: &'a OccurrenceKey,
    /// The claim's object parameters, in declaration order.
    pub(super) parameters: Vec<(&'a str, EffectiveId)>,
    pub(super) timed: bool,
    pub(super) occurrences: OccurrenceTable<'a>,
    /// The operations of the checked subject: a written transition names one
    /// by its `node` URI (FR-120), and replay compares its declaration
    /// identity text.
    pub(super) operations: OperationIdentities,
}

impl EvidenceSubject<'_, '_, '_> {
    /// `transition` with its operation restored to the declaration identity
    /// text of the subject's operation its URI names.
    #[implements("FR-120-AC-40")]
    fn restore(
        &self,
        transition: &ModelTransition,
        pointer: &str,
    ) -> Result<ModelTransition, ReplayRefusal> {
        self.operations
            .restore(transition.clone())
            .map_err(|_| invalid(format!("{pointer}/operation")))
    }
}

/// The evidence the RFC 8785 bytes `document` hold for `subject`.
///
/// # Errors
///
/// [`ReplayRefusal::ModelGraphEvidence`] naming the offending member, or the
/// subject's own instancing refusal.
#[implements(
    "FSpec-FR-393-AC-1",
    "FSpec-FR-393-AC-3",
    "FSpec-FR-393-AC-5",
    "FSpec-FR-393-AC-6",
    "FSpec-FR-393-AC-8"
)]
pub(super) fn read_graph_evidence(
    document: &[u8],
    subject: &EvidenceSubject<'_, '_, '_>,
) -> Result<GraphEvidence<WitnessSourceWire>, ReplayRefusal> {
    let document = decode(document)?;
    let over = instance(&document.instance, subject)?;
    let absent = |present: bool, member: &str| {
        if present {
            Err(invalid(format!("/{member}")))
        } else {
            Ok(())
        }
    };
    let arm = document.arm;
    absent(
        arm != GraphArm::Witness && document.paths.is_some(),
        "paths",
    )?;
    absent(arm == GraphArm::Witness && document.stem.is_some(), "stem")?;
    absent(
        arm != GraphArm::PathPair && document.first.is_some(),
        "first",
    )?;
    absent(
        arm != GraphArm::PathPair && document.second.is_some(),
        "second",
    )?;
    absent(
        arm != GraphArm::Undefined && document.undefined.is_some(),
        "undefined",
    )?;
    let stem = || {
        let stem = document.stem.as_ref().ok_or_else(|| invalid("/stem"))?;
        path(stem, "/stem", subject)
    };
    match arm {
        GraphArm::Witness => {
            let written = document.paths.as_ref().ok_or_else(|| invalid("/paths"))?;
            Ok(GraphEvidence::Witness {
                paths: witnesses(written, subject)?,
                over,
            })
        }
        GraphArm::Trap => Ok(GraphEvidence::Trap {
            stem: stem()?,
            closure: match subject.form {
                EvidenceForm::StateGraph { .. } => TrapClosure::StateGraph,
                EvidenceForm::SingleExistential { .. } => TrapClosure::Product,
            },
            over,
        }),
        GraphArm::PathPair => {
            let stem = stem()?;
            let first = document.first.as_ref().ok_or_else(|| invalid("/first"))?;
            let second = document.second.as_ref().ok_or_else(|| invalid("/second"))?;
            Ok(GraphEvidence::PathPair {
                stem,
                first: steps(first, "/first", subject)?,
                second: steps(second, "/second", subject)?,
                over,
            })
        }
        GraphArm::Undefined => {
            let stem = stem()?;
            let written = document
                .undefined
                .as_ref()
                .ok_or_else(|| invalid("/undefined"))?;
            Ok(GraphEvidence::Undefined {
                undefined: undefined(written, stem.steps.len(), subject)?,
                stem,
                over,
            })
        }
    }
}

/// The declared document `bytes` hold: one JSON value with no duplicate key,
/// in its RFC 8785 encoding, with the declared members.
fn decode(bytes: &[u8]) -> Result<GraphEvidenceDocument, ReplayRefusal> {
    let limit = u64::try_from(bytes.len()).map_err(|_| invalid(""))?;
    let read = filament_canonical::read(bytes, limit).map_err(|_| invalid(""))?;
    let canonical =
        filament_canonical::to_vec(&read.root(), filament_canonical::Limits::new(limit))
            .map_err(|_| invalid(""))?;
    if canonical != bytes {
        return Err(invalid(""));
    }
    let value: Value = serde_json::from_slice(bytes).map_err(|_| invalid(""))?;
    let document: GraphEvidenceDocument =
        serde_path_to_error::deserialize(&value).map_err(|error| {
            let mut pointer = String::new();
            for segment in error.path().iter() {
                match segment {
                    serde_path_to_error::Segment::Seq { index } => {
                        pointer.push_str(&format!("/{index}"));
                    }
                    serde_path_to_error::Segment::Map { key } => {
                        pointer.push_str(&format!("/{key}"));
                    }
                    serde_path_to_error::Segment::Enum { .. }
                    | serde_path_to_error::Segment::Unknown => {}
                }
            }
            invalid(pointer)
        })?;
    // A member the declared type does not write, a `null` optional member
    // included, is no canonical encoding of the document.
    let written = serde_json::to_value(&document).map_err(|_| invalid(""))?;
    if written != value {
        return Err(invalid(""));
    }
    Ok(document)
}

/// The decimal `text` writes, canonically.
fn decimal(text: &str, pointer: &str) -> Result<u64, ReplayRefusal> {
    text.parse::<u64>()
        .ok()
        .filter(|value| value.to_string() == text)
        .ok_or_else(|| invalid(pointer))
}

/// The one instance of `parameter` whose written reference is `key`.
fn bound(
    key: &Value,
    object: &EffectiveId,
    pointer: &str,
    subject: &EvidenceSubject<'_, '_, '_>,
) -> Result<ModelInstance, ReplayRefusal> {
    let read: ModelBindingRead =
        serde_json::from_value(key.clone()).map_err(|_| invalid(pointer))?;
    let ctx = subject.ctx;
    let reference = read
        .typed(ctx.bounds(), ctx.builder())
        .map_err(|stop| stop_refusal(ctx, stop))?;
    let admitted = super::replay::claim_instances_for_replay(
        subject.system,
        &ValueType::Reference(object.clone()),
        ctx,
    )?;
    for candidate in admitted.as_slice() {
        let written = subject
            .system
            .written_reference(object.clone(), candidate, ctx.bounds(), ctx.builder())
            .map_err(|stop| ReplayRefusal::Stopped(Box::new(stop)))?
            .map_err(ReplayRefusal::Fault)?;
        if written == reference {
            return Ok(candidate.clone());
        }
    }
    Err(invalid(pointer))
}

/// The bound object per object parameter. A clause with no object parameter
/// writes the `null` pair, one with a single parameter the single form, and
/// one with several the list in declaration order.
fn instance(
    written: &GraphInstanceDocument,
    subject: &EvidenceSubject<'_, '_, '_>,
) -> Result<Vec<ModelInstance>, ReplayRefusal> {
    let refused = || invalid("/instance");
    match (subject.parameters.as_slice(), written) {
        ([], GraphInstanceDocument::Single(single)) => {
            if single.parameter().is_some() || single.key().is_some() {
                return Err(refused());
            }
            Ok(Vec::new())
        }
        ([(name, object)], GraphInstanceDocument::Single(single)) => {
            let (Some(parameter), Some(key)) = (single.parameter(), single.key()) else {
                return Err(refused());
            };
            if parameter != *name {
                return Err(invalid("/instance/parameter"));
            }
            Ok(vec![bound(key, object, "/instance/key", subject)?])
        }
        (parameters, GraphInstanceDocument::List(bindings)) => {
            if parameters.len() < 2 || parameters.len() != bindings.len() {
                return Err(refused());
            }
            parameters
                .iter()
                .zip(bindings)
                .enumerate()
                .map(|(index, ((name, object), binding))| {
                    if binding.parameter != *name {
                        return Err(invalid(format!("/instance/{index}/parameter")));
                    }
                    bound(
                        &binding.key,
                        object,
                        &format!("/instance/{index}/key"),
                        subject,
                    )
                })
                .collect()
        }
        _ => Err(refused()),
    }
}

fn step(
    written: &ModelStepRead,
    pointer: &str,
    subject: &EvidenceSubject<'_, '_, '_>,
) -> Result<ModelStep, ReplayRefusal> {
    if written.kind.is_none() {
        return Err(invalid(format!("{pointer}/type")));
    }
    let ModelTransitionRead::Transition(transition) = &written.transition else {
        return Err(invalid(format!("{pointer}/transition")));
    };
    if written.delay.is_some() != subject.timed {
        return Err(invalid(format!("{pointer}/delay")));
    }
    let delay = match written.delay.as_ref() {
        None => None,
        Some(delay) => Some(
            RationalObject::read(delay, subject.ctx.bounds(), subject.ctx.builder())
                .map_err(|stop| stop_refusal(subject.ctx, stop))?
                .map_err(|_| invalid(format!("{pointer}/delay")))?,
        ),
    };
    Ok(ModelStep {
        transition: subject.restore(transition, &format!("{pointer}/transition"))?,
        post_state: written.post_state.clone().into_key(),
        delay,
    })
}

fn steps(
    written: &[ModelStepRead],
    pointer: &str,
    subject: &EvidenceSubject<'_, '_, '_>,
) -> Result<Vec<ModelStep>, ReplayRefusal> {
    written
        .iter()
        .enumerate()
        .map(|(index, found)| step(found, &format!("{pointer}/{index}"), subject))
        .collect()
}

/// A path whose `initial` is one of the subject's initial states.
fn path(
    written: &ModelPathDocument,
    pointer: &str,
    subject: &EvidenceSubject<'_, '_, '_>,
) -> Result<ModelPath, ReplayRefusal> {
    let member = format!("{pointer}/initial");
    let initial = decimal(&written.initial, &member)?;
    let count = u64::try_from(subject.initial_count).map_err(|_| invalid(&member))?;
    if initial >= count {
        return Err(invalid(member));
    }
    Ok(ModelPath {
        initial: u32::try_from(initial).map_err(|_| invalid(&member))?,
        steps: steps(&written.steps, &format!("{pointer}/steps"), subject)?,
    })
}

/// One witness per initial state, in initial-state order, each a lasso exactly
/// when the claim is an infinite-trace single existential.
#[implements("FR-170-AC-12")]
fn witnesses(
    written: &[GraphWitnessDocument],
    subject: &EvidenceSubject<'_, '_, '_>,
) -> Result<Vec<(WitnessPath, WitnessSourceWire)>, ReplayRefusal> {
    if written.len() != subject.initial_count {
        return Err(invalid("/paths"));
    }
    let lasso = matches!(
        subject.form,
        EvidenceForm::SingleExistential { temporal: true }
    );
    written
        .iter()
        .enumerate()
        .map(|(index, found)| {
            let pointer = format!("/paths/{index}");
            let walked = path(&found.path, &format!("{pointer}/path"), subject)?;
            if usize::try_from(walked.initial).ok() != Some(index) {
                return Err(invalid(format!("{pointer}/path/initial")));
            }
            if matches!(
                subject.form,
                EvidenceForm::SingleExistential { temporal: false }
            ) && !matches!(found.source, WitnessSourceWire::Explored)
            {
                return Err(invalid(format!("{pointer}/source/type")));
            }
            match &found.source {
                WitnessSourceWire::Sampled { seed, trace_index } => {
                    decimal(seed, &format!("{pointer}/source/seed"))?;
                    decimal(trace_index, &format!("{pointer}/source/trace_index"))?;
                }
                WitnessSourceWire::Unrolled { depth } => {
                    decimal(depth, &format!("{pointer}/source/depth"))?;
                }
                WitnessSourceWire::Explored => {}
            }
            let member = format!("{pointer}/loop_entry");
            let walked = match (&found.loop_entry, lasso) {
                (None, false) => WitnessPath::Path(walked),
                (Some(entry), true) => {
                    let entry = decimal(entry, &member)?;
                    if usize::try_from(entry).map_or(true, |at| at > walked.steps.len()) {
                        return Err(invalid(member));
                    }
                    WitnessPath::Lasso(ModelLasso {
                        loop_entry: u32::try_from(entry).map_err(|_| invalid(&member))?,
                        path: walked,
                    })
                }
                (Some(_), false) | (None, true) => return Err(invalid(member)),
            };
            Ok((walked, found.source.clone()))
        })
        .collect()
}

/// The claim predicate role `letter` names for the claim's form.
fn role(letter: PredicateLetter, form: EvidenceForm) -> Option<PredicateRole> {
    let (unique_path, always_possible) = match form {
        EvidenceForm::StateGraph {
            unique_path,
            always_possible,
        } => (unique_path, always_possible),
        EvidenceForm::SingleExistential { .. } => (false, false),
    };
    match letter {
        PredicateLetter::P if !unique_path => Some(PredicateRole::Target),
        PredicateLetter::Y if unique_path => Some(PredicateRole::Target),
        PredicateLetter::Q if always_possible => Some(PredicateRole::From),
        PredicateLetter::X if unique_path => Some(PredicateRole::From),
        PredicateLetter::P | PredicateLetter::Q | PredicateLetter::X | PredicateLetter::Y => None,
    }
}

fn undefined(
    written: &GraphUndefinedDocument,
    stem_steps: usize,
    subject: &EvidenceSubject<'_, '_, '_>,
) -> Result<GraphUndefined, ReplayRefusal> {
    let at = &written.at;
    if u64::try_from(stem_steps).ok() != Some(at.position) {
        return Err(invalid("/undefined/where/position"));
    }
    if at.predicate.is_some() && at.transition.is_some() {
        return Err(invalid("/undefined/where/transition"));
    }
    let predicate = at
        .predicate
        .map(|letter| {
            role(letter, subject.form).ok_or_else(|| invalid("/undefined/where/predicate"))
        })
        .transpose()?;
    let transition = match &at.transition {
        None => None,
        Some(ModelTransitionRead::Transition(transition)) => {
            Some(subject.restore(transition, "/undefined/where/transition")?)
        }
        Some(ModelTransitionRead::Task(_) | ModelTransitionRead::TerminalStutter) => {
            return Err(invalid("/undefined/where/transition"))
        }
    };
    let cause = match crate::spine::undefined_cause(&written.cause)
        .ok_or_else(|| invalid("/undefined/cause"))?
    {
        crate::spine::TemporalUndefinedCause::Kernel(kernel) => UndefinedCause::Kernel(kernel),
        crate::spine::TemporalUndefinedCause::Family(record) => UndefinedCause::Family(record),
        crate::spine::TemporalUndefinedCause::InsufficientData { .. } => {
            return Err(invalid("/undefined/cause"))
        }
    };
    let locus = if at.locus == WireLocus::of(subject.claim) {
        None
    } else {
        Some(location_of(&at.locus, subject)?.ok_or_else(|| invalid("/undefined/where/locus"))?)
    };
    Ok(GraphUndefined {
        predicate,
        transition,
        state_key: at.state_key.clone().into_key(),
        locus,
        cause,
    })
}

/// The expression location whose occurrence `locus` names.
fn location_of(
    locus: &WireLocus,
    subject: &EvidenceSubject<'_, '_, '_>,
) -> Result<Option<filament_semantic_value::location::ExpressionLocation>, ReplayRefusal> {
    let ctx = subject.ctx;
    match subject.occurrences {
        OccurrenceTable::Source(package) => Ok(package
            .checker_record()
            .occurrences(ctx.bounds(), ctx.builder())
            .map_err(|stop| stop_refusal(ctx, stop))?
            .find(|(node, origin, _)| {
                WireLocus::of(&OccurrenceKey::new(node.clone(), origin.clone())) == *locus
            })
            .map(|(_, _, location)| location.clone())),
        OccurrenceTable::Package(input) => Ok(package_location_of(locus, subject, input, ctx)),
    }
}

/// The package route's expression location whose occurrence `locus`
/// names: a claim predicate's, a state clause body's or a terminal's.
fn package_location_of(
    locus: &WireLocus,
    subject: &EvidenceSubject<'_, '_, '_>,
    input: &fsl_eval::simulation::model::PackageModelInput<'_>,
    ctx: &EvalContext<'_>,
) -> Option<filament_semantic_value::location::ExpressionLocation> {
    let at =
        |projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection| {
            projection
                .located_applications()
                .find(|(_, occurrence)| WireLocus::of(occurrence) == *locus)
                .map(|(location, _)| location.clone())
                .or_else(|| {
                    let root = projection.root();
                    let occurrence = projection.occurrence(root)?;
                    (WireLocus::of(occurrence) == *locus)
                        .then(|| projection.location(root).cloned())
                        .flatten()
                })
        };
    for role in [PredicateRole::From, PredicateRole::Target] {
        // A claim with no written predicate for the role has none.
        let Ok(predicate) = input.package().project_state_graph_predicate(
            subject.claim,
            role,
            ctx.bounds(),
            ctx.builder(),
        ) else {
            continue;
        };
        if let Some(found) = at(predicate.projection()) {
            return Some(found);
        }
    }
    for entry in input.state_clauses() {
        let body = input
            .package()
            .project_state_clause(&entry.identity, &entry.name, ctx.bounds(), ctx.builder())
            .ok()?;
        if let Some(found) = at(body.projection()) {
            return Some(found);
        }
    }
    let lent = input.input();
    lent.terminals
        .as_ref()
        .ok()?
        .iter()
        .find_map(|terminal| match terminal.declaration {
            ModelTerminalDeclaration::When(TerminalWhen::Package(predicate)) => {
                at(predicate.projection())
            }
            ModelTerminalDeclaration::When(TerminalWhen::Source(_))
            | ModelTerminalDeclaration::Any => None,
        })
}

/// How an item settled, for the rules on its `evidence` member.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ItemOutcome {
    /// A `proved` item.
    Proved,
    /// A `refuted` item.
    Refuted,
    /// An `inconclusive` item.
    Inconclusive,
}

/// What an item's `evidence` member is read against, all derived by the
/// replay side: whether the claim is a single-existential `hyper` clause, the
/// item's outcome and its instances in FR-361 order.
pub struct ItemEvidenceSubject<'s> {
    /// The claim is a single-existential `hyper` clause.
    pub single_existential: bool,
    /// How the item settled.
    pub outcome: ItemOutcome,
    /// The item's instances in FR-361 order, one binding per parameter.
    pub instances: &'s [Vec<ModelInstance>],
}

/// Reads one evidence value from its bytes.
type ReadOne<'f, S> = dyn Fn(&[u8]) -> Result<GraphEvidence<S>, ReplayRefusal> + 'f;

/// The evidence values the item's `evidence` member (RFC 8785 bytes) holds,
/// each element read by `read_one`, the one reader of a single value.
///
/// A `proved` single-existential item holds a non-empty array of `witness`
/// arms, one per instance in instance order; every other item holds a single
/// value and no array.
///
/// No verdict path calls this reader yet: it is the public reader of an
/// item-evidence array, exercised by `tests/it/item_evidence_read.rs`, and is
/// listed in the trusted base as a codec because the crate exports it. The
/// replay boundary that receives an item-evidence array reads it with this
/// function.
///
/// # Errors
///
/// [`ReplayRefusal::ModelGraphEvidence`] naming the offending member.
#[implements("FSpec-FR-393-AC-7")]
pub fn read_item_evidence<S>(
    evidence: &[u8],
    item: &ItemEvidenceSubject<'_>,
    read_one: &ReadOne<'_, S>,
) -> Result<Vec<GraphEvidence<S>>, ReplayRefusal> {
    let limit = u64::try_from(evidence.len()).map_err(|_| invalid("/evidence"))?;
    let limits = filament_canonical::Limits::new(limit);
    let read = filament_canonical::read(evidence, limit).map_err(|_| invalid("/evidence"))?;
    let canonical =
        filament_canonical::to_vec(&read.root(), limits).map_err(|_| invalid("/evidence"))?;
    if canonical != evidence {
        return Err(invalid("/evidence"));
    }
    let array = item.single_existential && item.outcome == ItemOutcome::Proved;
    let filament_canonical::Node::Array(elements) = read.root().node() else {
        if array {
            return Err(invalid("/evidence"));
        }
        return Ok(vec![read_one(evidence)?]);
    };
    if !array || elements.len() == 0 || elements.len() != item.instances.len() {
        return Err(invalid("/evidence"));
    }
    let mut values = Vec::with_capacity(elements.len());
    for (index, (element, expected)) in elements.zip(item.instances).enumerate() {
        let pointer = format!("/evidence/{index}");
        let bytes = filament_canonical::to_vec(&element, limits).map_err(|_| invalid(&pointer))?;
        let value = read_one(&bytes).map_err(|refusal| match refusal {
            ReplayRefusal::ModelGraphEvidence { pointer: member } => {
                invalid(format!("{pointer}{member}"))
            }
            other => other,
        })?;
        if !matches!(value, GraphEvidence::Witness { .. }) {
            return Err(invalid(format!("{pointer}/arm")));
        }
        if value.over() != expected.as_slice() {
            return Err(invalid(format!("{pointer}/instance")));
        }
        values.push(value);
    }
    Ok(values)
}
