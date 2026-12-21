// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-290 "Reading a plugin result member": the typed readers of a plugin's
//! FR-331 `basis`, `certification`, inconclusive `cause` and canonical
//! assignments. Each takes one wire member as a `serde_json::Value`, accepts
//! only the FR-331 spellings and refuses every value a plugin may not send
//! (ADR-029 PL-7) with an ordered, typed [`PluginResultRefusal`].
//!
//! The `basis` and `cause` readers share one ordered check (FR-290 steps 1 to
//! 8). What differs between them is data: the spellings of each member, the
//! payload members each spelling defines, and the spellings refused for a
//! plugin. Those are the [`BASIS`] and [`CAUSE`] tables below.

use crate::shared_wire::{StateLocus, TransitionIdentity, WireDefectKind};
use filament_exact::NodeKey;
use ix_trace_rs::implements;
use std::collections::BTreeSet;

use serde_json::{Map, Value};

use super::plugin_refusal::read_plugin_cause_kind;
use super::vocabulary::{PluginResultRefusal, ValueFault};
use super::{
    child, first_undefined, Certification, InconclusiveCause, InstanceBound, MemoryBound,
    MemoryBoundMember, ProofBasis,
};
use crate::outcome::ItemLabel;
use crate::proof_result::solver_basis::{BoundDimension, SolverHorizon, SolverMethod};
use crate::witness::{CanonicalAssignment, WitnessValue};
use filament_exact::{Bounds, Integer, Needed, PhysicalStop, Stop, StorageBudget};
use filament_semantic_value::fairness::PropertyForm;
use fsl_foundation::ReductionKind;
use fsl_replay_base::model_check::outcome::{AppliedReduction, Proviso};
use fsl_route::ProviderParty;

mod trace;
pub(crate) use trace::read_hybrid_counterexample as read_hybrid_counterexample_for;

pub use trace::read_plugin_inconclusive_cause_over;

/// A plugin member read: the reading or its typed refusal, inside the stop
/// the wire's bounds raised while reading it.
pub type PluginRead<T> = Result<Result<T, PluginResultRefusal>, filament_exact::Stop>;

/// Why a plugin member read settled nothing: a typed refusal, or the stop
/// the wire's bounds raised, which is carried and never refused.
pub(crate) enum ReadFailure {
    /// The member is refused.
    Refused(PluginResultRefusal),
    /// The wire's bounds stopped the read.
    Stopped(filament_exact::Stop),
}

impl From<PluginResultRefusal> for ReadFailure {
    fn from(refusal: PluginResultRefusal) -> Self {
        Self::Refused(refusal)
    }
}

/// The public form of a read: a stop outside, a refusal inside.
pub(crate) fn settled<T>(read: Result<T, ReadFailure>) -> PluginRead<T> {
    match read {
        Ok(value) => Ok(Ok(value)),
        Err(ReadFailure::Refused(refusal)) => Ok(Err(refusal)),
        Err(ReadFailure::Stopped(stop)) => Err(stop),
    }
}

/// A kernel result read off the wire: a semantic stop is the wire value's
/// own defect and refuses it; any other stop is carried.
fn kernel<T>(
    result: Result<T, filament_exact::Stop>,
    refused: impl FnOnce() -> PluginResultRefusal,
) -> Result<T, ReadFailure> {
    match result {
        Ok(value) => Ok(value),
        Err(filament_exact::Stop::Semantic(_)) => Err(ReadFailure::Refused(refused())),
        Err(stop) => Err(ReadFailure::Stopped(stop)),
    }
}

/// Read a process-provider `refuted` entry's hybrid counterexample.
#[ix_trace_rs::string_edge]
pub fn read_plugin_hybrid_counterexample(
    entry: &Value,
    model: Option<&fsl_semantics::check::CheckedHybridModel>,
) -> PluginRead<crate::hybrid_replay::HybridCounterexample> {
    trace::read_hybrid_counterexample(entry, model, None)
}

/// Read a provider counterexample with the graph and wire identity needed to
/// resolve an undefined-evaluation term locus.
pub fn read_plugin_hybrid_counterexample_over(
    entry: &Value,
    graph: &fsl_semantics::check::SourceCheckedGraph,
    claim: &fsl_semantics::check::CheckedHybridClaim,
    wire: &fsl_package_base::wire_id::WireGraph,
) -> PluginRead<crate::hybrid_replay::HybridCounterexample> {
    let Some(model) = graph.hybrid_models().get(claim.model.get()) else {
        return Ok(Err(invalid("/counterexample/type".to_owned())));
    };
    let Some(claim) = graph
        .hybrid_claims()
        .iter()
        .position(|candidate| std::ptr::eq(candidate, claim))
        .or_else(|| {
            let mut hits = graph
                .hybrid_claims()
                .iter()
                .enumerate()
                .filter(|(_, candidate)| *candidate == claim);
            let (first, _) = hits.next()?;
            hits.next().is_none().then_some(first)
        })
    else {
        return Ok(Err(invalid("/counterexample/kind".to_owned())));
    };
    trace::read_hybrid_counterexample(
        entry,
        Some(model),
        Some(crate::hybrid_replay::UndefinedPackage::Source { graph, claim, wire }),
    )
}

/// The largest FR-331 count, 2^53 - 1.
const MAX_COUNT: u64 = (1 << 53) - 1;

/// A spelling FR-331 lists for a member, with the payload members it
/// defines, in member-name order.
struct Spelling {
    name: &'static str,
    members: &'static [&'static str],
}

const fn spelling(name: &'static str, members: &'static [&'static str]) -> Spelling {
    Spelling { name, members }
}

/// FR-331's `basis` spellings a plugin may send.
const BASIS: &[Spelling] = &[
    spelling("exhaustive", &[]),
    spelling("bounded-complete", &["depth"]),
    spelling("inductive", &["depth"]),
    spelling(
        "bounded-solver",
        &["exhaustive", "horizon", "jumps", "method"],
    ),
    spelling("inductive-solver", &["method"]),
    spelling("reduced", &["reductions"]),
];

/// The `basis` spellings only the core establishes (FR-290 step 3).
const CORE_ONLY_BASIS: &[&str] = &[
    "bounded-proof",
    "closed-form",
    "witnessed",
    "exact-value",
    "value-bounds",
    "zone-certified",
];

/// FR-331's inconclusive `cause` spellings FSL's type holds for a plugin.
const CAUSE: &[Spelling] = &[
    spelling("undecided-successor", &[]),
    spelling("no-initial-state", &[]),
    spelling("no-instance", &[]),
    spelling("sufficient-test-failed", &[]),
    spelling("solver-inconclusive", &[]),
    spelling("insufficient-horizon", &["exhaustive", "horizon", "jumps"]),
    spelling("match-undetermined", &[]),
    spelling("vacuous-match", &[]),
    spelling("bound-reached", &["depth"]),
    spelling("induction-not-closed", &["depth"]),
    spelling("hypotheses-not-established", &["hypothesis", "result"]),
    spelling("reduction-not-preserving", &["form", "reduction"]),
    spelling("constraint-reached", &["boundary_states"]),
    spelling("reduction-horizon", &["max_depth"]),
    spelling("memory-bound-reached", &["limit", "states", "value"]),
    spelling("instance-bound-reached", &["limit", "states", "value"]),
    spelling("mapping-undetermined", &["prefix", "row", "state_key"]),
];

/// FR-331 causes that are valid on the wire but that FSL's type cannot hold
/// for a plugin (FR-290 step 5).
const UNSUPPORTED_CAUSE: &[&str] = &[
    "certificate-rejected",
    "well-definedness-unchecked",
    "symmetry-broken",
    "lasso-not-concretized",
    "no-admitted-behaviour",
];

fn at_index(base: &str, index: usize) -> String {
    format!("{base}/{index}")
}

/// A value outside its domain: `wrong-value-kind` when `kind_ok` is false
/// (the JSON kind is not the kind the domain takes), else `invalid-value`.
fn wrong_kind(pointer: String) -> PluginResultRefusal {
    malformed(false, pointer)
}

fn invalid(pointer: String) -> PluginResultRefusal {
    malformed(true, pointer)
}

fn missing(pointer: String) -> PluginResultRefusal {
    PluginResultRefusal::MissingMember { pointer }
}

fn unknown_member(pointer: String) -> PluginResultRefusal {
    PluginResultRefusal::UnknownMember { pointer }
}

/// `name` of `members`, which the ordered checks before it found present.
fn member<'a>(
    members: &'a Map<String, Value>,
    name: &str,
    base: &str,
) -> Result<&'a Value, PluginResultRefusal> {
    members.get(name).ok_or_else(|| missing(child(base, name)))
}

/// An FR-331 count: a JSON integer from 0 to 2^53 - 1, from 1 when
/// `positive`.
fn count_of(value: &Value, positive: bool, pointer: String) -> Result<u64, PluginResultRefusal> {
    match value.as_u64() {
        Some(count) if count <= MAX_COUNT && (!positive || count >= 1) => Ok(count),
        _ => Err(malformed(value.is_u64() || value.is_i64(), pointer)),
    }
}

fn count(
    members: &Map<String, Value>,
    name: &str,
    base: &str,
    positive: bool,
) -> Result<u64, PluginResultRefusal> {
    count_of(member(members, name, base)?, positive, child(base, name))
}

/// A non-empty JSON string.
fn text_of(value: &Value, pointer: String) -> Result<&str, PluginResultRefusal> {
    match value.as_str() {
        Some(text) if !text.is_empty() => Ok(text),
        _ => Err(malformed(value.is_string(), pointer)),
    }
}

/// The ordered check shared by the `basis` and `cause` readers (FR-290 steps
/// 1 to 7): the object and its `type`, the spelling refusals, and the payload
/// members. It returns the payload and the spelling.
fn check_member<'a>(
    value: &'a Value,
    member_name: &str,
    refuse_spelling: impl Fn(&str) -> Result<(), PluginResultRefusal>,
    table: &'static [Spelling],
    unsupported: &[&str],
) -> Result<(&'a Map<String, Value>, &'static Spelling), PluginResultRefusal> {
    let base = child("", member_name);
    let Value::Object(members) = value else {
        return Err(wrong_kind(base));
    };
    let type_pointer = child(&base, "type");
    let kind = match members.get("type") {
        None => return Err(missing(type_pointer)),
        Some(Value::String(kind)) => kind.as_str(),
        Some(_) => return Err(wrong_kind(type_pointer)),
    };
    refuse_spelling(kind)?;
    let Some(entry) = table.iter().find(|entry| entry.name == kind) else {
        return Err(if unsupported.contains(&kind) {
            PluginResultRefusal::Unsupported {
                pointer: type_pointer,
                feature: kind.to_owned(),
            }
        } else {
            PluginResultRefusal::UnknownSpelling {
                pointer: type_pointer,
            }
        });
    };
    if let Some(absent) = entry
        .members
        .iter()
        .find(|name| !members.contains_key(**name))
    {
        return Err(missing(child(&base, absent)));
    }
    let defined: Vec<&str> = entry
        .members
        .iter()
        .copied()
        .chain(std::iter::once("type"))
        .collect();
    if let Some(extra) = first_undefined(members, &defined) {
        return Err(unknown_member(child(&base, extra)));
    }
    Ok((members, entry))
}

fn refuse_core_only_basis(kind: &str) -> Result<(), PluginResultRefusal> {
    if CORE_ONLY_BASIS.contains(&kind) {
        Err(PluginResultRefusal::CoreOnlyBasis)
    } else {
        Ok(())
    }
}

/// Read the `basis` of a first-party `uncertified` solver entry: a
/// `bounded-solver` or `inductive-solver` basis as for a plugin, except that
/// a `bounded-solver` whose `method` is `flowpipe-unrounded` or
/// `unclassified` is refused `invalid_result`/`invalid-value` at
/// `/basis/method`, since no outcome of those kinds is sound (FR-250, FSpec
/// FR-193 "Solver result on the wire").
///
/// # Errors
///
/// [`PluginResultRefusal`] as for [`read_plugin_basis`]; `Unsupported` at
/// `/basis/type` for any other basis.
#[ix_trace_rs::string_edge]
pub fn read_first_party_solver_basis(basis: &Value) -> PluginRead<ProofBasis> {
    let kind = basis
        .as_object()
        .and_then(|members| members.get("type"))
        .and_then(Value::as_str);
    if !matches!(kind, Some("bounded-solver" | "inductive-solver")) {
        return Ok(Err(PluginResultRefusal::Unsupported {
            pointer: child("/basis", "type"),
            feature: kind.unwrap_or_default().to_owned(),
        }));
    }
    Ok(match read_plugin_basis(basis)? {
        Ok(ProofBasis::BoundedSolver {
            method: SolverMethod::FlowpipeUnrounded | SolverMethod::Unclassified,
            ..
        }) => Err(invalid(child("/basis", "method"))),
        read => read,
    })
}

/// Read a plugin's `proved` entry's `basis` member into a [`ProofBasis`]
/// (FR-290, "Basis and cause"). The checks run in the order of the
/// requirement's steps 1 to 8, and the first refusal is returned.
///
/// # Errors
///
/// [`PluginResultRefusal`]: `Malformed` for a non-object or a value outside
/// its domain, `MissingMember` and `UnknownMember` for payload members,
/// `CoreOnlyBasis` for a basis only the core establishes, `UnknownSpelling`
/// for a `type` outside FR-331 and `Unsupported` for a valid value FSL's type
/// cannot hold.
#[ix_trace_rs::string_edge]
pub fn read_plugin_basis(basis: &Value) -> PluginRead<ProofBasis> {
    settled(basis_read(basis))
}

fn basis_read(basis: &Value) -> Result<ProofBasis, ReadFailure> {
    const BASE: &str = "/basis";
    let (members, entry) = check_member(basis, "basis", refuse_core_only_basis, BASIS, &[])?;
    Ok(match entry.name {
        "exhaustive" => ProofBasis::Exhaustive,
        "bounded-complete" => ProofBasis::BoundedComplete {
            depth: count(members, "depth", BASE, false)?,
        },
        "inductive" => ProofBasis::Inductive {
            depth: count(members, "depth", BASE, false)?,
        },
        "bounded-solver" => {
            let exhaustive = read_exhaustive(
                member(members, "exhaustive", BASE)?,
                child(BASE, "exhaustive"),
            )?;
            let horizon = read_horizon(member(members, "horizon", BASE)?, child(BASE, "horizon"))?;
            let jumps = count(members, "jumps", BASE, false)?;
            let method = read_method(member(members, "method", BASE)?, child(BASE, "method"))?;
            if method == SolverMethod::InductiveEnclosure {
                return Err(invalid(child(BASE, "method")).into());
            }
            ProofBasis::BoundedSolver {
                method,
                horizon,
                jumps,
                exhaustive,
            }
        }
        "inductive-solver" => {
            let method = read_method(member(members, "method", BASE)?, child(BASE, "method"))?;
            if method != SolverMethod::InductiveEnclosure {
                return Err(invalid(child(BASE, "method")).into());
            }
            ProofBasis::InductiveSolver { method }
        }
        _ => ProofBasis::Reduced {
            reductions: read_reductions(
                member(members, "reductions", BASE)?,
                child(BASE, "reductions"),
            )?,
        },
    })
}

#[ix_trace_rs::string_edge]
fn read_method(value: &Value, pointer: String) -> Result<SolverMethod, PluginResultRefusal> {
    let method = text_of(value, pointer.clone())?;
    [
        SolverMethod::DeltaComplete,
        SolverMethod::FlowpipeOutwardRounded,
        SolverMethod::FlowpipeUnrounded,
        SolverMethod::InductiveEnclosure,
        SolverMethod::Unclassified,
    ]
    .into_iter()
    .find(|candidate| candidate.as_str() == method)
    .ok_or_else(|| invalid(pointer))
}

#[ix_trace_rs::string_edge]
fn read_exhaustive(
    value: &Value,
    pointer: String,
) -> Result<BTreeSet<BoundDimension>, PluginResultRefusal> {
    let labels = value
        .as_array()
        .ok_or_else(|| wrong_kind(pointer.clone()))?;
    let mut dimensions = BTreeSet::new();
    for label in labels {
        let dimension = match label.as_str() {
            Some("time") => BoundDimension::Time,
            Some("jumps") => BoundDimension::Jumps,
            _ => return Err(invalid(pointer)),
        };
        if !dimensions.insert(dimension) {
            return Err(invalid(pointer));
        }
    }
    Ok(dimensions)
}

/// Whether `text` is a canonical decimal integer: an optional `-`, then
/// digits with no leading zero.
#[ix_trace_rs::string_edge]
fn canonical_digits(text: &str) -> bool {
    let digits = text.strip_prefix('-').unwrap_or(text);
    !digits.is_empty()
        && digits.bytes().all(|byte| byte.is_ascii_digit())
        && (digits == "0" || !digits.starts_with('0'))
        && text != "-0"
}

/// A checked-package v2 `Rational` `{numerator, denominator}` in lowest
/// terms, with a non-negative numerator and a positive denominator.
fn read_horizon(value: &Value, pointer: String) -> Result<SolverHorizon, ReadFailure> {
    let refuse = || invalid(pointer.clone());
    let Value::Object(members) = value else {
        return Err(wrong_kind(pointer).into());
    };
    if members.len() != 2 {
        return Err(refuse().into());
    }
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    let part = |name: &str| -> Result<Integer, ReadFailure> {
        let text = members
            .get(name)
            .and_then(Value::as_str)
            .filter(|text| canonical_digits(text))
            .ok_or_else(refuse)?;
        kernel(Integer::parse_canonical(text, bounds, storage), refuse)
    };
    let numerator = part("numerator")?;
    let denominator = part("denominator")?;
    let route = crate::certificate::exact_ops::RouteParts {
        bounds,
        storage: storage.clone(),
    };
    let reduced = kernel(
        crate::certificate::exact_ops::ratio(&numerator, &denominator, &route),
        refuse,
    )?;
    if reduced.numerator() != &numerator || reduced.denominator() != &denominator {
        return Err(refuse().into());
    }
    Ok(SolverHorizon::new(reduced, bounds, storage).map_err(|_| refuse())?)
}

fn read_reductions(
    value: &Value,
    pointer: String,
) -> Result<Vec<AppliedReduction>, PluginResultRefusal> {
    match value.as_array() {
        Some(entries) if !entries.is_empty() => entries
            .iter()
            .enumerate()
            .map(|(index, entry)| read_reduction(entry, at_index(&pointer, index)))
            .collect(),
        _ => Err(malformed(value.is_array(), pointer)),
    }
}

/// One `{reduction, parameters, row}` entry of a `reduced` basis.
#[ix_trace_rs::string_edge]
fn read_reduction(value: &Value, pointer: String) -> Result<AppliedReduction, PluginResultRefusal> {
    const MEMBERS: [&str; 3] = ["parameters", "reduction", "row"];
    let Value::Object(members) = value else {
        return Err(wrong_kind(pointer));
    };
    if let Some(absent) = MEMBERS.iter().find(|name| !members.contains_key(**name)) {
        return Err(missing(child(&pointer, absent)));
    }
    if let Some(extra) = first_undefined(members, &MEMBERS) {
        return Err(unknown_member(child(&pointer, extra)));
    }
    let reduction_pointer = child(&pointer, "reduction");
    let parameters_pointer = child(&pointer, "parameters");
    let reduction = text_of(
        member(members, "reduction", &pointer)?,
        reduction_pointer.clone(),
    )?;
    let parameters = member(members, "parameters", &pointer)?;
    let applied = match reduction {
        "symmetry" => {
            return Err(PluginResultRefusal::Unsupported {
                pointer: reduction_pointer,
                feature: reduction.to_owned(),
            });
        }
        "partial-order" => read_proviso(parameters, parameters_pointer)?,
        "copy-swap" => read_classes(parameters, parameters_pointer)?,
        _ => return Err(invalid(reduction_pointer)),
    };
    text_of(member(members, "row", &pointer)?, child(&pointer, "row"))?;
    Ok(applied)
}

#[ix_trace_rs::string_edge]
fn read_proviso(
    parameters: &Value,
    pointer: String,
) -> Result<AppliedReduction, PluginResultRefusal> {
    let Value::Object(members) = parameters else {
        return Err(wrong_kind(pointer));
    };
    let proviso = member(members, "proviso", &pointer)?;
    if let Some(extra) = first_undefined(members, &["proviso"]) {
        return Err(unknown_member(child(&pointer, extra)));
    }
    match proviso.as_str() {
        Some("breadth-first-revisit") => Ok(AppliedReduction::PartialOrder {
            proviso: Proviso::BreadthFirstRevisit,
        }),
        other => Err(malformed(other.is_some(), child(&pointer, "proviso"))),
    }
}

fn read_classes(
    parameters: &Value,
    pointer: String,
) -> Result<AppliedReduction, PluginResultRefusal> {
    let Value::Object(members) = parameters else {
        return Err(wrong_kind(pointer));
    };
    let classes = member(members, "classes", &pointer)?;
    if let Some(extra) = first_undefined(members, &["classes"]) {
        return Err(unknown_member(child(&pointer, extra)));
    }
    let classes_pointer = child(&pointer, "classes");
    let Some(entries) = classes.as_array() else {
        return Err(wrong_kind(classes_pointer));
    };
    let classes = entries
        .iter()
        .enumerate()
        .map(|(index, entry)| read_class(entry, at_index(&classes_pointer, index)))
        .collect::<Result<_, _>>()?;
    Ok(AppliedReduction::CopySwap { classes })
}

/// A class of two or more distinct non-empty strings.
fn read_class(value: &Value, pointer: String) -> Result<Vec<String>, PluginResultRefusal> {
    let Some(entries) = value.as_array() else {
        return Err(wrong_kind(pointer));
    };
    let class = entries
        .iter()
        .map(|entry| match entry.as_str() {
            Some(name) if !name.is_empty() => Ok(name),
            other => Err(malformed(other.is_some(), pointer.clone())),
        })
        .collect::<Result<Vec<&str>, _>>()?;
    let mut distinct = class.clone();
    distinct.sort_unstable();
    distinct.dedup();
    if class.len() >= 2 && distinct.len() == class.len() {
        Ok(class.into_iter().map(str::to_owned).collect())
    } else {
        Err(invalid(pointer))
    }
}

/// Read a plugin's `proved` entry's `certification` member (FR-290,
/// "Certification"). Only the label of the registered `party` is accepted:
/// `trusted` for a `ThirdParty` provider and `uncertified` for a `FirstParty`
/// one. It carries no value: an accepted entry's record carries the party's
/// label (`TerminalRecord::from_plugin_proof`). `None` is an absent member.
///
/// # Errors
///
/// `MissingMember` for an absent member, `Malformed` for a non-string or a
/// string outside FR-331's three labels, and `CertificationMismatch` for any
/// other of the three.
#[ix_trace_rs::string_edge]
#[implements("FR-290-AC-22")]
pub fn read_plugin_certification(
    certification: Option<&Value>,
    party: ProviderParty,
) -> Result<(), PluginResultRefusal> {
    const POINTER: &str = "/certification";
    let expected = match party {
        ProviderParty::ThirdParty => Certification::Trusted,
        ProviderParty::FirstParty => Certification::Uncertified,
    };
    match certification {
        None => Err(missing(POINTER.to_owned())),
        Some(Value::String(label)) if label == expected.as_str() => Ok(()),
        Some(Value::String(label))
            if matches!(label.as_str(), "certified" | "uncertified" | "trusted") =>
        {
            Err(PluginResultRefusal::CertificationMismatch {
                expected,
                received: label.clone(),
            })
        }
        Some(other) => Err(malformed(other.is_string(), POINTER.to_owned())),
    }
}

/// Read an `inconclusive` entry's `cause` member into an
/// [`InconclusiveCause`] (FR-290, "Basis and cause"). The checks run in the
/// order of the requirement's steps 1 to 8, and the first refusal is
/// returned.
///
/// # Errors
///
/// [`PluginResultRefusal`]: `Malformed`, `MissingMember` and `UnknownMember`
/// as for [`read_plugin_basis`], `FslOnlyCause` for a cause only FSL settles,
/// `UnknownSpelling` for a `type` outside FR-331 and `Unsupported` for a
/// valid FR-331 cause FSL's type cannot hold for a plugin.
#[ix_trace_rs::string_edge]
pub fn read_plugin_inconclusive_cause(cause: &Value) -> PluginRead<InconclusiveCause> {
    settled(cause_read(cause))
}

fn cause_read(cause: &Value) -> Result<InconclusiveCause, ReadFailure> {
    const BASE: &str = "/cause";
    let (members, entry) = check_member(
        cause,
        "cause",
        read_plugin_cause_kind,
        CAUSE,
        UNSUPPORTED_CAUSE,
    )?;
    Ok(match entry.name {
        "undecided-successor" => InconclusiveCause::UndecidedSuccessor,
        "no-initial-state" => InconclusiveCause::NoInitialState,
        "no-instance" => InconclusiveCause::NoInstance,
        "sufficient-test-failed" => InconclusiveCause::SufficientTestFailed,
        "solver-inconclusive" => InconclusiveCause::SolverInconclusive {
            trace: None,
            replay: None,
        },
        "insufficient-horizon" => InconclusiveCause::InsufficientHorizon {
            exhaustive: read_exhaustive(
                member(members, "exhaustive", BASE)?,
                child(BASE, "exhaustive"),
            )?,
            horizon: read_horizon(member(members, "horizon", BASE)?, child(BASE, "horizon"))?,
            jumps: count(members, "jumps", BASE, false)?,
        },
        "match-undetermined" => InconclusiveCause::MatchUndetermined,
        "vacuous-match" => InconclusiveCause::VacuousMatch,
        "bound-reached" => InconclusiveCause::BoundReached {
            depth: count(members, "depth", BASE, false)?,
        },
        "induction-not-closed" => InconclusiveCause::InductionNotClosed {
            depth: count(members, "depth", BASE, false)?,
        },
        "hypotheses-not-established" => InconclusiveCause::HypothesesNotEstablished {
            hypothesis: read_node(
                member(members, "hypothesis", BASE)?,
                child(BASE, "hypothesis"),
            )?,
            result: read_result(member(members, "result", BASE)?, child(BASE, "result"))?,
        },
        "reduction-not-preserving" => {
            let form_value = member(members, "form", BASE)?;
            let reduction = read_reduction_kind(
                member(members, "reduction", BASE)?,
                child(BASE, "reduction"),
            )?;
            match form_value.as_str() {
                Some("possible") => InconclusiveCause::StateGraphReductionNotPreserving {
                    reduction,
                    form: crate::StateGraphPropertyForm::Possible,
                },
                Some("always-possible") => InconclusiveCause::StateGraphReductionNotPreserving {
                    reduction,
                    form: crate::StateGraphPropertyForm::AlwaysPossible,
                },
                Some("unique-path") => InconclusiveCause::StateGraphReductionNotPreserving {
                    reduction,
                    form: crate::StateGraphPropertyForm::UniquePath,
                },
                _ => InconclusiveCause::ReductionNotPreserving {
                    form: read_form(form_value, child(BASE, "form"))?,
                    reduction,
                },
            }
        }
        "constraint-reached" => InconclusiveCause::ConstraintReached {
            boundary_states: count(members, "boundary_states", BASE, true)?,
        },
        "reduction-horizon" => InconclusiveCause::ReductionHorizon {
            max_depth: count(members, "max_depth", BASE, false)?,
        },
        "memory-bound-reached" => {
            let member_name = read_memory_limit(members, BASE)?;
            let states = count(members, "states", BASE, true)?;
            let value = count(members, "value", BASE, true)?;
            InconclusiveCause::MemoryBoundReached {
                bound: MemoryBound {
                    member: member_name,
                    value,
                },
                states,
            }
        }
        "instance-bound-reached" => {
            read_instance_limit(members, BASE)?;
            let states = count(members, "states", BASE, true)?;
            let value = count(members, "value", BASE, true)?;
            InconclusiveCause::InstanceBoundReached {
                bound: InstanceBound { value },
                states,
            }
        }
        _ => {
            check_prefix(member(members, "prefix", BASE)?, child(BASE, "prefix"))?;
            text_of(member(members, "row", BASE)?, child(BASE, "row"))?;
            check_state(
                member(members, "state_key", BASE)?,
                child(BASE, "state_key"),
            )?;
            InconclusiveCause::MappingUndetermined
        }
    })
}

#[ix_trace_rs::string_edge]
fn read_form(value: &Value, pointer: String) -> Result<PropertyForm, PluginResultRefusal> {
    if let Value::Object(members) = value {
        return read_refinement_form(members, &pointer);
    }
    let form = text_of(value, pointer.clone())?;
    match form {
        "reachable-invariant" => Ok(PropertyForm::ReachableInvariant),
        "bounded-mltl" => Ok(PropertyForm::BoundedMltl),
        "safety" => Ok(PropertyForm::Safety),
        "liveness" => Ok(PropertyForm::Liveness),
        other => Err(PluginResultRefusal::Unsupported {
            pointer,
            feature: other.to_owned(),
        }),
    }
}

/// The canonical spelling of `PropertyForm::Refinement` (filament-semantic-value
/// FR-121): `{"refinement":{"liveness":<bool>}}` and nothing else.
fn read_refinement_form(
    members: &Map<String, Value>,
    pointer: &str,
) -> Result<PropertyForm, PluginResultRefusal> {
    if let Some(name) = first_undefined(members, &["refinement"]) {
        return Err(unknown_member(child(pointer, name)));
    }
    let body_pointer = child(pointer, "refinement");
    let body = member(members, "refinement", pointer)?;
    let Value::Object(body_members) = body else {
        return Err(wrong_kind(body_pointer));
    };
    if let Some(name) = first_undefined(body_members, &["liveness"]) {
        return Err(unknown_member(child(&body_pointer, name)));
    }
    let liveness_pointer = child(&body_pointer, "liveness");
    match member(body_members, "liveness", &body_pointer)? {
        Value::Bool(liveness) => Ok(PropertyForm::Refinement {
            liveness: *liveness,
        }),
        _ => Err(wrong_kind(liveness_pointer)),
    }
}

#[ix_trace_rs::string_edge]
fn read_reduction_kind(
    value: &Value,
    pointer: String,
) -> Result<ReductionKind, PluginResultRefusal> {
    match value.as_str() {
        Some("symmetry") => Ok(ReductionKind::Symmetry),
        Some("partial-order") => Ok(ReductionKind::PartialOrder),
        Some("constraint") => Ok(ReductionKind::StateConstraint),
        other => Err(malformed(other.is_some(), pointer)),
    }
}

#[ix_trace_rs::string_edge]
fn read_memory_limit(
    members: &Map<String, Value>,
    base: &str,
) -> Result<MemoryBoundMember, PluginResultRefusal> {
    match member(members, "limit", base)?.as_str() {
        Some("max_store_buffer") => Ok(MemoryBoundMember::MaxStoreBuffer),
        Some("max_messages") => Ok(MemoryBoundMember::MaxMessages),
        other => Err(malformed(other.is_some(), child(base, "limit"))),
    }
}

#[ix_trace_rs::string_edge]
fn read_instance_limit(
    members: &Map<String, Value>,
    base: &str,
) -> Result<(), PluginResultRefusal> {
    match member(members, "limit", base)?.as_str() {
        Some("max_live_instances") => Ok(()),
        other => Err(malformed(other.is_some(), child(base, "limit"))),
    }
}

/// A structural node identity: exactly `package`, `path` and `ordinal`.
fn read_node(value: &Value, pointer: String) -> Result<NodeKey, ReadFailure> {
    let Value::Object(_) = value else {
        return Err(wrong_kind(pointer).into());
    };
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    kernel(
        fsl_foundation::node_wire::node_key_from_json(value, bounds, storage),
        || malformed(true, pointer),
    )
}

/// An FR-331 `ResultValue`.
#[ix_trace_rs::string_edge]
fn read_result(value: &Value, pointer: String) -> Result<ItemLabel, PluginResultRefusal> {
    Ok(match value.as_str() {
        Some("proved") => ItemLabel::Proved,
        Some("refuted") => ItemLabel::Refuted,
        Some("tested") => ItemLabel::Tested,
        Some("measured") => ItemLabel::Measured,
        Some("inconclusive") => ItemLabel::Inconclusive,
        Some("unsupported") => ItemLabel::Unsupported,
        Some("declined") => ItemLabel::Declined,
        Some("incomplete") => ItemLabel::Incomplete,
        Some("failed") => ItemLabel::Failed,
        _ => return Err(malformed(value.is_string(), pointer)),
    })
}

/// An FR-331 State `{key}`.
#[implements("FR-290-AC-9")]
fn check_state(value: &Value, pointer: String) -> Result<(), PluginResultRefusal> {
    StateLocus::read(value).map(drop).map_err(|defect| {
        let at = format!("{pointer}{}", defect.pointer);
        match defect.kind {
            WireDefectKind::Missing => missing(at),
            WireDefectKind::UnknownMember => unknown_member(at),
            WireDefectKind::WrongKind => wrong_kind(at),
            WireDefectKind::Invalid | WireDefectKind::UnknownVariant => invalid(at),
        }
    })
}

/// The `prefix` of a `mapping-undetermined` cause: FR-331 `ModelStep`s
/// (FR-364): `transition` and `post_state`, plus `delay` when present.
fn check_prefix(value: &Value, pointer: String) -> Result<(), PluginResultRefusal> {
    let Some(steps) = value.as_array() else {
        return Err(wrong_kind(pointer));
    };
    steps
        .iter()
        .enumerate()
        .try_for_each(|(index, step)| check_model_step(step, at_index(&pointer, index)))
}

#[ix_trace_rs::string_edge]
fn check_model_step(step: &Value, pointer: String) -> Result<(), PluginResultRefusal> {
    let Value::Object(members) = step else {
        return Err(wrong_kind(pointer));
    };
    for required in ["post_state", "transition"] {
        if !members.contains_key(required) {
            return Err(missing(child(&pointer, required)));
        }
    }
    if let Some(extra) = first_undefined(members, &["delay", "post_state", "transition"]) {
        return Err(unknown_member(child(&pointer, extra)));
    }
    if let Some(delay) = members.get("delay") {
        check_delay(delay, child(&pointer, "delay"))?;
    }
    check_state(
        member(members, "post_state", &pointer)?,
        child(&pointer, "post_state"),
    )?;
    let transition_pointer = child(&pointer, "transition");
    let transition = member(members, "transition", &pointer)?;
    let well_formed = transition.as_object().is_some_and(|fields| {
        match fields.get("type").and_then(Value::as_str) {
            Some("terminal-stutter") => fields.len() == 1,
            Some("transition") => TransitionIdentity::read(transition).is_ok(),
            _ => false,
        }
    });
    if well_formed {
        Ok(())
    } else {
        Err(malformed(transition.is_object(), transition_pointer))
    }
}

/// A step's `delay`: an exact rational `{numerator, denominator}`.
fn check_delay(value: &Value, pointer: String) -> Result<(), PluginResultRefusal> {
    let Some(members) = value.as_object() else {
        return Err(wrong_kind(pointer));
    };
    let part = |name: &str| {
        members
            .get(name)
            .and_then(Value::as_str)
            .filter(|text| canonical_digits(text))
    };
    match (members.len(), part("numerator"), part("denominator")) {
        (2, Some(_), Some(denominator)) if denominator != "0" && !denominator.starts_with('-') => {
            Ok(())
        }
        _ => Err(invalid(pointer)),
    }
}

/// Read an item's `counterexamples` entry into the canonical assignments
/// `ReplaySource::Input` replays (FR-290, "Assignments"). The entry's
/// `request_index` and `backend` are not checked: the driver joins the entry
/// to its item by `request_index`.
///
/// # Errors
///
/// [`PluginResultRefusal`]: `Malformed` at `""` for a non-object entry,
/// `MissingCounterexample` at `/counterexample` or `/counterexample/type`
/// for an entry with no assignments to replay, `UnknownMember`,
/// `MissingMember` and `Malformed` for the members of the counterexample and
/// its values, in the order FSpec FR-331 reads them.
#[ix_trace_rs::string_edge]
#[implements("FR-621-AC-34")]
pub fn read_plugin_assignments(
    entry: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> PluginRead<Vec<CanonicalAssignment>> {
    const BASE: &str = "/counterexample";
    let Value::Object(members) = entry else {
        return Ok(Err(wrong_kind(String::new())));
    };
    let Some(counterexample) = members.get("counterexample") else {
        return Ok(Err(PluginResultRefusal::MissingCounterexample {
            pointer: BASE.to_owned(),
            cause: ValueFault::MissingMember,
        }));
    };
    if let Some(extra) = first_undefined(members, &["backend", "counterexample", "request_index"]) {
        return Ok(Err(unknown_member(child("", extra))));
    }
    read_assignment_counterexample(counterexample, bounds, storage)
}

/// Read the assignments body of a result counterexample through the native reader.
///
/// # Errors
/// Preserves the same typed member/value refusal as [`read_plugin_assignments`].
#[ix_trace_rs::string_edge]
#[implements("FR-621-AC-34")]
pub fn read_assignment_counterexample(
    counterexample: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> PluginRead<Vec<CanonicalAssignment>> {
    settled(assignments_read(counterexample, bounds, storage))
}

fn assignments_read(
    counterexample: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<CanonicalAssignment>, ReadFailure> {
    const BASE: &str = "/counterexample";
    let not_assignments = |cause| PluginResultRefusal::MissingCounterexample {
        pointer: child(BASE, "type"),
        cause,
    };
    let Value::Object(counterexample) = counterexample else {
        return Err(PluginResultRefusal::MissingCounterexample {
            pointer: BASE.to_owned(),
            cause: ValueFault::WrongValueKind,
        }
        .into());
    };
    match counterexample.get("type") {
        None => return Err(not_assignments(ValueFault::MissingMember).into()),
        Some(Value::String(kind)) if kind == "assignments" => {}
        Some(Value::String(_)) => return Err(not_assignments(ValueFault::InvalidValue).into()),
        Some(_) => return Err(not_assignments(ValueFault::WrongValueKind).into()),
    }
    let values_pointer = child(BASE, "values");
    let Some(values) = counterexample.get("values") else {
        return Err(missing(values_pointer).into());
    };
    if let Some(extra) = first_undefined(counterexample, &["type", "values"]) {
        return Err(unknown_member(child(BASE, extra)).into());
    }
    let Value::Array(values) = values else {
        return Err(wrong_kind(values_pointer).into());
    };
    let requested_bytes = values
        .len()
        .checked_mul(size_of::<CanonicalAssignment>())
        .ok_or(ReadFailure::Stopped(Stop::Physical(
            PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            },
        )))?;
    let _lease = storage
        .reserve(filament_exact::length_amount(requested_bytes))
        .map_err(ReadFailure::Stopped)?;
    let mut assignments: Vec<CanonicalAssignment> = Vec::new();
    assignments.try_reserve_exact(values.len()).map_err(|_| {
        ReadFailure::Stopped(Stop::Physical(PhysicalStop::Allocation { requested_bytes }))
    })?;
    for (index, element) in values.iter().enumerate() {
        bounds.poll().map_err(ReadFailure::Stopped)?;
        let pointer = at_index(&values_pointer, index);
        let assignment = read_assignment(element, &pointer, bounds, storage)?;
        for earlier in &assignments {
            bounds.poll().map_err(ReadFailure::Stopped)?;
            if earlier.parameter == assignment.parameter {
                return Err(invalid(child(&pointer, "parameter")).into());
            }
        }
        assignments.push(assignment);
    }
    Ok(assignments)
}

fn read_assignment(
    element: &Value,
    pointer: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CanonicalAssignment, ReadFailure> {
    let Value::Object(members) = element else {
        return Err(wrong_kind(pointer.to_owned()).into());
    };
    for required in ["parameter", "value"] {
        if !members.contains_key(required) {
            return Err(missing(child(pointer, required)).into());
        }
    }
    if let Some(extra) = first_undefined(members, &["parameter", "value"]) {
        return Err(unknown_member(child(pointer, extra)).into());
    }
    let parameter_pointer = child(pointer, "parameter");
    let text = member(members, "parameter", pointer)?;
    let parameter = kernel(
        fsl_foundation::node_wire::node_key_from_json(text, bounds, storage),
        || malformed(text.is_object(), parameter_pointer),
    )?;
    let value = from_wire_json(
        member(members, "value", pointer)?,
        &child(pointer, "value"),
        bounds,
        storage,
    )?;
    Ok(CanonicalAssignment { parameter, value })
}

use crate::witness::EntryReadError;

/// The value a plugin's FR-331 wire writes as the JSON value `value`
/// (FR-290 "Assignments"): the FR-070 decode of the value's RFC 8785
/// encoding. The wire frame need not be written in canonical form, so
/// the encoding is canonicalised here rather than compared.
/// A decode fault refuses the value at `pointer`; a stop is carried.
fn from_wire_json(
    value: &serde_json::Value,
    pointer: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<WitnessValue, ReadFailure> {
    let mut size = AssignmentWireSize {
        bounds,
        bytes: 0,
        stopped: None,
    };
    let measured = serde_json::to_writer(&mut size, value);
    if let Some(stop) = size.stopped {
        return Err(ReadFailure::Stopped(stop));
    }
    measured.map_err(|_| invalid(pointer.to_owned()))?;
    let _lease = storage
        .reserve(filament_exact::length_amount(size.bytes))
        .map_err(ReadFailure::Stopped)?;
    let mut written = Vec::new();
    written.try_reserve_exact(size.bytes).map_err(|_| {
        ReadFailure::Stopped(Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: size.bytes,
        }))
    })?;
    serde_json::to_writer(&mut written, value).map_err(|_| invalid(pointer.to_owned()))?;
    bounds.poll().map_err(ReadFailure::Stopped)?;
    WitnessValue::from_wire_bytes(&written, bounds, storage).map_err(|error| match error {
        EntryReadError::Fault(_) => ReadFailure::Refused(invalid(pointer.to_owned())),
        EntryReadError::Stopped(stop) => ReadFailure::Stopped(stop),
    })
}

/// Count the JSON buffer before allocating it. The stop is retained outside
/// serde's I/O error so cancellation and capacity keep their original cause.
struct AssignmentWireSize<'a> {
    bounds: &'a Bounds,
    bytes: usize,
    stopped: Option<Stop>,
}

impl std::io::Write for AssignmentWireSize<'_> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        match self.bounds.poll().and_then(|()| {
            self.bytes
                .checked_add(bytes.len())
                .ok_or(Stop::Physical(PhysicalStop::Capacity {
                    requested: Needed::Unrepresentable,
                }))
        }) {
            Ok(total) => {
                self.bytes = total;
                Ok(bytes.len())
            }
            Err(stop) => {
                self.stopped = Some(stop);
                Err(std::io::ErrorKind::Other.into())
            }
        }
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

use fsl_replay_base::proof_result::plugin_refusal::malformed;
