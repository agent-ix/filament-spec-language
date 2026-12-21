// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bridges one FR-151 dispatch family from its normalized model into the
//! value checker (TC-196 D06-D08).
//!
//! [`crate::model::dispatch::link_dispatch`] links a dispatch family by
//! [`DeclarationKey`] alone; it has no `Expression` to check and builds no
//! call-graph index (its own module docs record both as out of scope: it is
//! link-time linking only). This module is the other half: for one
//! dispatch-eligible root operation, it types every linked candidate's
//! effective precondition and body against
//! [`crate::check::PackageDeclarations`], and translates
//! `link_dispatch`'s [`DeclarationKey`]-keyed
//! [`crate::model::dispatch::DispatchTable`] into the checked layer's
//! [`EffectiveId`]- and function-index-keyed
//! [`filament_checked::model::dispatch::DispatchTable`], ready for
//! [`PackageDeclarations::check`](crate::check::PackageDeclarations)
//! and the evaluator.
//!
//! Pure: no intake, no I/O. It takes a caller-supplied [`EffectiveView`],
//! which carries the [`DomainPackage`] it was normalized from, and an
//! [`OperationClauses`] side table naming each candidate's own clause
//! `Expression` and signature. `DomainPackage` carries no `Expression` payload —
//! adding one would perturb the
//! `model-effective-declaration.schema.json`/`model-complete.md`
//! correspondence every other rung of this crate keys against — so the clause
//! source is the unit's own: the production caller,
//! [`PackageDeclarations::link_dispatch`], builds the side table from the
//! unit's `operation-body` declarations and `pre` clauses (FR-302).
//!
//! Scope, kept to exactly what TC-196 D06-D08 need (re-read this note before
//! extending it):
//!
//! - One dispatch-eligible operation at a time, mirroring `link_dispatch`'s
//!   own per-operation signature. A package with several dispatched calls
//!   calls this once per distinct called family root and merges the
//!   resulting `functions`/`dispatch_operations`/`dispatch_tables`
//!   (`PackageDeclarations::link_dispatch`).
//! - The receiver's admitted static types are derived from
//!   `table.entries()` and the model's effective view, not supplied by the
//!   caller: each subtype's [`DeclarationKey`] resolves to its
//!   [`EffectiveId`] through [`EffectiveView::type_identities`], the identity
//!   a `Reference<T>` value's type component carries (ADR-013 O-05). One
//!   [`DispatchOperation`] entry is built per distinct [`EffectiveId`]
//!   a `table.entries()` subtype resolves to, wherever that
//!   subtype's own winning candidate is `root.key` itself (#176, tightened
//!   by #204 round 1's M5) -- the operation's own declared owner, plus every
//!   conforming subtype that inherits the operation unredefined. A subtype
//!   that redefines it is exposed by that redefiner's own, separate
//!   `checked_dispatch_operation` call instead, so no two calls ever expose
//!   the same `(receiver_type, member)` pair.
//! - Parameter and result types come from [`OperationClauses`], not from a
//!   translation of `OperationMemberRecord`'s own producer-interface
//!   parameter/result records: turning a model-layer type reference into a
//!   checker [`ValueType`] is its own, separately-scoped piece of work
//!   (needed well beyond dispatch), so this bridge accepts it pre-translated
//!   exactly as `link_dispatch` accepts `view` pre-normalized.
//! - Every distinct linked candidate must itself be a query -- a declared
//!   result and an empty effect set (#174, FR-151's own restriction on what
//!   may be a dispatch target) -- checked directly against each candidate's
//!   own [`crate::model::domain_package::OperationMemberRecord`], not the
//!   pre-translated `OperationClauses`: `checked_dispatch_operation` refuses
//!   [`DispatchBridgeRefusal::NotAQuery`] before typing any candidate's
//!   clauses when one is not, since nothing earlier in `src/`'s own pipeline
//!   enforces it (see that variant's own doc for the FR-272 cause choice).
//!
//! Effective-precondition semantics (FR-151
//! `filament.model.conformance.refinement/v1`: `own(m) or eff(r)` for the one
//! member `r` that `m` redefines, `own(m)` being the member's own
//! precondition clauses conjoined in ascending clause name (UTF-8 bytes)
//! under FR-006's short-circuit, whatever their source position, unit or
//! link order; an absent own precondition is `true`) are computed twice, for
//! two different consumers, over the same redefinition ancestry:
//!
//! - `effective_terms` is the *runtime* computation: Boolean absorption
//!   (`true ∨ X = true`) means the walk stops the instant any node in the
//!   ancestry (starting at the candidate itself) has an absent own clause,
//!   yielding [`DispatchCandidate::precondition`] — `None` exactly when the
//!   effective precondition is unconditionally `true` (TC-196 D06: B.size's
//!   own precondition is absent, so its guard is skipped even though A.size
//!   still declares one).
//! - `ancestor_closure` is the *static* FR-146 call-graph computation: it
//!   walks the full ancestry unconditionally, regardless of runtime
//!   short-circuiting, because the call-graph edge FR-151 requires ("an
//!   edge... to every precondition clause of every candidate's effective
//!   precondition, which the call evaluates") is a *reachability* fact, not
//!   a runtime-value fact. TC-196 D08 depends on this: B.size's runtime
//!   guard is skipped, but its static ancestry still reaches PS, so the
//!   self-recursive call through `self.size()` inside PS still closes a
//!   cycle back to PS.
//!
//! One shared checked [`FunctionDeclaration`] is built per *authored*
//! (non-absent) precondition clause, reused by every candidate that inherits
//! it by redefinition — never duplicated per candidate. A candidate's own
//! [`DispatchCandidate::precondition`] reuses that shared function directly
//! when its own clause is the only contributing term; a combinator function
//! is synthesized only when a genuine multi-term disjunction is needed (the
//! candidate's own clause and at least one ancestor both contribute a real,
//! non-absent term), splicing each ancestor term inline via parameter
//! substitution rather than a runtime call by name (every synthesized
//! function here is built with [`FunctionDeclaration::clause`], so none of
//! them is reachable through an ordinary named call in the first place —
//! TC-196 D07's bypass).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::check::PackageDeclarations;
use super::lowering::{AdmittedModel, ModelClause};
use crate::model::accounting::NormalizationMeter;
use crate::model::dispatch::{
    link_dispatch_counted, DispatchLinkOutcome, FamilySteps, GeneralizationClosure,
    LinkCheckOutcome,
};
use crate::model::domain_package::{DomainPackage, DomainPackageRecord, OperationMemberRecord};
use crate::model::normalize::{EffectiveView, ModelRefusal, ModelRefusalCause};
use filament_checked::key::DeclarationKey;
use filament_checked::model::dispatch::DispatchOperation;
use std::ops::ControlFlow;

use filament_exact::EffectiveId;
use filament_exact::ValueType;
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_forms::{
    BinaryOperator, DeclaredClauseKind, ExprId, ExprNode, Expression, FunctionDeclaration,
};
use fsl_foundation::diagnostic::Code;

/// One dispatch candidate's own clause `Expression`s and signature, supplied
/// by the caller since [`DomainPackage`] carries no `Expression` payload. Every
/// operation this bridge is asked to check — the root operation and every
/// one of its linked candidates — needs an entry.
#[derive(Debug, Default)]
pub struct OperationClauses {
    /// The unqualified member name. Only the *root* operation's entry is
    /// consulted for this field.
    pub member: BTreeMap<DeclarationKey, String>,
    /// Declared parameters, receiver first: element 0 is always the
    /// receiver (`self`) parameter every candidate's own
    /// [`FunctionDeclaration`] needs at slot 0, matching how the evaluator's
    /// `NodeKind::Dispatch` binds `[receiver, ..arguments]` positionally into
    /// a linked candidate's frame. [`DispatchOperation::parameters`] (the
    /// call site's own argument types) is everything after that receiver
    /// element; this bridge strips it when building the call site.
    pub parameters: BTreeMap<DeclarationKey, Vec<(String, ValueType)>>,
    /// Required data-argument count for each declared operation; any
    /// remaining arguments in the signature are optional.
    pub required_arity: BTreeMap<DeclarationKey, usize>,
    /// The declared result type.
    pub result: BTreeMap<DeclarationKey, ValueType>,
    /// This operation's own precondition clause, when it declares one.
    pub own_precondition: BTreeMap<DeclarationKey, Expression>,
    /// This operation's own body clause. Required for every linked
    /// candidate (an operation without a body is never a candidate;
    /// `link_dispatch` already filters those out).
    pub own_body: BTreeMap<DeclarationKey, Expression>,
    /// Exact source declaration paths for source-model clause functions.
    /// The path is retained by assembly with the authored operation clause;
    /// selected model functions leave these maps empty.
    pub source_precondition_declarations: BTreeMap<DeclarationKey, Vec<String>>,
    /// Exact source declaration paths for source-model operation bodies.
    pub source_body_declarations: BTreeMap<DeclarationKey, Vec<String>>,
    /// Exact source declaration paths for source-model effective
    /// preconditions synthesized from inherited clauses.
    pub source_effective_precondition_declarations: BTreeMap<DeclarationKey, Vec<String>>,
    /// The identity of the source unit that owns these operations, when they
    /// are a source model's: its clause functions are named under that
    /// identity, the package the emitted nodes carry (FSpec FR-322), so both
    /// routes locate a value loss under one name.
    pub source_owner_identity: Option<String>,
}

impl OperationClauses {
    /// The name of the clause function of `key` and `suffix`: the key's node,
    /// spelled under the owning source's identity for a source model.
    fn function_name(&self, key: &DeclarationKey, suffix: &str) -> String {
        let prefix = format!("ix://{}/", key.package);
        let node = match (&self.source_owner_identity, key.node.strip_prefix(&prefix)) {
            (Some(identity), Some(declaration)) => format!("ix://{identity}/{declaration}"),
            _ => key.node.clone(),
        };
        format!("{node}{suffix}")
    }
}

/// Which [`OperationClauses`] field [`DispatchBridgeRefusal::MissingClauseData`]
/// found no entry under, as a closed set the compiler checks rather than a
/// free-text field name.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MissingClauseField {
    /// [`OperationClauses::member`].
    Member,
    /// [`OperationClauses::parameters`].
    Parameters,
    /// [`OperationClauses::result`].
    Result,
    /// [`OperationClauses::own_precondition`].
    OwnPrecondition,
    /// [`OperationClauses::own_body`].
    OwnBody,
}

/// Why [`checked_dispatch_operation`] could not produce a checked
/// [`PackageDeclarations`].
#[derive(Clone, Debug)]
pub enum DispatchBridgeRefusal {
    /// `link_dispatch` did not produce a linked table: ambiguous, refused,
    /// incomplete, or an open generalization closure. Boxed: `LinkCheckOutcome`
    /// is far larger than the other variants, and this refusal is returned by
    /// value from every fallible step below.
    Unlinked(Box<LinkCheckOutcome>),
    /// `clauses` has no entry for this operation under the named field.
    /// `operation` is boxed: [`DeclarationKey`] itself is larger than the rest
    /// of this refusal put together.
    MissingClauseData {
        /// The operation missing an entry.
        operation: Box<DeclarationKey>,
        /// The field that was missing it.
        field: MissingClauseField,
    },
    /// The effective view has no top-level declaration for a linked table's
    /// subtype or a declared supertype, so it has no [`EffectiveId`]. A
    /// distinct variant from [`Self::MissingClauseData`]: the key missing an
    /// entry here is a *subtype*, not an operation, so it earns its own field
    /// name instead of overloading `operation`.
    MissingObjectKey {
        /// The subtype missing an entry.
        subtype: Box<DeclarationKey>,
    },
    /// Two object-type records of the view's domain package map to one
    /// [`EffectiveId`] ([`object_type_supertypes`]'s re-key is not
    /// injective), so neither record's supertypes can stand for the type.
    /// Keys boxed as in [`Self::MissingObjectKey`].
    DuplicateObjectKey {
        /// The shared effective identity.
        identity: EffectiveId,
        /// The first record's key, in record order.
        first: Box<DeclarationKey>,
        /// The later record's key.
        second: Box<DeclarationKey>,
    },
    /// The effective-precondition ancestor walk followed more `redefines`
    /// edges than the caller's `family_steps` ceiling
    /// ([`crate::model::accounting::ModelNormalizationLimits::family_steps`]),
    /// built from [`ModelRefusalCause::FamilySteps`] exactly as
    /// `crate::model::dispatch::build_family`'s own refusal is, rather than a
    /// bridge-only cause. Boxed: `ModelRefusal` is far larger than the other
    /// variants.
    FamilyStepsExceeded(Box<ModelRefusal>),
    /// A linked candidate reachable as this dispatch's own target has no
    /// declared result, or a non-empty effect set (#174): FR-151
    /// (`filament.model.dispatch.single/v1`) admits only a query -- "whose
    /// result is present and whose effect set is empty" -- as a dispatch
    /// target. This is a valid declaration typed wrong for its role, not a
    /// malformed one, so it is [`Code::IllTyped`] /
    /// [`ModelRefusalCause::OperatorIneligible`], the same pairing
    /// `crate::model::population::all_instances` already uses for a binding
    /// ineligible for the operator applied to it, rather than a bridge-only
    /// cause. Boxed: `ModelRefusal` is far larger than the other variants.
    NotAQuery(Box<ModelRefusal>),
    /// A candidate reached from `root.key` or `table.entries()` names no
    /// declared operation member in the view's `domain_package.records`.
    /// `link_dispatch` reads the view's own index over the same records, so
    /// this should not arise from a table it linked; kept as a typed refusal
    /// rather than an `.expect()` so a malformed `root` supplied directly to
    /// this bridge (bypassing `link_dispatch`'s own lookups) is
    /// reported, not panicked, exactly as `crate::model::dispatch::link_dispatch`
    /// itself reports every other missing-candidate lookup. Boxed:
    /// `ModelRefusal` is far larger than the other variants.
    UnknownCandidate(Box<ModelRefusal>),
    /// The stage bounds stopped the bridge: cancellation, a value limit or
    /// storage.
    Stopped(filament_exact::Stop),
}

fn missing(operation: &DeclarationKey, field: MissingClauseField) -> DispatchBridgeRefusal {
    DispatchBridgeRefusal::MissingClauseData {
        operation: Box::new(operation.clone()),
        field,
    }
}

fn family_steps_exceeded(refusal: ModelRefusal) -> DispatchBridgeRefusal {
    DispatchBridgeRefusal::FamilyStepsExceeded(Box::new(refusal))
}

/// `operation` is a linked dispatch target with no declared result, or a
/// non-empty effect set (#174, see [`DispatchBridgeRefusal::NotAQuery`]'s
/// own doc for the cause choice).
fn not_a_query(operation: &DeclarationKey) -> DispatchBridgeRefusal {
    DispatchBridgeRefusal::NotAQuery(Box::new(ModelRefusal {
        code: Code::IllTyped,
        cause: ModelRefusalCause::OperatorIneligible,
        detail: format!(
            "{} is a dispatch target but is not a query: FR-151 \
             (filament.model.dispatch.single/v1) admits only an operation \
             whose result is present and whose effect set is empty",
            operation.node
        ),
    }))
}

/// `candidate` is reached from `root.key`/`table.entries()` but names no
/// declared operation member (see [`DispatchBridgeRefusal::UnknownCandidate`]'s
/// own doc for why this is typed rather than an `.expect()`).
fn unknown_candidate(candidate: &DeclarationKey) -> DispatchBridgeRefusal {
    DispatchBridgeRefusal::UnknownCandidate(Box::new(ModelRefusal {
        code: Code::DanglingReference,
        cause: ModelRefusalCause::UnknownCandidate {
            candidate: candidate.clone(),
        },
        detail: format!("{} is not a declared operation member", candidate.node),
    }))
}

fn require_expression(
    map: &BTreeMap<DeclarationKey, Expression>,
    operation: &DeclarationKey,
    field: MissingClauseField,
) -> Result<Expression, DispatchBridgeRefusal> {
    map.get(operation)
        .cloned()
        .ok_or_else(|| missing(operation, field))
}

/// The `TypeForm` every synthesized `FunctionDeclaration` this module builds
/// carries in place of a declared type. `check` never resolves it:
/// `checked_dispatch_operation`'s `PackageDeclarations::resolved_signatures`
/// entry for the same index supplies the resolved signature
/// `OperationClauses` gave, and identity is minted over that resolved
/// signature. A synthesized clause is not parsed source, so layer 3 does not
/// render its resolved types back into syntax to parse them again.
fn opaque_type_form() -> fsl_forms::TypeForm {
    fsl_forms::TypeForm::name(
        "check::checked_dispatch synthesized (never resolved; see resolved_signatures)",
        fsl_foundation::Span { start: 0, end: 0 },
    )
}

/// [`opaque_type_form`] for every one of `parameters`, keeping each
/// parameter's own declared name (`bind_parameters`/`Definedness::new` still
/// need the right arity and names; only the type is opaque).
fn opaque_parameters(parameters: &[(String, ValueType)]) -> Vec<(String, fsl_forms::TypeForm)> {
    parameters
        .iter()
        .map(|(name, _)| (name.clone(), opaque_type_form()))
        .collect()
}

type SignatureView<'c> = (&'c [(String, ValueType)], &'c ValueType);

fn require_signature<'c>(
    clauses: &'c OperationClauses,
    operation: &DeclarationKey,
) -> Result<SignatureView<'c>, DispatchBridgeRefusal> {
    let parameters = clauses
        .parameters
        .get(operation)
        .ok_or_else(|| missing(operation, MissingClauseField::Parameters))?;
    let result = clauses
        .result
        .get(operation)
        .ok_or_else(|| missing(operation, MissingClauseField::Result))?;
    Ok((parameters, result))
}

/// A copy of `parameters` under the stage bounds.
pub(crate) fn copy_parameters(
    parameters: &[(String, ValueType)],
    exact: super::exact_ops::Exact<'_>,
) -> Result<Vec<(String, ValueType)>, filament_exact::Stop> {
    parameters
        .iter()
        .map(|(name, value_type)| {
            Ok((
                name.clone(),
                value_type.checked_copy(exact.bounds(), exact.storage())?,
            ))
        })
        .collect()
}

/// A copy of `value_type` under the stage bounds; a stop refuses as itself.
fn copy_type(
    value_type: &ValueType,
    exact: super::exact_ops::Exact<'_>,
) -> Result<ValueType, DispatchBridgeRefusal> {
    value_type
        .checked_copy(exact.bounds(), exact.storage())
        .map_err(DispatchBridgeRefusal::Stopped)
}

/// FR-094, FR-576: the body clause function of `operation` and its resolved
/// signature, built one way for a dispatch candidate and for an operation
/// with a body that no dispatched call reaches, so the function, and the node
/// the emitter builds from it, is equal whether or not a call reaches it.
pub(crate) fn body_function(
    operation: &DeclarationKey,
    clauses: &OperationClauses,
    exact: super::exact_ops::Exact<'_>,
) -> Result<(FunctionDeclaration, super::check::ResolvedSignature), DispatchBridgeRefusal> {
    let (parameters, result) = require_signature(clauses, operation)?;
    let function = body_clause(operation, clauses, parameters)?;
    Ok((
        function,
        (copy_parameters(parameters, exact).map_err(DispatchBridgeRefusal::Stopped)?, copy_type(result, exact)?),
    ))
}

/// The body clause function of `operation` over `parameters`, shared by
/// [`body_function`] and the FR-576-AC-10 refusal of a body whose operation
/// declares no result, which has a function to locate but no signature.
pub(crate) fn body_clause(
    operation: &DeclarationKey,
    clauses: &OperationClauses,
    parameters: &[(String, ValueType)],
) -> Result<FunctionDeclaration, DispatchBridgeRefusal> {
    let body = require_expression(&clauses.own_body, operation, MissingClauseField::OwnBody)?;
    Ok(FunctionDeclaration::clause(
        clauses.function_name(operation, ""),
        opaque_parameters(parameters),
        opaque_type_form(),
        None,
        body,
        DeclaredClauseKind::Body,
    ))
}

/// The FR-151 dispatch-eligible operation [`checked_dispatch_operation`] is
/// asked to check: its own key, and whether the generalization closure is
/// known closed. Grouped into one value to keep that function's own
/// argument count small.
pub struct DispatchRoot {
    /// The root operation's own original producer key.
    pub key: DeclarationKey,
    /// Whether the generalization closure relevant to this operation is
    /// known closed.
    pub closure: GeneralizationClosure,
}

/// Every declared object type's own `supertypes` (H1, #204 round 1),
/// translated from the records of `view`'s own domain package
/// ([`EffectiveView::domain_package`]) from [`DeclarationKey`]s into
/// their [`EffectiveId`]s through `view`'s [`EffectiveView::type_identities`] --
/// the exact shape [`filament_semantic_value::declaration::ObjectTypeDeclaration::with_supertypes`]
/// needs (ADR-013 O-05).
///
/// The re-key must be injective: two object-type records that map to one
/// [`EffectiveId`] refuse [`DispatchBridgeRefusal::DuplicateObjectKey`]
/// rather than letting the later record's edges replace the earlier's.
pub fn object_type_supertypes(
    view: &EffectiveView,
) -> Result<BTreeMap<EffectiveId, Vec<EffectiveId>>, DispatchBridgeRefusal> {
    rekey_object_types(view.domain_package(), view.type_identities())
}

/// [`object_type_supertypes`] over its two inputs. Normalization refuses
/// two records under one key, so a real view's map is injective; the
/// refusal guards the re-key itself.
fn rekey_object_types(
    domain_package: &DomainPackage,
    type_identities: &BTreeMap<DeclarationKey, EffectiveId>,
) -> Result<BTreeMap<EffectiveId, Vec<EffectiveId>>, DispatchBridgeRefusal> {
    let mut supertypes: BTreeMap<EffectiveId, Vec<EffectiveId>> = BTreeMap::new();
    let mut keyed_by: BTreeMap<EffectiveId, &DeclarationKey> = BTreeMap::new();
    for record in &domain_package.records {
        if let DomainPackageRecord::ObjectType(object_type) = record {
            let subtype_key = type_identities
                .get(&object_type.key)
                .cloned()
                .ok_or_else(|| DispatchBridgeRefusal::MissingObjectKey {
                    subtype: Box::new(object_type.key.clone()),
                })?;
            let mut mapped = Vec::with_capacity(object_type.supertypes.len());
            for supertype in &object_type.supertypes {
                let supertype_key = type_identities.get(supertype).cloned().ok_or_else(|| {
                    DispatchBridgeRefusal::MissingObjectKey {
                        subtype: Box::new(supertype.clone()),
                    }
                })?;
                mapped.push(supertype_key);
            }
            if let Some(first) = keyed_by.insert(subtype_key.clone(), &object_type.key) {
                return Err(DispatchBridgeRefusal::DuplicateObjectKey {
                    identity: subtype_key,
                    first: Box::new(first.clone()),
                    second: Box::new(object_type.key.clone()),
                });
            }
            supertypes.insert(subtype_key, mapped);
        }
    }
    Ok(supertypes)
}

/// `domain_package.records`'s own first-appearance index of every declared
/// operation, keyed by its [`DeclarationKey`] (`domain_package.rs`: `records`
/// is "in the producer's declared order"). [`DeclarationKey`]'s own `Ord` sorts by
/// `package, node`, unrelated to source order, so this — not a
/// `BTreeSet<DeclarationKey>` iteration — is FR-151's "source declaration
/// order" for the D08 call-graph edge listing.
fn declaration_order(domain_package: &DomainPackage) -> BTreeMap<DeclarationKey, usize> {
    let mut order = BTreeMap::new();
    for (index, record) in domain_package.records.iter().enumerate() {
        if let DomainPackageRecord::OperationMember(operation) = record {
            order.entry(operation.key.clone()).or_insert(index);
        }
    }
    order
}

/// `candidate` together with every operation reaching it by any chain of
/// members' own inline `redefines` property (`model-complete.md`:162): the
/// full static FR-146 reachability set [`ancestor_closure`] needs for
/// [`DispatchCandidate::precondition_clauses`]. Bounded breadth-first walk
/// over an explicit queue, never native recursion. Each `redefines` edge the
/// walk follows is charged to `steps`, the link's one shared `family_steps`
/// count, before it is followed, so a refusal replaces silently truncating
/// the closure.
fn ancestor_closure(
    redefinition_parents: &BTreeMap<DeclarationKey, DeclarationKey>,
    candidate: &DeclarationKey,
    steps: &mut FamilySteps<'_>,
) -> Result<BTreeSet<DeclarationKey>, DispatchBridgeRefusal> {
    let mut closure = BTreeSet::new();
    let mut pending: VecDeque<DeclarationKey> = VecDeque::from([candidate.clone()]);
    while let Some(current) = pending.pop_front() {
        if !closure.insert(current.clone()) {
            continue;
        }
        if let Some(parent) = redefinition_parents.get(&current) {
            steps.charge(&current).map_err(family_steps_exceeded)?;
            pending.push_back(parent.clone());
        }
    }
    Ok(closure)
}

/// The runtime effective-precondition terms of `candidate`, in `candidate`'s
/// own parameter names: `None` where the effective precondition is
/// unconditionally `true` (its own clause is absent, or absorption through
/// any ancestor makes it so); `Some(terms)` where every term is a real,
/// non-absent clause still contributing — `terms[0]` is always `candidate`'s
/// own clause, and every later element is an ancestor's contributing clause,
/// substituted from that ancestor's parameter names into `candidate`'s own —
/// the receiver is `parameters[0]`, substituted the same way as every other
/// parameter. Memoized per candidate, since a diamond of redefinitions can
/// reach the same ancestor from several paths.
///
/// Iterative, never native recursion, so a caller-raised `max_steps` cannot
/// overflow the host stack: the `redefines` chain above `candidate` is first
/// collected up to the first memoized, clause-less or parentless ancestor,
/// then folded back down. Each `redefines` edge the walk follows is charged
/// to `steps`, the link's one shared `family_steps` count, before it is
/// followed; a memoized hit follows none and consumes none of the budget. A
/// `redefines` cycle is an unbounded chain, so it refuses with the same
/// cause whatever the ceiling is, rather than looping.
fn effective_terms(
    candidate: &DeclarationKey,
    clauses: &OperationClauses,
    redefinition_parents: &BTreeMap<DeclarationKey, DeclarationKey>,
    memo: &mut BTreeMap<DeclarationKey, Option<Vec<Expression>>>,
    steps: &mut FamilySteps<'_>,
) -> Result<Option<Vec<Expression>>, DispatchBridgeRefusal> {
    // `chain[0]` is `candidate`; `chain[i + 1]` is `chain[i]`'s redefinition
    // parent. Every element declares its own precondition and a signature.
    let mut chain: Vec<DeclarationKey> = Vec::new();
    let mut on_chain: BTreeSet<DeclarationKey> = BTreeSet::new();
    let mut current = candidate.clone();
    // What the last chain element's parent contributes: `None` for "no
    // parent", `Some(result)` for a parent whose own effective terms are
    // `result`.
    let parent_result: Option<Option<Vec<Expression>>> = loop {
        if let Some(cached) = memo.get(&current) {
            if chain.is_empty() {
                return Ok(cached.clone());
            }
            break Some(cached.clone());
        }
        if !on_chain.insert(current.clone()) {
            return Err(family_steps_exceeded(steps.exceeded()));
        }
        if !clauses.own_precondition.contains_key(&current) {
            memo.insert(current.clone(), None);
            if chain.is_empty() {
                return Ok(None);
            }
            break Some(None);
        }
        require_signature(clauses, &current)?;
        chain.push(current.clone());
        let Some(parent) = redefinition_parents.get(&current) else {
            break None;
        };
        steps.charge(&current).map_err(family_steps_exceeded)?;
        current = parent.clone();
    };

    let mut below = parent_result;
    for member in chain.iter().rev() {
        let own = require_expression(
            &clauses.own_precondition,
            member,
            MissingClauseField::OwnPrecondition,
        )?;
        let terms =
            match below {
                None => Some(vec![own]),
                Some(None) => None,
                Some(Some(parent_terms)) => {
                    let parent = redefinition_parents
                        .get(member)
                        .ok_or_else(|| missing(member, MissingClauseField::OwnPrecondition))?;
                    let (member_parameters, _) = require_signature(clauses, member)?;
                    let (parent_parameters, _) = require_signature(clauses, parent)?;
                    let mut terms = vec![own];
                    terms.extend(parent_terms.iter().map(|term| {
                        rename_parameters(term, parent_parameters, member_parameters)
                    }));
                    Some(terms)
                }
            };
        memo.insert(member.clone(), terms.clone());
        below = Some(terms);
    }
    // `chain` is never empty here: each exit above with an empty chain
    // returns early, so `below` holds the candidate's own terms.
    Ok(below.flatten())
}

/// `expression` with every name bound positionally in `from` rewritten to
/// its counterpart in `to`, leaving every shadowed occurrence (a `let`,
/// query or accumulate/count/sum binder reusing a `from` name) untouched.
/// Capture-avoiding: a binder whose own name coincides with a `to` name is
/// itself alpha-renamed to a fresh name before its scope is entered, so a
/// name introduced by the rename never falls under a binder that merely
/// happens to share that spelling in the source expression (`let b = 5 in
/// a = a`, renamed `a -> b`, must not become `let b = 5 in b = b`).
/// Short-circuits to a plain clone when every name already matches.
fn rename_parameters(
    expression: &Expression,
    from: &[(String, ValueType)],
    to: &[(String, ValueType)],
) -> Expression {
    let rename: BTreeMap<String, String> = from
        .iter()
        .zip(to)
        .filter(|((from_name, _), (to_name, _))| from_name != to_name)
        .map(|((from_name, _), (to_name, _))| (from_name.clone(), to_name.clone()))
        .collect();
    if rename.is_empty() {
        return expression.clone();
    }
    substitute_names(expression, &rename)
}

/// `expression` with every free name in `rename`'s keys spelled as its value,
/// under [`rename_parameters`]' capture-avoiding rule. A plain clone when
/// `rename` is empty.
pub(super) fn rename_names(
    expression: &Expression,
    rename: &BTreeMap<String, String>,
) -> Expression {
    if rename.is_empty() {
        return expression.clone();
    }
    substitute_names(expression, rename)
}

/// The spelling [`Scope::bind`] gives the `suffix`-th alpha-name of a binder
/// named `name`.
fn alpha_name(name: &str, suffix: usize) -> String {
    format!("{name}{ALPHA}{suffix}")
}

/// The separator of an alpha-name: `{name}#dispatch-alpha{suffix}`.
const ALPHA: &str = "#dispatch-alpha";

/// `(name, suffix)` when `spelling` is exactly [`alpha_name`]`(name,
/// suffix)`.
fn alpha_parts(spelling: &str) -> Option<(&str, usize)> {
    let (name, digits) = spelling.rsplit_once(ALPHA)?;
    let suffix = digits.parse().ok()?;
    (alpha_name(name, suffix) == spelling).then_some((name, suffix))
}

/// The binders in scope at one point of [`substitute_names`]'s rewrite,
/// indexed by name so that reading a name, binding and unbinding each cost
/// a map lookup however many binders enclose them.
///
/// A binder whose name is one of `to_names` -- a name the rename introduces
/// -- is alpha-renamed to the first `{name}#dispatch-alpha{k}` that neither
/// a `to_names` name nor a binder in scope uses, so a renamed name never
/// falls under it.
struct Scope<'r> {
    /// The names the rename introduces.
    to_names: &'r BTreeSet<String>,
    /// Every binder in scope, innermost last: its source name and the name
    /// the rewritten binder uses.
    binders: Vec<(String, String)>,
    /// For each source name bound in scope, the names its binders use,
    /// innermost last.
    shadows: BTreeMap<String, Vec<String>>,
    /// How many binders in scope use each name.
    in_use: BTreeMap<String, usize>,
    /// For each binder name, a suffix below which every alpha-name of that
    /// binder is occupied, so [`Scope::bind`] starts its search there.
    first_free: BTreeMap<String, usize>,
}

impl<'r> Scope<'r> {
    fn new(to_names: &'r BTreeSet<String>) -> Self {
        Self {
            to_names,
            binders: Vec::new(),
            shadows: BTreeMap::new(),
            in_use: BTreeMap::new(),
            first_free: BTreeMap::new(),
        }
    }

    /// Whether a `to_names` name or a binder in scope uses `spelling`.
    fn occupied(&self, spelling: &str) -> bool {
        self.to_names.contains(spelling) || self.in_use.contains_key(spelling)
    }

    /// `name` as read here: the innermost binder of `name` in scope
    /// shadows `rename`, and reads as the name that binder uses; a name no
    /// binder in scope binds is renamed by `rename`, or kept.
    fn resolve(&self, name: &str, rename: &BTreeMap<String, String>) -> String {
        if let Some(bound) = self.shadows.get(name).and_then(|uses| uses.last()) {
            return bound.clone();
        }
        rename.get(name).cloned().unwrap_or_else(|| name.to_owned())
    }

    /// Bind `name` for the scope about to be entered, returning the name the
    /// rewritten binder uses. [`Scope::unbind`] leaves that scope.
    fn bind(&mut self, name: &str) -> String {
        let used = if self.to_names.contains(name) {
            let mut suffix = self.first_free.get(name).copied().unwrap_or(0);
            let mut fresh = alpha_name(name, suffix);
            while self.occupied(&fresh) {
                suffix += 1;
                fresh = alpha_name(name, suffix);
            }
            self.first_free.insert(name.to_owned(), suffix + 1);
            fresh
        } else {
            name.to_owned()
        };
        self.bind_as(name, &used);
        used
    }

    /// Record `name` bound under the spelling `used`.
    fn bind_as(&mut self, name: &str, used: &str) {
        self.binders.push((name.to_owned(), used.to_owned()));
        self.shadows
            .entry(name.to_owned())
            .or_default()
            .push(used.to_owned());
        *self.in_use.entry(used.to_owned()).or_default() += 1;
    }

    /// Leave the innermost binder's scope. A name it frees that is some
    /// binder's alpha-name lowers that binder's [`Scope::first_free`].
    fn unbind(&mut self) {
        let popped = self.binders.pop();
        debug_assert!(popped.is_some(), "every Unbind follows its own Bind");
        let Some((name, used)) = popped else {
            return;
        };
        if let Some(uses) = self.shadows.get_mut(&name) {
            uses.pop();
            if uses.is_empty() {
                self.shadows.remove(&name);
            }
        }
        match self.in_use.get_mut(&used) {
            Some(count) if *count > 1 => *count -= 1,
            _ => {
                self.in_use.remove(&used);
                if !self.to_names.contains(&used) {
                    if let Some((binder, suffix)) = alpha_parts(&used) {
                        if let Some(first) = self.first_free.get_mut(binder) {
                            *first = (*first).min(suffix);
                        }
                    }
                }
            }
        }
    }
}

/// One step of [`substitute_names`]'s walk.
#[derive(Clone, Copy)]
enum Rewrite {
    /// Read the node: resolve a name in scope, and name the steps of its
    /// operands and binders.
    Node(ExprId),
    /// Bind the `slot`th binder of the node ([`ExprNode::binders`]) for the scope
    /// about to be entered ([`Scope::bind`]).
    Bind(ExprId, usize),
    /// Leave the innermost binder's scope.
    Unbind,
}

/// [`substitute_names`]'s walk, on the walker toolkit: every name is read in
/// the scope of the binders around it, and every binder is bound before its
/// scope is entered and unbound after it. It records the rewritten spelling
/// of each name and binder by node; nothing is rebuilt during the walk.
struct Renaming<'t, 'r, 's> {
    tree: &'t Expression,
    rename: &'r BTreeMap<String, String>,
    scope: Scope<'s>,
    /// The rewritten spelling of each `Name` node, by node index.
    names: Vec<Option<String>>,
    /// The rewritten spelling of each binder, by node index and binder
    /// slot.
    binders: Vec<Vec<String>>,
    #[cfg(test)]
    gauge: crate::stack_peak::Gauge,
}

impl filament_walk::Walk for Renaming<'_, '_, '_> {
    type Node = Rewrite;
    type Frame = ();
    type Stop = std::convert::Infallible;

    /// Operands are read in source order; a binder form's operands before
    /// its body are read outside its binders.
    fn enter(
        &mut self,
        step: Rewrite,
        children: &mut filament_walk::Children<'_, Rewrite>,
    ) -> ControlFlow<std::convert::Infallible> {
        let mut named = Vec::new();
        self.step(step, &mut named);
        #[cfg(test)]
        self.gauge.enter(named.len());
        children.extend(named);
        ControlFlow::Continue(())
    }

    fn exit(&mut self, (): ()) -> ControlFlow<std::convert::Infallible> {
        #[cfg(test)]
        self.gauge.exit();
        ControlFlow::Continue(())
    }
}

impl Renaming<'_, '_, '_> {
    /// Take one step of the rename, naming the steps under it in `children`.
    fn step(&mut self, step: Rewrite, children: &mut Vec<Rewrite>) {
        match step {
            Rewrite::Node(id) => {
                let Some(node) = self.tree.get(id) else {
                    return;
                };
                match node.node() {
                    ExprNode::Case(case) => {
                        children.push(Rewrite::Node(case.scrutinee));
                        // `ExprNode::binders` numbers every arm's binders in
                        // arm order, so an arm's binders start after the
                        // earlier arms'.
                        let mut first = 0;
                        for arm in &case.arms {
                            let next = first + arm.binders.len();
                            children.extend((first..next).map(|slot| Rewrite::Bind(id, slot)));
                            children.push(Rewrite::Node(arm.body));
                            children.extend(arm.binders.iter().map(|_| Rewrite::Unbind));
                            first = next;
                        }
                    }
                    ExprNode::Name(name) => {
                        if let Some(slot) = self.names.get_mut(id.index()) {
                            *slot = Some(self.scope.resolve(&name.name, self.rename));
                        }
                    }
                    ExprNode::Let { value, body, .. } => {
                        scoped(children, id, &[*value], 1, *body);
                    }
                    ExprNode::Query { source, body, .. }
                    | ExprNode::Count {
                        source,
                        predicate: body,
                        ..
                    }
                    | ExprNode::Sum {
                        source,
                        summand: body,
                        ..
                    } => scoped(children, id, &[*source], 1, *body),
                    ExprNode::Accumulate {
                        source,
                        step,
                        identity,
                        ..
                    } => {
                        let mut outer = vec![*source];
                        outer.extend(*identity);
                        scoped(children, id, &outer, 2, *step);
                    }
                    // The condition and the body both read the binder.
                    ExprNode::Population {
                        condition, body, ..
                    } => {
                        children.push(Rewrite::Bind(id, 0));
                        children.extend(
                            condition
                                .iter()
                                .chain(body.iter())
                                .copied()
                                .map(Rewrite::Node),
                        );
                        children.push(Rewrite::Unbind);
                    }
                    ExprNode::Seq {
                        low, high, body, ..
                    } => scoped(children, id, &[*low, *high], 1, *body),
                    other => children.extend(other.children().into_iter().map(Rewrite::Node)),
                }
            }
            Rewrite::Bind(id, slot) => {
                let source = self
                    .tree
                    .get(id)
                    .and_then(|node| node.node().binders().get(slot).copied());
                if let (Some(source), Some(used)) = (source, self.binders.get_mut(id.index())) {
                    used.push(self.scope.bind(source));
                }
            }
            Rewrite::Unbind => self.scope.unbind(),
        }
    }
}

/// Name a binder form's steps, in order: `outer` outside its binders, then
/// each of its `binders` bound, then `body` under them, then each binder
/// unbound.
fn scoped(
    children: &mut Vec<Rewrite>,
    node: ExprId,
    outer: &[ExprId],
    binders: usize,
    body: ExprId,
) {
    children.extend(outer.iter().copied().map(Rewrite::Node));
    children.extend((0..binders).map(|slot| Rewrite::Bind(node, slot)));
    children.push(Rewrite::Node(body));
    children.extend((0..binders).map(|_| Rewrite::Unbind));
}

/// The rewrite [`rename_parameters`] applies: every [`ExprNode::Name`] is
/// read in the scope of the binders around it ([`Scope::resolve`]), and
/// every binder is bound with [`Scope::bind`] before its scope is entered
/// and unbound after it.
///
/// The scope walk runs on the walker toolkit's explicit stack and the
/// rewritten tree is copied node by node in arena order, so neither grows
/// the native stack with the clause's depth. Operands are rewritten in
/// source order, and a binder form's operands before its body are read
/// outside its binders.
fn substitute_names(expression: &Expression, rename: &BTreeMap<String, String>) -> Expression {
    let to_names: BTreeSet<String> = rename.values().cloned().collect();
    let mut renaming = Renaming {
        tree: expression,
        rename,
        scope: Scope::new(&to_names),
        names: vec![None; expression.len()],
        binders: vec![Vec::new(); expression.len()],
        #[cfg(test)]
        gauge: crate::stack_peak::Gauge::new("rename"),
    };
    let ControlFlow::Continue(()) =
        filament_walk::walk(&mut renaming, Rewrite::Node(expression.root_id()));
    let Renaming { names, binders, .. } = renaming;
    expression.respell_names(|id, spellings| {
        let index = id.index();
        if let (Some(name), Some(Some(renamed))) = (spellings.reference, names.get(index)) {
            name.set_spelling(renamed.clone());
        }
        let used = binders.get(index).into_iter().flatten();
        for (binder, renamed) in spellings.binders.into_iter().zip(used) {
            binder.clone_from(renamed);
        }
    })
}

/// Types every linked candidate's effective precondition and body for one
/// FR-151 dispatch-eligible operation, and assembles the checked-layer
/// [`DispatchTable`] the evaluator needs. See the module docs for this
/// bridge's exact scope. `source` is the checked package's
/// [`PackageDeclarations::source`], the source unit's `RawSourceRef`, and
/// `package_name` its manifest's top-level name. Each synthesized
/// clause function is keyed with its own `ModelOwner` instead (FR-094): the
/// authoring operation member for an authored precondition, the candidate
/// for an effective precondition and a body. The returned package admits
/// `view`'s own domain package with `view` ([`AdmittedModel::from_view`]),
/// whose selection those owners name. The package is read from the view,
/// so it always corresponds to the view. `types` is the unit's assembled
/// environment, which the returned package carries as its own.
#[allow(
    clippy::too_many_arguments,
    reason = "each argument is a distinct input the caller owns"
)]
pub fn checked_dispatch_operation(
    view: &EffectiveView,
    types: TypeEnvironment,
    root: &DispatchRoot,
    clauses: &OperationClauses,
    source: fsl_foundation::source::provenance::RawSourceRef,
    package_name: String,
    meter: &mut NormalizationMeter,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<PackageDeclarations, DispatchBridgeRefusal> {
    let mut declarations = checked_dispatch_core(
        view,
        root,
        clauses,
        source,
        package_name,
        meter,
        identity,
        super::exact_ops::Exact::new(bounds, storage),
    )?;
    declarations.types = types;
    Ok(declarations)
}

/// [`checked_dispatch_operation`] without an environment: the returned
/// package's `types` is empty, for a caller that already holds the unit's
/// environment and merges only the linked family.
#[allow(
    clippy::too_many_arguments,
    reason = "each argument is a distinct input the caller owns"
)]
pub(crate) fn checked_dispatch_core(
    view: &EffectiveView,
    root: &DispatchRoot,
    clauses: &OperationClauses,
    source: fsl_foundation::source::provenance::RawSourceRef,
    package_name: String,
    meter: &mut NormalizationMeter,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    exact: super::exact_ops::Exact<'_>,
) -> Result<PackageDeclarations, DispatchBridgeRefusal> {
    let mut steps = FamilySteps::new(&root.key, meter.limits().family_steps);
    let domain_package = view.domain_package();
    let model = AdmittedModel::from_view(view, exact.bounds(), exact.storage())
        .map_err(DispatchBridgeRefusal::Stopped)?;
    let outcome = link_dispatch_counted(view, &root.key, root.closure, meter, &mut steps);
    let type_identities = view.type_identities();
    let table = match outcome {
        LinkCheckOutcome::Completed(DispatchLinkOutcome::Linked(table)) => table,
        other => return Err(DispatchBridgeRefusal::Unlinked(Box::new(other))),
    };

    let mut redefinitions: BTreeMap<DeclarationKey, DeclarationKey> = BTreeMap::new();
    let mut operation_records: BTreeMap<DeclarationKey, &OperationMemberRecord> = BTreeMap::new();
    for record in &domain_package.records {
        if let DomainPackageRecord::OperationMember(operation) = record {
            operation_records.insert(operation.key.clone(), operation);
            if let Some(redefined) = &operation.redefines {
                redefinitions.insert(operation.key.clone(), redefined.clone());
            }
        }
    }
    let order = declaration_order(domain_package);
    let by_order = |key: &DeclarationKey| order.get(key).copied().unwrap_or(usize::MAX);

    let mut distinct: BTreeSet<DeclarationKey> = BTreeSet::new();
    for (_, candidate) in table.entries() {
        distinct.insert(candidate.clone());
    }
    let mut ordered_candidates: Vec<DeclarationKey> = distinct.iter().cloned().collect();
    ordered_candidates.sort_by_key(|candidate| (by_order(candidate), candidate.clone()));

    // FR-151 (`filament.model.dispatch.single/v1`): "Only query operations,
    // whose result is present and whose effect set is empty, may be
    // called" (#174). `root.key` is checked first, even when it declares no
    // body and so is never itself a `table.entries()` candidate: FR-151's
    // query-only restriction binds the operation a dispatch call resolves
    // to by member name, not only the operations that happened to end up
    // runtime-eligible under it. Every distinct linked candidate follows,
    // since any of them can be "the operation actually dispatched" at
    // runtime for some conforming subtype; FR-151's own conformance
    // variance already forces every redefiner's result presence and effect
    // frame to agree with what it redefines wherever that checking runs,
    // but nothing in `src/`'s own build pipeline runs it before this
    // bridge, so this is the one real gate today. Checked in plain
    // `DeclarationKey` order (`distinct`'s own `BTreeSet` order), not
    // `ordered_candidates`' record order, so a refusal with more than one
    // disqualified candidate is deterministic regardless of
    // `domain_package.records`' declaration order; `ordered_candidates`
    // itself is left untouched since `functions` below still needs its
    // record order for FR-151 D08's declaration-order call-graph edges.
    let mut query_checked: BTreeSet<DeclarationKey> = BTreeSet::new();
    let mut query_check_order: Vec<DeclarationKey> = Vec::with_capacity(distinct.len() + 1);
    if query_checked.insert(root.key.clone()) {
        query_check_order.push(root.key.clone());
    }
    for candidate in &distinct {
        if query_checked.insert(candidate.clone()) {
            query_check_order.push(candidate.clone());
        }
    }
    for candidate in &query_check_order {
        let record = operation_records
            .get(candidate)
            .ok_or_else(|| unknown_candidate(candidate))?;
        let is_query = record.result.is_some() && record.effect.is_empty();
        if !is_query {
            return Err(not_a_query(candidate));
        }
    }

    // Every member (candidate or redefinition ancestor) whose own
    // precondition clause some candidate's static FR-146 call-graph ancestry
    // reaches, regardless of runtime short-circuiting (TC-196 D08).
    let mut closures: BTreeMap<DeclarationKey, BTreeSet<DeclarationKey>> = BTreeMap::new();
    let mut every_member: BTreeSet<DeclarationKey> = BTreeSet::new();
    for candidate in &ordered_candidates {
        let closure = ancestor_closure(&redefinitions, candidate, &mut steps)?;
        every_member.extend(closure.iter().cloned());
        closures.insert(candidate.clone(), closure);
    }
    let mut authored: Vec<DeclarationKey> = every_member
        .into_iter()
        .filter(|member| clauses.own_precondition.contains_key(member))
        .collect();
    authored.sort_by_key(|member| (by_order(member), member.clone()));

    // One shared checked function per authored clause, in source declaration
    // order, built before any candidate body or combinator.
    let mut functions: Vec<FunctionDeclaration> = Vec::new();
    // Every synthesized `FunctionDeclaration` pushed below carries
    // `opaque_type_form`; this records its resolved signature by index into
    // `functions`.
    let mut resolved_signatures = super::check::ResolvedSignatures::default();
    // FR-094: each synthesized clause function's owner and clause kind.
    let mut model_clauses: BTreeMap<usize, ModelClause> = BTreeMap::new();
    let mut authored_index: BTreeMap<DeclarationKey, usize> = BTreeMap::new();
    for member in &authored {
        let (parameters, _) = require_signature(clauses, member)?;
        let body = require_expression(
            &clauses.own_precondition,
            member,
            MissingClauseField::OwnPrecondition,
        )?;
        let index = functions.len();
        let declared_parameters = opaque_parameters(parameters);
        resolved_signatures.insert(
            index,
            (copy_parameters(parameters, exact).map_err(DispatchBridgeRefusal::Stopped)?, ValueType::Boolean),
        );
        model_clauses.insert(
            index,
            ModelClause {
                declaration: member.clone(),
                kind: DeclaredClauseKind::Precondition,
                source_declaration: clauses
                    .source_precondition_declarations
                    .get(member)
                    .cloned(),
            },
        );
        functions.push(FunctionDeclaration::clause(
            clauses.function_name(member, ".precondition"),
            declared_parameters,
            opaque_type_form(),
            None,
            body,
            DeclaredClauseKind::Precondition,
        ));
        authored_index.insert(member.clone(), index);
    }

    let mut memo: BTreeMap<DeclarationKey, Option<Vec<Expression>>> = BTreeMap::new();
    let mut body_index: BTreeMap<DeclarationKey, usize> = BTreeMap::new();
    let mut precondition_index: BTreeMap<DeclarationKey, usize> = BTreeMap::new();
    let mut precondition_clauses_index: BTreeMap<DeclarationKey, Vec<usize>> = BTreeMap::new();

    for candidate in &ordered_candidates {
        let (parameters, _) = require_signature(clauses, candidate)?;

        let terms = effective_terms(candidate, clauses, &redefinitions, &mut memo, &mut steps)?;
        if let Some(terms) = terms {
            // A source model's effective precondition is its own clause function,
            // named `[<type>, <operation>, "effective_precondition"]` (FSpec
            // FR-322 "Clause functions" item 5), even where one term contributes.
            let source_effective = clauses
                .source_effective_precondition_declarations
                .contains_key(candidate);
            let precondition_function = if terms.len() == 1 && !source_effective {
                // The candidate's own clause is the only contributing term:
                // reuse the shared authored function directly, no combinator.
                *authored_index
                    .get(candidate)
                    .ok_or_else(|| missing(candidate, MissingClauseField::OwnPrecondition))?
            } else {
                let combined = terms
                    .into_iter()
                    .reduce(|left, right| Expression::binary(BinaryOperator::Or, left, right))
                    .ok_or_else(|| missing(candidate, MissingClauseField::OwnPrecondition))?;
                let index = functions.len();
                let declared_parameters = opaque_parameters(parameters);
                resolved_signatures.insert(
                    index,
                    (copy_parameters(parameters, exact).map_err(DispatchBridgeRefusal::Stopped)?, ValueType::Boolean),
                );
                model_clauses.insert(
                    index,
                    ModelClause {
                        declaration: candidate.clone(),
                        kind: DeclaredClauseKind::Precondition,
                        source_declaration: clauses
                            .source_effective_precondition_declarations
                            .get(candidate)
                            .cloned(),
                    },
                );
                functions.push(FunctionDeclaration::clause(
                    clauses.function_name(candidate, ".precondition.effective"),
                    declared_parameters,
                    opaque_type_form(),
                    None,
                    combined,
                    DeclaredClauseKind::Precondition,
                ));
                index
            };
            precondition_index.insert(candidate.clone(), precondition_function);
        }

        let closure = closures
            .get(candidate)
            .cloned()
            .unwrap_or_else(|| BTreeSet::from([candidate.clone()]));
        let mut clause_functions: Vec<usize> = closure
            .into_iter()
            .filter_map(|member| authored_index.get(&member).copied())
            .collect();
        clause_functions.sort_unstable();
        clause_functions.dedup();
        precondition_clauses_index.insert(candidate.clone(), clause_functions);

        let (function, signature) = body_function(candidate, clauses, exact)?;
        let index = functions.len();
        resolved_signatures.insert(index, signature);
        model_clauses.insert(
            index,
            ModelClause {
                declaration: candidate.clone(),
                kind: DeclaredClauseKind::Body,
                source_declaration: clauses.source_body_declarations.get(candidate).cloned(),
            },
        );
        functions.push(function);
        body_index.insert(candidate.clone(), index);
    }

    let mut entries = Vec::with_capacity(table.entries().len());
    // Every subtype's own [`EffectiveId`] that `table.entries()` links
    // *to `root.key` itself*, in the table's own subtype-enumeration order
    // (ascending effective identity), deduplicated (#176: `link_dispatch`
    // links one entry per conforming subtype in `view`; the
    // reflexive entry for the operation's own declared owner is one of
    // them, since conformance is `true` for `s == t` -- see
    // `ModelIndex::conforms`). Feeds every exposing static type's own
    // [`DispatchOperation`] entry below, so a call whose receiver's static
    // type is any type this dispatch is exposed through -- the operation's
    // own declared owner or any conforming subtype that exposes it by
    // inheriting it unredefined -- resolves (FR-151,
    // `filament.model.dispatch.single/v1`: "member-name resolves statically to
    // exactly one exposed effective operation... of the receiver's static
    // type `T`"), not only a call through the operation's own declared
    // owner type. A subtype whose own winning candidate is some *other*
    // redefiner is left out here (M5, #204 round 1): that subtype's own
    // effective member resolves to that redefiner, not to `root.key`, so it
    // is exposed by that redefiner's own separate `checked_dispatch_operation`
    // call instead -- exposing it here too would hand `check.rs`'s
    // `dispatch_call` two `DispatchOperation` entries for the same
    // `(receiver_type, member)` pair with different signatures, and which
    // one it found would depend on merge order. `table.entries()` itself
    // still gets a row for every subtype below, redefiner or not: that
    // feeds `checked_table`, which resolves a receiver's *runtime* type
    // regardless of which static type admitted the call.
    let mut exposing_receiver_types: Vec<EffectiveId> = Vec::new();
    let mut exposing_seen: BTreeSet<EffectiveId> = BTreeSet::new();
    for (subtype, candidate) in table.entries() {
        let subtype_key = type_identities.get(subtype).cloned().ok_or_else(|| {
            DispatchBridgeRefusal::MissingObjectKey {
                subtype: Box::new(subtype.clone()),
            }
        })?;
        if candidate == &root.key && exposing_seen.insert(subtype_key.clone()) {
            exposing_receiver_types.push(subtype_key.clone());
        }
        let &body = body_index
            .get(candidate)
            .ok_or_else(|| missing(candidate, MissingClauseField::OwnBody))?;
        let precondition = precondition_index.get(candidate).copied();
        let precondition_clauses = precondition_clauses_index
            .get(candidate)
            .cloned()
            .unwrap_or_default();
        entries.push((
            subtype_key,
            filament_checked::construct::dispatch_candidate(
                body,
                precondition,
                precondition_clauses,
            ),
        ));
    }
    // `distinct.len()` is a real candidate count, never a value near
    // `u64::MAX`; the fallback only avoids a lossy `as` cast and is not a
    // reachable refusal path.
    let candidate_count = u64::try_from(distinct.len()).unwrap_or(u64::MAX);
    let checked_table = filament_checked::construct::dispatch_table(entries, candidate_count);

    let member = clauses
        .member
        .get(&root.key)
        .cloned()
        .ok_or_else(|| missing(&root.key, MissingClauseField::Member))?;
    let (parameters, result) = require_signature(clauses, &root.key)?;
    let (selected_operation_owner, selected_operation) = model
        .operation_anchor_declaration(&root.key)
        .ok_or_else(|| missing(&root.key, MissingClauseField::Member))?;
    // `parameters` is receiver-first (see `OperationClauses::parameters`);
    // the call site's own argument types are everything after it.
    let call_arguments = parameters.get(1..).unwrap_or_default();
    let required_arity = clauses
        .required_arity
        .get(&root.key)
        .copied()
        .unwrap_or(call_arguments.len());
    // One `DispatchOperation` entry per exposing static type (#176), all
    // sharing this same `member`/`parameters`/`result` signature and
    // pointing at the identical `table: 0` -- the receiver's *runtime* type
    // still resolves through `checked_table` as before; only the set of
    // *static* types `check.rs`'s `dispatch_call` admits as a call site's
    // receiver grows from the operation's own declared owner alone to every
    // type this dispatch is exposed through.
    let mut dispatch_operations: Vec<DispatchOperation> = Vec::new();
    for receiver_type in exposing_receiver_types {
        dispatch_operations.push(DispatchOperation {
            receiver_type,
            member: member.clone(),
            parameters: call_arguments
                .iter()
                .map(|(_, value_type)| copy_type(value_type, exact))
                .collect::<Result<_, _>>()?,
            required_arity,
            result: copy_type(result, exact)?,
            selected_operation_owner: selected_operation_owner.clone(),
            selected_operation: selected_operation.clone(),
            table: 0,
        });
    }

    Ok(PackageDeclarations {
        functions,
        dispatch_operations,
        dispatch_tables: vec![checked_table],
        resolved_signatures,
        models: vec![model],
        model_clauses,
        ..PackageDeclarations::new(source, package_name, identity)
    })
}

/// Test fixtures retain the genuine selection admission owner while the
/// existing bridge links its dispatch root on the same operation meter.
#[cfg(any(test, feature = "test-support"))]
#[allow(
    clippy::too_many_arguments,
    reason = "each argument is a distinct input the caller owns"
)]
pub fn checked_dispatch_selected_operation(
    selected: crate::model::intake::SelectedModels,
    types: TypeEnvironment,
    root: &DispatchRoot,
    clauses: &OperationClauses,
    source: fsl_foundation::source::provenance::RawSourceRef,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<PackageDeclarations, DispatchBridgeRefusal> {
    let crate::model::intake::SelectedModelsParts {
        entries,
        versions,
        mut meter,
        rows,
    } = selected.into_parts();
    let Some(ordinal) = entries
        .iter()
        .position(|entry| entry.view.model_selection().identity == root.key.package)
    else {
        return Err(unknown_candidate(&root.key));
    };
    let mut declarations = checked_dispatch_operation(
        &entries[ordinal].view,
        types,
        root,
        clauses,
        source,
        "fixture".to_owned(),
        &mut meter,
        identity,
        bounds,
        storage,
    )?;
    let exact = super::exact_ops::Exact::new(bounds, storage);
    for (position, entry) in entries.iter().enumerate() {
        if position != ordinal {
            let model = AdmittedModel::from_view(&entry.view, exact.bounds(), exact.storage())
                .map_err(DispatchBridgeRefusal::Stopped)?;
            declarations.models.push(model);
        }
    }
    declarations.model_inputs = Some((entries, versions, meter));
    declarations.selected_rows = rows;
    Ok(declarations)
}

#[cfg(all(test, feature = "test-heavy"))]
mod tests {
    use std::collections::BTreeMap;

    use ix_trace_rs::trace;

    use super::{
        ancestor_closure, effective_terms, rekey_object_types, rename_parameters, substitute_names,
        DispatchBridgeRefusal, OperationClauses,
    };
    use crate::model::dispatch::FamilySteps;
    use crate::model::domain_package::{DomainPackage, DomainPackageRecord, ObjectTypeRecord};
    use crate::model::domain_package_fixture::DomainPackageRefFixture as _;
    use filament_checked::key::DeclarationKey;
    use filament_checked::model::domain_package::DomainPackageRef;
    use filament_exact::EffectiveId;

    fn object_type(identity: &str, supertypes: &[&str]) -> DomainPackageRecord {
        DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: DeclarationKey::fixture(identity),
            interface_features: None,
            abstract_type: false,
            supertypes: supertypes
                .iter()
                .map(|general| DeclarationKey::fixture(*general))
                .collect(),
        })
    }

    /// Two object-type records whose keys map to one effective
    /// identity refuse `DuplicateObjectKey`, naming both keys in record
    /// order, rather than the later record's edges replacing the earlier's.
    #[test]
    #[trace("FSpec-TC-196")]
    fn a_non_injective_object_type_rekey_refuses_duplicate_object_key() {
        let package = DomainPackage::new(
            DomainPackageRef::fixture("bundle.qsl57-rekey"),
            vec![
                object_type("model.A", &[]),
                object_type("model.B", &["model.A"]),
                object_type("model.C", &[]),
            ],
        );
        let effective = |index: u8| {
            EffectiveId::new(
                None,
                filament_exact::OriginalDeclarationKey::new("test", format!("Node{index}")),
            )
        };
        let shared = effective(0x0B);
        let a = effective(0x0A);
        let identities: BTreeMap<DeclarationKey, EffectiveId> = [
            (DeclarationKey::fixture("model.A"), a.clone()),
            (DeclarationKey::fixture("model.B"), shared.clone()),
            (DeclarationKey::fixture("model.C"), shared.clone()),
        ]
        .into_iter()
        .collect();
        match rekey_object_types(&package, &identities) {
            Err(DispatchBridgeRefusal::DuplicateObjectKey {
                identity,
                first,
                second,
            }) => {
                assert_eq!(identity, shared);
                assert_eq!(*first, DeclarationKey::fixture("model.B"));
                assert_eq!(*second, DeclarationKey::fixture("model.C"));
            }
            other => panic!("expected DuplicateObjectKey, got {other:?}"),
        }

        let injective: BTreeMap<DeclarationKey, EffectiveId> = [
            (DeclarationKey::fixture("model.A"), a.clone()),
            (DeclarationKey::fixture("model.B"), shared.clone()),
            (DeclarationKey::fixture("model.C"), effective(0x0C)),
        ]
        .into_iter()
        .collect();
        let rekeyed = rekey_object_types(&package, &injective).unwrap();
        assert_eq!(rekeyed.get(&shared), Some(&vec![a.clone()]));
        assert_eq!(rekeyed.len(), 3);
    }
    use crate::model::normalize::ModelRefusalCause;
    use filament_exact::{CollectionKind, Integer, ValueType};
    use filament_semantic_value::absence::AbsenceMode;
    use fsl_forms::{
        Accumulation, BinaryOperator, BinderQuery, DeclaredName, ExprNode, Expression,
        PopulationForm, TypeForm,
    };

    /// A caller-configured `family_steps` ceiling small enough to build a
    /// chain one past it cheaply.
    const FAMILY_STEPS: u64 = 8;

    /// `op[0]` .. `op[edges]`, where `op[i]` redefines `op[i - 1]`: a chain
    /// of exactly `edges` `redefines` edges. Returns the keys and the
    /// child-to-parent map.
    fn chain(
        prefix: &str,
        edges: u64,
    ) -> (
        Vec<DeclarationKey>,
        BTreeMap<DeclarationKey, DeclarationKey>,
    ) {
        let keys: Vec<DeclarationKey> = (0..=edges)
            .map(|index| DeclarationKey::fixture(format!("model.{prefix}.op{index}")))
            .collect();
        let redefinitions = keys
            .windows(2)
            .map(|pair| (pair[1].clone(), pair[0].clone()))
            .collect();
        (keys, redefinitions)
    }

    /// QSL-2701 item 1: a source model's clause function is named under the
    /// owning source's identity, the package the emitted nodes carry, so both
    /// routes locate a value loss under one name; a selected model's keeps
    /// its own.
    #[test]
    #[trace("FSpec-TC-196")]
    fn a_source_models_clause_function_is_named_under_its_owner() {
        let key = DeclarationKey {
            package: "source/unit".to_owned(),
            node: "ix://source/unit/Order/place".to_owned(),
        };
        let mut clauses = OperationClauses::default();
        assert_eq!(
            clauses.function_name(&key, ".precondition"),
            "ix://source/unit/Order/place.precondition"
        );
        clauses.source_owner_identity = Some("agent-ix:unit".to_owned());
        assert_eq!(
            clauses.function_name(&key, ".precondition"),
            "ix://agent-ix:unit/Order/place.precondition"
        );
        assert_eq!(
            clauses.function_name(&key, ""),
            "ix://agent-ix:unit/Order/place"
        );
    }

    /// Every key in `keys` declares a `self`-only signature and its own
    /// `true` precondition.
    fn clauses_for(keys: &[DeclarationKey]) -> OperationClauses {
        let self_parameters = vec![("self".to_owned(), ValueType::Boolean)];
        let mut clauses = OperationClauses::default();
        for key in keys {
            clauses
                .parameters
                .insert(key.clone(), self_parameters.clone());
            clauses.result.insert(key.clone(), ValueType::Boolean);
            clauses
                .own_precondition
                .insert(key.clone(), Expression::boolean(true));
        }
        clauses
    }

    fn assert_family_steps_refusal(refusal: DispatchBridgeRefusal, original: &DeclarationKey) {
        assert_family_steps_refusal_with(refusal, original, FAMILY_STEPS);
    }

    fn assert_family_steps_refusal_with(
        refusal: DispatchBridgeRefusal,
        original: &DeclarationKey,
        limit: u64,
    ) {
        match refusal {
            DispatchBridgeRefusal::FamilyStepsExceeded(model_refusal) => {
                assert_eq!(
                    model_refusal.cause,
                    ModelRefusalCause::family_steps(original.clone(), limit)
                );
                // FR-302-AC-5 and FSpec FR-150-AC-11: the S3 refusal is a
                // denied one-edge charge, `resource_exhausted`/
                // `insufficient-next-charge`, with the charge record.
                let code = model_refusal.catalog_code();
                assert_eq!(code.code(), "resource_exhausted");
                assert_eq!(code.cause(), "insufficient-next-charge");
                let fields = model_refusal
                    .cause
                    .catalog_fields()
                    .expect("a denied charge carries its record");
                let field = |name: &str| fields[name].clone();
                assert_eq!(field("setting"), "model.family_steps");
                assert_eq!(field("limit"), limit.to_string());
                assert_eq!(field("actual"), (limit + 1).to_string());
                assert_eq!(field("limit_kind"), "family_steps");
                assert_eq!(field("consumed"), limit.to_string());
                assert_eq!(field("next_charge"), "1");
                assert_eq!(field("charge_point"), "model.family-edge");
                assert_eq!(field("stage"), "model-normalization");
                assert_eq!(field("accounting_contract"), "ModelNormalizationLimitsV1");
            }
            other => panic!("expected FamilyStepsExceeded, got {other:?}"),
        }
    }

    /// `ancestor_closure` admits a chain of exactly `family_steps` edges with
    /// its full closure, and refuses one edge more instead of truncating.
    #[trace("TC-795", "FR-302-AC-5")]
    #[test]
    fn ancestor_closure_admits_the_bound_and_refuses_one_past_it() {
        let (keys, redefinitions) = chain("at", FAMILY_STEPS);
        let deepest = keys.last().unwrap();
        let closure = ancestor_closure(
            &redefinitions,
            deepest,
            &mut FamilySteps::new(deepest, FAMILY_STEPS),
        )
        .expect("a chain exactly at family_steps must not be refused");
        assert_eq!(closure.len(), keys.len());

        let (keys, redefinitions) = chain("past", FAMILY_STEPS + 1);
        let deepest = keys.last().unwrap();
        let refusal = ancestor_closure(
            &redefinitions,
            deepest,
            &mut FamilySteps::new(deepest, FAMILY_STEPS),
        )
        .expect_err("a chain one edge past family_steps must be refused");
        assert_family_steps_refusal(refusal, deepest);
    }

    /// `effective_terms` admits a chain of exactly `family_steps` edges with
    /// every ancestor's term, and refuses one edge more.
    #[test]
    fn effective_terms_admits_the_bound_and_refuses_one_past_it() {
        let (keys, redefinitions) = chain("at", FAMILY_STEPS);
        let deepest = keys.last().unwrap();
        let terms = effective_terms(
            deepest,
            &clauses_for(&keys),
            &redefinitions,
            &mut BTreeMap::new(),
            &mut FamilySteps::new(deepest, FAMILY_STEPS),
        )
        .expect("a chain exactly at family_steps must not be refused");
        assert_eq!(terms.map(|terms| terms.len()), Some(keys.len()));

        let (keys, redefinitions) = chain("past", FAMILY_STEPS + 1);
        let deepest = keys.last().unwrap();
        let refusal = effective_terms(
            deepest,
            &clauses_for(&keys),
            &redefinitions,
            &mut BTreeMap::new(),
            &mut FamilySteps::new(deepest, FAMILY_STEPS),
        )
        .expect_err("a chain one edge past family_steps must be refused");
        assert_family_steps_refusal(refusal, deepest);
    }

    /// A caller-raised `family_steps` over a long chain completes on a small
    /// thread stack: the walk is iterative, so raising the ceiling can never
    /// turn into a stack overflow.
    #[test]
    fn effective_terms_walks_a_long_chain_without_native_recursion() {
        const EDGES: u64 = 2_000;
        let outcome = std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                let (keys, redefinitions) = chain("long", EDGES);
                let deepest = keys.last().unwrap();
                effective_terms(
                    deepest,
                    &clauses_for(&keys),
                    &redefinitions,
                    &mut BTreeMap::new(),
                    &mut FamilySteps::new(deepest, u64::MAX),
                )
                .map(|terms| terms.map(|terms| terms.len()))
            })
            .unwrap()
            .join()
            .expect("the walk must not overflow a 128 KiB stack");
        assert_eq!(outcome.unwrap(), Some(usize::try_from(EDGES).unwrap() + 1));
    }

    /// A `redefines` cycle is an unbounded chain: it refuses even under an
    /// unlimited `family_steps` rather than looping.
    #[test]
    fn effective_terms_refuses_a_redefinition_cycle_under_an_unlimited_ceiling() {
        let a = DeclarationKey::fixture("model.cycle.a");
        let b = DeclarationKey::fixture("model.cycle.b");
        let redefinitions = BTreeMap::from([(a.clone(), b.clone()), (b.clone(), a.clone())]);
        let refusal = effective_terms(
            &a,
            &clauses_for(&[a.clone(), b]),
            &redefinitions,
            &mut BTreeMap::new(),
            &mut FamilySteps::new(&a, u64::MAX),
        )
        .expect_err("a cyclic redefinition chain must be refused");
        assert!(matches!(
            refusal,
            DispatchBridgeRefusal::FamilyStepsExceeded(model_refusal)
                if matches!(model_refusal.cause, ModelRefusalCause::FamilySteps { .. })
        ));
    }

    /// FR-083: `family_steps` is an edge count over all of a link's walks
    /// together, never a chain depth. A wide, shallow family of one root and
    /// `n` direct children follows `n` `redefines` edges in all: it is
    /// admitted at `n`, refused at `n - 1`, and the shared `memo` makes a
    /// repeated walk cost nothing more.
    #[test]
    fn family_steps_counts_the_edges_of_every_walk_together() {
        let root = DeclarationKey::fixture("model.wide.root");
        let children: Vec<DeclarationKey> = (0..FAMILY_STEPS)
            .map(|index| DeclarationKey::fixture(format!("model.wide.child{index}")))
            .collect();
        let mut members = children.clone();
        members.push(root.clone());
        let clauses = clauses_for(&members);
        let redefinitions: BTreeMap<DeclarationKey, DeclarationKey> = children
            .iter()
            .map(|child| (child.clone(), root.clone()))
            .collect();

        let mut memo = BTreeMap::new();
        let mut steps = FamilySteps::new(&root, FAMILY_STEPS);
        for child in &children {
            let terms = effective_terms(child, &clauses, &redefinitions, &mut memo, &mut steps)
                .unwrap_or_else(|refusal| {
                    panic!("`n` edges must fit `family_steps == n`, got {refusal:?}")
                });
            // Each child's own clause plus the root's: exactly two terms.
            assert_eq!(terms.map(|terms| terms.len()), Some(2));
        }
        // The closures walk the same `n` edges again and charge no more.
        for child in &children {
            ancestor_closure(&redefinitions, child, &mut steps)
                .expect("the same edges are already counted");
        }

        let mut memo = BTreeMap::new();
        let mut steps = FamilySteps::new(&root, FAMILY_STEPS - 1);
        let refusal = children
            .iter()
            .find_map(|child| {
                effective_terms(child, &clauses, &redefinitions, &mut memo, &mut steps).err()
            })
            .expect("`n` edges are refused at `family_steps == n - 1`");
        assert_family_steps_refusal_with(refusal, &root, FAMILY_STEPS - 1);
    }

    /// `rename_parameters` renames `x` to `y` in `let y = x in x + y`:
    /// the `let` value reads outside the binder, and the binder, which a
    /// renamed `x` would otherwise fall under, is alpha-renamed in its body.
    /// A fold binds its accumulator before its element binder; its source
    /// and identity read outside both, each in its own place.
    #[trace("FSpec-FR-151-AC-7")]
    #[test]
    fn rename_parameters_reads_each_operand_in_its_binders_scope() {
        let name = |name: &str| Expression::name(name);
        let parameters = |name: &str| vec![(name.to_owned(), ValueType::Boolean)];
        let add = |left, right| Expression::binary(BinaryOperator::Add, left, right);
        let binding = Expression::let_in("y".to_owned(), name("x"), add(name("x"), name("y")));
        let fold = Expression::accumulate(
            Accumulation::Fold,
            DeclaredName {
                name: "A".to_owned(),
                span: fsl_foundation::Span { start: 0, end: 0 },
            },
            "y".to_owned(),
            "x".to_owned(),
            name("x"),
            add(name("x"), name("y")),
            Some(name("z")),
        );
        let renamed = rename_parameters(
            &Expression::collection(CollectionKind::Sequence, vec![binding, fold, name("x")]),
            &parameters("x"),
            &parameters("y"),
        );
        let alpha = "y#dispatch-alpha0";
        let expected = Expression::collection(
            CollectionKind::Sequence,
            vec![
                Expression::let_in(alpha.to_owned(), name("y"), add(name("y"), name(alpha))),
                Expression::accumulate(
                    Accumulation::Fold,
                    DeclaredName {
                        name: "A".to_owned(),
                        span: fsl_foundation::Span { start: 0, end: 0 },
                    },
                    alpha.to_owned(),
                    "x".to_owned(),
                    name("y"),
                    add(name("x"), name(alpha)),
                    Some(name("z")),
                ),
                name("y"),
            ],
        );
        assert_eq!(renamed, expected);
    }

    /// The renaming of an inherited precondition nested 100,000 levels
    /// completes on a 512 KiB thread and renames every level.
    #[trace("FR-093-AC-14", "TC-415")]
    #[test]
    fn rename_walks_a_deep_clause_on_a_small_stack() {
        const LEVELS: usize = 100_000;
        let names = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut builder = fsl_forms::ExpressionBuilder::new();
                let mut clause = builder.push(ExprNode::Name("x".into())).unwrap();
                for _ in 0..LEVELS {
                    let left = builder.push(ExprNode::Name("x".into())).unwrap();
                    clause = builder
                        .push(ExprNode::Binary {
                            operator: BinaryOperator::And,
                            left,
                            right: clause,
                        })
                        .unwrap();
                }
                let clause = builder.build().expect("one tree");
                let renamed = rename_parameters(
                    &clause.clone(),
                    &[("x".to_owned(), ValueType::Boolean)],
                    &[("y".to_owned(), ValueType::Boolean)],
                );
                renamed
                    .iter()
                    .filter_map(|node| match node.node() {
                        ExprNode::Name(name) => Some(name.clone()),
                        _ => None,
                    })
                    .collect::<Vec<_>>()
            })
            .expect("the rename thread spawns")
            .join()
            .expect("the rename completes on a 512 KiB stack");
        assert_eq!(names.len(), LEVELS + 1);
        assert!(names.iter().all(|name| name.name == "y"));
    }

    /// One expression of every form, each operand a distinct name `o0`,
    /// `o1`, … and each binder a distinct name `b0`, `b1`, …, so an operand
    /// or binder rewritten into another's place changes the result.
    fn one_of_each_form() -> Vec<Expression> {
        let mut next = 0;
        let mut fresh = |prefix: &str| {
            next += 1;
            format!("{prefix}{next}")
        };
        let mut o = || Expression::name(fresh("o"));
        let form = || TypeForm::name("T", fsl_foundation::Span { start: 0, end: 0 });
        let mut forms = vec![
            Expression::boolean(true),
            Expression::absent(),
            Expression::integer(3_i64),
            Expression::float32_bits(0x3f80_0000),
            Expression::float64_bits(0x3ff0_0000_0000_0000),
            Expression::rational(Integer::from(1_i64), Integer::from(3_i64)),
            Expression::decimal(Integer::from(125_i64), 2),
            Expression::quantity(fsl_forms::QuantityForm {
                magnitude: fsl_forms::ExactValueForm {
                    kind: fsl_forms::ExactValueKind::Natural,
                    first: Integer::from(5_i64),
                    second: Integer::from(1_i64),
                    span: fsl_foundation::Span { start: 0, end: 0 },
                },
                unit: fsl_forms::NameForm {
                    name: "ms".to_owned(),
                    segments: vec!["ms".to_owned()].into(),
                    span: fsl_foundation::Span { start: 0, end: 0 },
                },
                span: fsl_foundation::Span { start: 0, end: 0 },
            }),
            Expression::string("abc"),
            o(),
        ];
        let mut boxed = o;
        let mut binder = 0;
        let mut bound = || {
            binder += 1;
            format!("b{binder}")
        };
        forms.extend([
            Expression::let_in(bound(), boxed(), boxed()),
            Expression::if_then_else(boxed(), boxed(), boxed()),
            Expression::binary(BinaryOperator::Add, boxed(), boxed()),
            Expression::negate(boxed()),
            Expression::logical_not(boxed()),
            Expression::field(boxed(), "f".to_owned()),
            Expression::present(boxed()),
            Expression::value(boxed()),
            Expression::deref(boxed()),
            Expression::place_ref(boxed()),
            Expression::select(boxed(), boxed()),
            Expression::call("g".to_owned(), vec![boxed(), boxed(), boxed()]),
            Expression::record(
                "R".to_owned(),
                vec![
                    ("f".to_owned(), Some(boxed())),
                    ("g".to_owned(), None),
                    ("h".to_owned(), Some(boxed())),
                ],
            ),
            Expression::collection(CollectionKind::Sequence, vec![boxed(), boxed(), boxed()]),
            Expression::convert(form(), boxed()),
            Expression::query(BinderQuery::Map, bound(), boxed(), boxed()),
            Expression::flatten(boxed()),
            Expression::accumulate(
                Accumulation::Fold,
                DeclaredName {
                    name: "A".to_owned(),
                    span: fsl_foundation::Span { start: 0, end: 0 },
                },
                bound(),
                bound(),
                boxed(),
                boxed(),
                Some(boxed()),
            ),
            Expression::accumulate(
                Accumulation::Reduce,
                DeclaredName {
                    name: "A".to_owned(),
                    span: fsl_foundation::Span { start: 0, end: 0 },
                },
                bound(),
                bound(),
                boxed(),
                boxed(),
                None,
            ),
            Expression::count(
                DeclaredName {
                    name: "N".to_owned(),
                    span: fsl_foundation::Span { start: 0, end: 0 },
                },
                bound(),
                boxed(),
                boxed(),
            ),
            Expression::sum(
                DeclaredName {
                    name: "N".to_owned(),
                    span: fsl_foundation::Span { start: 0, end: 0 },
                },
                bound(),
                boxed(),
                boxed(),
            ),
            Expression::population_form(
                PopulationForm::Only,
                bound(),
                DeclaredName {
                    name: "C::p".to_owned(),
                    span: fsl_foundation::Span { start: 0, end: 0 },
                },
                Some(boxed()),
                Some(boxed()),
            ),
            Expression::seq(bound(), boxed(), boxed(), boxed()),
            Expression::size(boxed(), None),
            Expression::contains(boxed(), boxed()),
            Expression::drop_first(boxed()),
            Expression::remove_one(boxed(), boxed()),
            Expression::all_instances(form(), boxed()),
            Expression::lookup(form(), boxed(), boxed(), AbsenceMode::Empty),
            Expression::dispatch(boxed(), "m".to_owned(), vec![boxed(), boxed()]),
            Expression::pre(boxed()),
            Expression::self_ref(),
            Expression::result(),
            Expression::reaches(
                boxed(),
                boxed(),
                "e".to_owned(),
                fsl_foundation::Span { start: 0, end: 0 },
            ),
        ]);
        forms.push(case_source("case x { A(z): x + z; B: x; }"));
        forms.push(case_source("M::Counter#\"a\""));
        forms
    }

    /// Every name [`form_name`] gives, one per `Expression` form.
    const FORM_NAMES: [&str; 45] = [
        "Case",
        "Boolean",
        "Absent",
        "Integer",
        "Rational",
        "DecimalValue",
        "Float32",
        "Float64",
        "Quantity",
        "String",
        "ReferenceLiteral",
        "Name",
        "Let",
        "If",
        "Binary",
        "Negate",
        "Not",
        "Field",
        "Present",
        "Value",
        "Deref",
        "Ref",
        "Select",
        "Call",
        "Record",
        "Collection",
        "Convert",
        "Query",
        "Flatten",
        "Accumulate",
        "Count",
        "Sum",
        "Population",
        "Seq",
        "Size",
        "Contains",
        "DropFirst",
        "RemoveOne",
        "AllInstances",
        "Lookup",
        "Dispatch",
        "Pre",
        "SelfRef",
        "Result",
        "Reaches",
    ];

    /// `expression`'s form, as named in [`FORM_NAMES`]. The match is
    /// exhaustive, so a new form does not compile until it is named here;
    /// its name then belongs in [`FORM_NAMES`] beside this match.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn form_name(expression: &Expression) -> &'static str {
        match expression.root_node() {
            ExprNode::Case(_) => "Case",
            ExprNode::Boolean(_) => "Boolean",
            ExprNode::Absent => "Absent",
            ExprNode::Null => "Null",
            ExprNode::Integer(_) => "Integer",
            ExprNode::Rational(..) => "Rational",
            ExprNode::DecimalValue { .. } => "DecimalValue",
            ExprNode::Float32(_) => "Float32",
            ExprNode::Float64(_) => "Float64",
            ExprNode::Quantity(_) => "Quantity",
            ExprNode::String(_) => "String",
            ExprNode::ReferenceLiteral { .. } => "ReferenceLiteral",
            ExprNode::Name(_) => "Name",
            ExprNode::Let { .. } => "Let",
            ExprNode::If { .. } => "If",
            ExprNode::Binary { .. } => "Binary",
            ExprNode::Negate(_) => "Negate",
            ExprNode::Power { .. } => "Power",
            ExprNode::Not(_) => "Not",
            ExprNode::Field { .. } => "Field",
            ExprNode::Present(_) => "Present",
            ExprNode::Value(_) => "Value",
            ExprNode::Deref(_) => "Deref",
            ExprNode::Ref(_) => "Ref",
            ExprNode::Select { .. } => "Select",
            ExprNode::Index { .. } => "Index",
            ExprNode::Call { .. } => "Call",
            ExprNode::Record { .. } => "Record",
            ExprNode::Collection { .. } => "Collection",
            ExprNode::Map { .. } => "Map",
            ExprNode::Convert { .. } => "Convert",
            ExprNode::Query { .. } => "Query",
            ExprNode::Flatten(_) => "Flatten",
            ExprNode::Accumulate { .. } => "Accumulate",
            ExprNode::Count { .. } => "Count",
            ExprNode::Sum { .. } => "Sum",
            ExprNode::Population { .. } => "Population",
            ExprNode::Seq { .. } => "Seq",
            ExprNode::Size { .. } => "Size",
            ExprNode::Contains { .. } => "Contains",
            ExprNode::DropFirst(_) => "DropFirst",
            ExprNode::RemoveOne { .. } => "RemoveOne",
            ExprNode::AllInstances { .. } => "AllInstances",
            ExprNode::Lookup { .. } => "Lookup",
            ExprNode::Dispatch { .. } => "Dispatch",
            ExprNode::Pre(_) => "Pre",
            ExprNode::SelfRef => "SelfRef",
            ExprNode::Result => "Result",
            ExprNode::Reaches { .. } => "Reaches",
            ExprNode::ProtocolReference { .. } => "ProtocolReference",
            ExprNode::Indexed { .. } => "Indexed",
            ExprNode::StepLabel { .. } => "StepLabel",
            ExprNode::Stutter => "Stutter",
        }
    }

    fn case_source(body: &str) -> Expression {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        let text = format!(
            "language \"ix:native\" edition \"1-draft\"; profile v = \"filament.value.complete/v1\"; function f using v(x: U): Integer pure {{ {body} }}"
        );
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("test", "case"),
            "case.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("S1 reads the unit");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).expect("S2 builds case");
        let fsl_forms::DeclarationForm::Function(function) = unit.forms()[0].form() else {
            panic!("function")
        };
        function.body.clone()
    }

    #[trace("TC-815", "FR-313-AC-2")]
    #[test]
    fn dispatch_substitution_walks_case_children_and_preserves_each_arm_binding() {
        let source = case_source("case x { A(z): x + z; B(x): x; C: case x { D(k): x + k; }; }");
        let renamed = substitute_names(
            &source,
            &BTreeMap::from([("x".to_owned(), "receiver".to_owned())]),
        );
        let ExprNode::Case(case) = renamed.root_node() else {
            panic!("case")
        };
        assert_eq!(
            renamed.at(case.scrutinee).node(),
            &ExprNode::Name("receiver".into())
        );
        assert_eq!(case.arms[0].binders[0].name, "z");
        assert_eq!(case.arms[1].binders[0].name, "x");
        assert_eq!(
            renamed.at(case.arms[1].body).node(),
            &ExprNode::Name("x".into())
        );
        let ExprNode::Binary { left, right, .. } = renamed.at(case.arms[0].body).node() else {
            panic!("binary body")
        };
        assert_eq!(renamed.at(*left).node(), &ExprNode::Name("receiver".into()));
        assert_eq!(renamed.at(*right).node(), &ExprNode::Name("z".into()));
        let ExprNode::Case(inner) = renamed.at(case.arms[2].body).node() else {
            panic!("inner case")
        };
        assert_eq!(
            renamed.at(inner.scrutinee).node(),
            &ExprNode::Name("receiver".into())
        );
        assert_eq!(inner.arms[0].binders[0].name, "k");
        let ExprNode::Binary { left, right, .. } = renamed.at(inner.arms[0].body).node() else {
            panic!("inner binary")
        };
        assert_eq!(renamed.at(*left).node(), &ExprNode::Name("receiver".into()));
        assert_eq!(renamed.at(*right).node(), &ExprNode::Name("k".into()));
    }

    /// A rename target that an arm binder already spells must not capture
    /// the renamed reference: `x -> r` in `A(r): x + r` leaves the renamed
    /// receiver `r` and the arm's own `r` apart, as a `let` binder does.
    #[trace("TC-815", "FR-313-AC-2")]
    #[test]
    fn dispatch_substitution_renames_an_arm_binder_that_a_rename_target_would_capture() {
        let source = case_source("case x { A(r): x + r; B(k): k; }");
        let renamed =
            substitute_names(&source, &BTreeMap::from([("x".to_owned(), "r".to_owned())]));
        let ExprNode::Case(case) = renamed.root_node() else {
            panic!("case")
        };
        let fresh = case.arms[0].binders[0].name.clone();
        assert_ne!(fresh, "r", "the binder no longer spells the rename target");
        let ExprNode::Binary { left, right, .. } = renamed.at(case.arms[0].body).node() else {
            panic!("binary body")
        };
        assert_eq!(renamed.at(*left).node(), &ExprNode::Name("r".into()));
        assert_eq!(renamed.at(*right).node(), &ExprNode::Name(fresh.into()));
        assert_eq!(case.arms[1].binders[0].name, "k");
    }

    /// The rename walk's task stack grows by at most a constant per
    /// expression node, each charged by S1 as a CST node: a 10,000-deep
    /// chain of `let` binders peaks within four tasks per node.
    #[trace("TC-724", "FR-257-AC-1")]
    #[test]
    fn the_rename_stack_grows_within_the_node_charge() {
        let mut clause = Expression::name("x");
        for _ in 0..10_000 {
            clause = Expression::let_in("v".to_owned(), Expression::name("x"), clause);
        }
        let nodes = clause.len();
        rename_parameters(
            &clause,
            &[("x".to_owned(), ValueType::Boolean)],
            &[("y".to_owned(), ValueType::Boolean)],
        );
        let peak = crate::stack_peak::take("rename");
        assert!(peak > 0, "the rename walk ran");
        assert!(peak <= 4 * nodes, "{peak} tasks for {nodes} nodes");
    }

    /// The rename walk, with nothing to rename, rewrites every form into
    /// exactly itself: each operand, binder and attribute in its own place.
    /// The forms [`one_of_each_form`] builds are exactly [`FORM_NAMES`], so
    /// a name added there without an expression here fails the test.
    #[trace("FSpec-FR-151-AC-7")]
    #[test]
    fn an_empty_rename_keeps_every_form() {
        let forms = one_of_each_form();
        let covered: std::collections::BTreeSet<&str> = forms.iter().map(form_name).collect();
        let named: std::collections::BTreeSet<&str> = FORM_NAMES.into_iter().collect();
        assert_eq!(covered, named, "one expression per ExprNode form");
        for expression in &forms {
            assert_eq!(&substitute_names(expression, &BTreeMap::new()), expression);
        }
        let nested = Expression::collection(CollectionKind::Set, forms);
        assert_eq!(substitute_names(&nested, &BTreeMap::new()), nested);
    }
}
