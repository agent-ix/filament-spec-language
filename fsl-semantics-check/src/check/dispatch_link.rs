// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-302: the unit compile links dispatch for each operation a dispatched
//! call names.
//!
//! [`PackageDeclarations::link_dispatch`] is the production caller of
//! [`checked_dispatch_core`], the S3 seam. For every distinct member
//! name a `receiver.member(args)` call in the unit's state clauses (or kept
//! operation clauses) names, it picks the family roots of that name in the
//! selected model views, supplies the bridge the data it asks for, keyed by
//! each operation's [`DeclarationKey`], and merges what the bridge returns
//! (clause functions, call sites and linked tables) into the package before
//! [`PackageDeclarations::check`] types the calls against them.
//!
//! What the bridge is given is the unit's own: an operation's body from its
//! `operation-body` declaration ([`PackageDeclarations::operation_body`]),
//! its precondition from the unit `pre` clauses that resolved to it
//! ([`PackageDeclarations::unit_clauses_for`]), and its signature from the
//! operation table. The domain package's own `requires`/`ensures` text is
//! never read (FR-103): it is the operation's contract, not a body or a unit
//! clause.

use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{EffectiveId, IllTypedCause, Stop, ValueType};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::temporal::StateClauseKind;
use fsl_forms::{BinaryOperator, DeclaredClauseKind, ExprNode, Expression};
use fsl_foundation::diagnostic::Code;
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::checked_dispatch::{
    body_clause, body_function, checked_dispatch_core, copy_parameters, rename_names,
    DispatchBridgeRefusal, DispatchRoot, OperationClauses,
};
use super::lowering::ModelClause;
use super::refusal::{DispatchLinkCause, DispatchSubtypeFailure};
use super::{CheckCause, PackageDeclarations, SemanticCheckRefusal};
use crate::model::accounting::{
    ModelNormalizationLimits, NormalizationLimitKind, NormalizationMeter,
};
use crate::model::dispatch::{DispatchLinkOutcome, GeneralizationClosure, LinkCheckOutcome};
use crate::model::domain_package::DomainPackageRecord;
use crate::model::intake::member_identity_name;
use crate::model::normalize::{EffectiveView, ModelRefusal};
use filament_checked::key::DeclarationKey;
use filament_checked::model::dispatch::DispatchOperation;

/// The third segment of a source operation's effective-precondition function
/// name, `[<type>, <operation>, "effective_precondition"]` (FR-569).
const EFFECTIVE_PRECONDITION: &str = "effective_precondition";

/// One family a called member name may name: the alias of the selected model
/// that declares it, the key of its root operation (an operation that
/// redefines none) and the member name.
struct CalledFamily {
    alias: String,
    root: DeclarationKey,
    member: String,
}

/// One family that did not link: the member name it answers to, the object
/// types a call to it may have as receiver, and its refusal.
#[derive(Debug)]
struct PendingFamily {
    member: String,
    receivers: BTreeSet<EffectiveId>,
    refusals: Vec<SemanticCheckRefusal>,
}

/// The families that did not link, held until the unit is checked: a family
/// matched by member name alone may be one no call reaches, and that must not
/// refuse the unit (FR-302).
#[derive(Debug, Default)]
pub struct PendingLinks(Vec<PendingFamily>);

impl PendingLinks {
    /// The refusals of a unit whose check refused with `refusals`. A call
    /// that found no dispatch operation, and whose receiver's static type is
    /// one a failed family answers for under that member, is refused with
    /// that family's refusal, at the call; the family is reported once, at
    /// its first call, and the reported families come in charge order
    /// (ascending alias, then root key), not call order. Every other refusal
    /// is kept as it is, and a failed family no call needed is dropped.
    pub fn report(self, refusals: Vec<SemanticCheckRefusal>) -> Vec<SemanticCheckRefusal> {
        // Each reached family, by its place in the charge order, with the
        // location of its first call.
        let mut reached: BTreeMap<usize, Location> = BTreeMap::new();
        let mut kept = Vec::with_capacity(refusals.len());
        let mut block_at = None;
        for refusal in refusals {
            let Some((member, receiver)) = unresolved_call(&refusal) else {
                kept.push(refusal);
                continue;
            };
            let family = self
                .0
                .iter()
                .position(|family| family.member == member && family.receivers.contains(&receiver));
            match family {
                None => kept.push(refusal),
                Some(index) => {
                    block_at.get_or_insert(kept.len());
                    reached.entry(index).or_insert(refusal.location);
                }
            }
        }
        // One record for each failing subtype, family by family in charge
        // order, each at its family's first call.
        let mut families = self.0;
        let mut block = Vec::new();
        for (index, location) in reached {
            if let Some(family) = families.get_mut(index) {
                block.extend(family.refusals.drain(..).map(|mut refusal| {
                    refusal.location = location.clone();
                    refusal
                }));
            }
        }
        if let Some(at) = block_at {
            kept.splice(at..at, block);
        }
        kept
    }
}

/// The member and receiver type of a call the check found no dispatch
/// operation for.
fn unresolved_call(refusal: &SemanticCheckRefusal) -> Option<(&str, EffectiveId)> {
    match refusal.cause.as_ref() {
        CheckCause::StateModel(model) => match (&model.cause, model.receiver.clone()) {
            (CheckCause::MissingName(name), Some(receiver)) => Some((name, receiver)),
            (CheckCause::MissingQualifiedName(name), Some(receiver)) => {
                Some((name.name.as_str(), receiver))
            }
            _ => None,
        },
        _ => None,
    }
}

impl PackageDeclarations {
    /// FR-302: links the dispatch table of each family a dispatched call's
    /// member name may name, under `limits`' `family_steps` ceiling and the
    /// other model normalization counters, one meter for the whole unit, and
    /// merges the linked tables into the package.
    ///
    /// A family that does not link is returned as [`PendingLinks`] rather
    /// than refused, because the member name alone does not say that a call
    /// reaches it; the caller reports it through [`PendingLinks::report`] if
    /// the check refuses a call for want of it. A body whose parameter count
    /// differs from its operation's refuses `ill_typed`/`type-mismatch`
    /// located at the body, when linking first reads it, and a failure to
    /// build or merge what the bridge needs refuses as a broken invariant.
    /// A kernel stop under `bounds` and `storage` refuses at once as the stop
    /// it is.
    pub fn link_dispatch(
        &mut self,
        limits: ModelNormalizationLimits,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<PendingLinks, Vec<SemanticCheckRefusal>> {
        let exact = super::exact_ops::Exact::new(bounds, storage);
        let stopped = |stop: Stop| {
            vec![super::stage_exec::stop_refusal(
                &Location::root(Origin::Expression),
                &stop,
            )]
        };
        let called = self.called_members();
        let mut meter = NormalizationMeter::new(limits);
        let mut pending = PendingLinks::default();
        let mut linked = Vec::new();
        let mut clauses: BTreeMap<String, Option<OperationClauses>> = BTreeMap::new();
        for family in self.called_families(&called) {
            let Some(view) = self.selected_views.get(&family.alias) else {
                continue;
            };
            let clauses = match clauses.entry(family.alias.clone()) {
                std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                std::collections::btree_map::Entry::Vacant(entry) => {
                    entry.insert(self.view_clauses(view, exact).map_err(stopped)?)
                }
            };
            let cause = match clauses {
                None => Err(vec![invariant(family.root.clone())]),
                Some(clauses) => {
                    let root = DispatchRoot {
                        key: family.root.clone(),
                        closure: GeneralizationClosure::Closed,
                    };
                    match checked_dispatch_core(
                        view,
                        &root,
                        clauses,
                        self.source.clone(),
                        self.package_name.clone(),
                        &mut meter,
                        self.identity,
                        exact,
                    ) {
                        Ok(declarations) => Ok((
                            declarations,
                            CallSite::of(&family.root, clauses, exact).map_err(stopped)?,
                        )),
                        // A stop ends the link at once: it is no family's
                        // finding to defer until a call needs the family.
                        Err(DispatchBridgeRefusal::Stopped(stop)) => return Err(stopped(stop)),
                        Err(refusal) => Err(link_causes(family.root.clone(), &refusal)),
                    }
                }
            };
            match cause {
                Ok((declarations, call)) => {
                    linked.push((family.alias, family.root, declarations, call))
                }
                Err(cause) => {
                    let receivers = match clauses
                        .as_ref()
                        .and_then(|clauses| CallSite::owner_of(&family.root, clauses))
                    {
                        Some(owner) => self.receiver_types(view, owner, exact).map_err(stopped)?,
                        None => Vec::new(),
                    };
                    pending.0.push(PendingFamily {
                        member: family.member,
                        receivers: receivers.into_iter().collect(),
                        refusals: cause.into_iter().map(dispatch_link).collect(),
                    });
                }
            }
        }
        self.observe_uncalled_dispatch(&called, &mut clauses, limits);
        let first_new = self.functions.len();
        let mut refusals = Vec::new();
        for (alias, root, declarations, call) in linked {
            match self.merge_linked(&alias, &root, declarations, call, exact) {
                Ok(()) => {}
                Err(MergeFault::Cause(cause)) => refusals.push(dispatch_link(*cause)),
                Err(MergeFault::Stopped(stop)) => return Err(stopped(stop)),
            }
        }
        refusals.extend(self.build_uncalled_bodies(exact).map_err(stopped)?);
        refusals.extend(self.body_arity_refusals(first_new));
        if refusals.is_empty() {
            Ok(pending)
        } else {
            Err(refusals)
        }
    }

    /// The ordinary linker prepares only names written at a call site. A
    /// completion at a checked dispatch token also needs the other admitted
    /// families. Use the same linker and retain only its call-site rows in
    /// the query; do not merge its functions or tables into the package.
    fn observe_uncalled_dispatch(
        &self,
        called: &BTreeSet<String>,
        clauses: &mut BTreeMap<String, Option<OperationClauses>>,
        limits: ModelNormalizationLimits,
    ) {
        let Some(query) = self
            .authoring
            .as_ref()
            .filter(|query| query.kind() == super::AuthoringQueryKind::Completion)
        else {
            return;
        };
        query.with_state(|state| {
            if state.dispatch_tokens.is_empty() {
                return;
            }
            for (alias, view) in &self.selected_views {
                let mut roots = BTreeSet::new();
                for record in &view.domain_package().records {
                    if !state.charge(1, 0) {
                        return;
                    }
                    let Some((root, name)) = family_root(record) else {
                        continue;
                    };
                    if !called.contains(name) {
                        if !state.charge(0, std::mem::size_of::<&DeclarationKey>()) {
                            return;
                        }
                        roots.insert(root);
                    }
                }
                if roots.is_empty() {
                    continue;
                }
                if !clauses.contains_key(alias) {
                    if !self.admit_dispatch_scratch(view, state) {
                        return;
                    }
                    let built = state.observe_native(|_, exact| self.view_clauses(view, exact));
                    // The query stops observing; its own cancellation or limit reports.
                    let Ok(built) = built else {
                        return;
                    };
                    clauses.insert(alias.clone(), built);
                }
                let Some(Some(clauses)) = clauses.get(alias) else {
                    state.incomplete_dispatch = true;
                    return;
                };
                for root in roots {
                    if !self.observe_dispatch_family(view, root, clauses, limits, state) {
                        return;
                    }
                }
            }
        });
    }

    fn admit_dispatch_scratch(
        &self,
        view: &EffectiveView,
        state: &mut super::authoring::State,
    ) -> bool {
        for record in &view.domain_package().records {
            if !state.charge(1, 0) {
                return false;
            }
            let DomainPackageRecord::OperationMember(member) = record else {
                continue;
            };
            let body = self
                .operation_body(&member.key)
                .map_or(0, |body| body.body.len());
            let scratch = std::mem::size_of::<DispatchOperation>()
                .saturating_add(
                    std::mem::size_of::<ValueType>().saturating_mul(member.parameters.len()),
                )
                .saturating_add(std::mem::size_of::<ExprNode>().saturating_mul(body))
                .saturating_add(member.key.node.len())
                .saturating_add(member.key.package.len());
            if !state.charge(u64::try_from(body).unwrap_or(u64::MAX), scratch) {
                return false;
            }
        }
        true
    }

    fn observe_dispatch_family(
        &self,
        view: &EffectiveView,
        key: &DeclarationKey,
        clauses: &OperationClauses,
        limits: ModelNormalizationLimits,
        state: &mut super::authoring::State,
    ) -> bool {
        if !self.admit_dispatch_scratch(view, state)
            || !state.charge(1, std::mem::size_of::<DispatchRoot>())
        {
            return false;
        }
        let remaining = state.remaining_work();
        let root = DispatchRoot {
            key: key.clone(),
            closure: GeneralizationClosure::Closed,
        };
        let (linked, model_work) = state.observe_native(|cancel, exact| {
            let mut meter =
                NormalizationMeter::new(limits.with_work_units(remaining.min(limits.work_units)))
                    .with_cancel(cancel.clone());
            let linked = checked_dispatch_core(
                view,
                &root,
                clauses,
                self.source.clone(),
                self.package_name.clone(),
                &mut meter,
                self.identity,
                exact,
            );
            (linked, meter.consumed(NormalizationLimitKind::WorkUnits))
        });
        if !state.charge(model_work, 0) {
            return false;
        }
        let linked = match linked {
            Ok(linked) => linked,
            Err(DispatchBridgeRefusal::Unlinked(outcome)) => {
                if let LinkCheckOutcome::Incomplete(limit) = *outcome {
                    if remaining <= limits.work_units
                        && limit.limit_kind == NormalizationLimitKind::WorkUnits
                    {
                        state.charge(limit.next_charge, 0);
                    } else {
                        state.incomplete_dispatch = true;
                    }
                    return false;
                }
                return true;
            }
            // The query stops observing; its own cancellation or limit reports.
            Err(DispatchBridgeRefusal::Stopped(_)) => return false,
            Err(_) => return true,
        };
        let Some(owner) = CallSite::owner_of(key, clauses) else {
            return true;
        };
        let mut rows = linked.dispatch_operations;
        if rows.is_empty() {
            return true;
        }
        let originals = rows.len();
        let receivers = state.observe_native(|_, exact| self.receiver_types(view, owner, exact));
        let Ok(receivers) = receivers else {
            return false;
        };
        for receiver_type in receivers {
            if !state.charge(1, std::mem::size_of::<DispatchOperation>()) {
                return false;
            }
            if !state.charge(u64::try_from(originals).unwrap_or(u64::MAX), 0) {
                return false;
            }
            if rows[..originals]
                .iter()
                .any(|row| row.receiver_type == receiver_type)
            {
                continue;
            }
            let copied = state.observe_native(|_, exact| {
                rows[0].checked_copy(exact.bounds(), exact.storage())
            });
            let Ok(mut row) = copied else {
                return false;
            };
            row.receiver_type = receiver_type;
            rows.push(row);
        }
        state.supplemental_dispatch.extend(rows);
        true
    }

    /// FR-094, FR-576: builds the body clause function of every operation with
    /// a body that linking did not build one for, because no dispatched call
    /// reaches its family or its family is not dispatch-eligible, so
    /// `check` types every body whether or not a call reaches it (FR-302).
    /// The function is the one linking builds for a candidate
    /// ([`body_function`]), so its node does not depend on a call. An
    /// operation without a declared result has no result type to check its
    /// body against: its body refuses `ill_typed`/`type-mismatch`
    /// (FR-576-AC-10). One function per operation key, whichever aliases
    /// select its document. A body that cannot be built refuses as a broken
    /// invariant (FR-302), never silently.
    #[implements("FR-096-AC-1", "FR-569-AC-6", "FR-302-AC-8")]
    fn build_uncalled_bodies(
        &mut self,
        exact: super::exact_ops::Exact<'_>,
    ) -> Result<Vec<SemanticCheckRefusal>, Stop> {
        let mut built: BTreeSet<DeclarationKey> = self
            .model_clauses
            .values()
            .filter(|clause| clause.kind == DeclaredClauseKind::Body)
            .map(|clause| clause.declaration.clone())
            .collect();
        let mut refusals = Vec::new();
        let mut functions = Vec::new();
        let mut source_declarations = BTreeMap::new();
        for view in self.selected_views.values() {
            let keys: Vec<(DeclarationKey, &super::OperationBodyDeclaration)> = view
                .domain_package()
                .records
                .iter()
                .filter_map(|record| match record {
                    DomainPackageRecord::OperationMember(operation) => self
                        .operation_body(&operation.key)
                        .map(|body| (operation.key.clone(), body)),
                    _ => None,
                })
                .filter(|(key, _)| !built.contains(key))
                .collect();
            if keys.is_empty() {
                continue;
            }
            let Some(clauses) = self.view_clauses(view, exact)? else {
                refusals.extend(
                    keys.into_iter()
                        .map(|(key, _)| dispatch_link(invariant(key))),
                );
                continue;
            };
            for (key, body) in keys {
                if !built.insert(key.clone()) {
                    continue;
                }
                if let Some(path) = clauses.source_body_declarations.get(&key) {
                    source_declarations.insert(key.clone(), path.clone());
                }
                let spans = body.spans.clone();
                if !clauses.result.contains_key(&key) {
                    // FR-576-AC-10: no declared result to check the body
                    // against, so the body is a type mismatch, located at it.
                    let parameters = clauses.parameters.get(&key).map_or(&[][..], Vec::as_slice);
                    let built_function = body_clause(&key, &clauses, parameters)
                        .ok()
                        .and_then(|function| function.with_spans(spans).ok());
                    match built_function {
                        Some(function) => functions.push((key, function, None)),
                        None => refusals.push(dispatch_link(invariant(key))),
                    }
                    continue;
                }
                let built = match body_function(&key, &clauses, exact) {
                    Ok(built) => Some(built),
                    Err(DispatchBridgeRefusal::Stopped(stop)) => return Err(stop),
                    Err(_) => None,
                };
                match built.and_then(|(function, signature)| {
                    Some((function.with_spans(spans).ok()?, signature))
                }) {
                    Some((function, signature)) => {
                        functions.push((key, function, Some(signature)));
                    }
                    None => refusals.push(dispatch_link(invariant(key))),
                }
            }
        }
        for (key, function, signature) in functions {
            let source = match self.body_source(&key) {
                Ok(source) => source,
                Err(cause) => {
                    refusals.push(dispatch_link(*cause));
                    continue;
                }
            };
            let index = self.functions.len();
            let Some(signature) = signature else {
                refusals.push(SemanticCheckRefusal::ill_typed(
                    &Location::root(Origin::Body {
                        function: function.name.clone(),
                        index,
                    }),
                    IllTypedCause::TypeMismatch,
                ));
                self.function_sources.insert(index, source);
                self.functions.push(function);
                continue;
            };
            self.resolved_signatures.insert(index, signature);
            let clause = ModelClause {
                declaration: key.clone(),
                kind: DeclaredClauseKind::Body,
                source_declaration: source_declarations.get(&key).cloned(),
            };
            match self.clause_declaration_span(&clause) {
                Ok(Some(span)) => {
                    self.clause_declaration_spans.insert(index, span);
                }
                Ok(None) => {}
                Err(cause) => {
                    refusals.push(dispatch_link(*cause));
                    continue;
                }
            }
            self.model_clauses.insert(index, clause);
            self.function_sources.insert(index, source);
            self.functions.push(function);
        }
        Ok(refusals)
    }

    /// The member names of the dispatched calls in the unit's state clauses
    /// and in the kept operation clauses: the only places a dispatched call
    /// checks (FR-151, TC-196 D07). A call in an operation body refuses
    /// `ill_typed`/`operator-ineligible` and links nothing.
    fn called_members(&self) -> BTreeSet<String> {
        let expressions = self.state_clauses.iter().map(|clause| &clause.body).chain(
            self.operation_clauses
                .iter()
                .map(|clause| &clause.clause.expression),
        );
        let mut called = BTreeSet::new();
        for expression in expressions {
            for node in expression.iter() {
                if let ExprNode::Dispatch { member, .. } = node.node() {
                    called.insert(member.clone());
                }
            }
        }
        called
    }

    /// The family root of each called member name in each selected model, in
    /// alias then key order: the operations of that name that redefine none.
    fn called_families(&self, called: &BTreeSet<String>) -> Vec<CalledFamily> {
        let mut families = Vec::new();
        for (alias, view) in &self.selected_views {
            let mut roots: Vec<(&DeclarationKey, &str)> = view
                .domain_package()
                .records
                .iter()
                .filter_map(family_root)
                .filter(|(_, name)| called.contains(*name))
                .collect();
            roots.sort();
            families.extend(roots.into_iter().map(|(root, member)| CalledFamily {
                alias: alias.clone(),
                root: root.clone(),
                member: member.to_owned(),
            }));
        }
        families
    }

    /// What the bridge reads of the operations of `view`: each one's
    /// signature from the operation table, body from the unit's
    /// `operation-body` declaration and precondition from the unit's `pre`
    /// clauses conjoined in ascending clause name, keyed by its
    /// `DeclarationKey`. The bridge reads only the entries of the family it
    /// walks, under `family_steps`. `None` when a retained expression cannot
    /// be rewritten.
    fn view_clauses(
        &self,
        view: &EffectiveView,
        exact: super::exact_ops::Exact<'_>,
    ) -> Result<Option<OperationClauses>, Stop> {
        let mut clauses = OperationClauses::default();
        let source_model = self.models.iter().any(|model| {
            model.alias() == Some("")
                && model.selection().identity == view.domain_package().model_selection.identity
        });
        clauses.source_owner_identity = source_model.then(|| {
            super::node_key::SourceOwner::from(&self.source)
                .identity()
                .to_owned()
        });
        for record in &view.domain_package().records {
            let DomainPackageRecord::OperationMember(operation) = record else {
                continue;
            };
            let key = &operation.key;
            let Some(owner) = view.type_identities().get(&operation.owner).cloned() else {
                continue;
            };
            let Some(name) = member_identity_name(&operation.owner.node, &key.node) else {
                continue;
            };
            let source_path = source_model
                .then(|| {
                    let type_name = crate::model::intake::type_identity_segment(
                        &operation.owner.package,
                        &operation.owner.node,
                    )?;
                    Some((type_name.to_owned(), name.to_owned()))
                })
                .flatten();
            let Some(declaration) = self
                .operations
                .declared_by(owner.clone())
                .iter()
                .find(|declaration| declaration.name() == name)
            else {
                continue;
            };
            clauses.member.insert(key.clone(), name.to_owned());
            let mut signature: Vec<(String, ValueType)> =
                vec![("self".to_owned(), ValueType::Reference(owner))];
            signature.extend(
                copy_parameters(declaration.parameters(), exact)?,
            );
            clauses
                .required_arity
                .insert(key.clone(), declaration.required_arity());
            if let Some(result) = declaration.result() {
                clauses.result.insert(
                    key.clone(),
                    result.checked_copy(exact.bounds(), exact.storage())?,
                );
            }
            if let Some(body) = self.operation_body(key) {
                // The body names its parameters as it wrote them, in the
                // order of the operation's; the bridge's function names them
                // as the operation does.
                let rename: BTreeMap<String, String> = body
                    .parameters
                    .iter()
                    .zip(signature.iter().skip(1))
                    .filter(|(written, (declared, _))| &written.name != declared)
                    .map(|(written, (declared, _))| (written.name.clone(), declared.clone()))
                    .collect();
                let Some(body) = receiver_as_parameter(&body.body) else {
                    return Ok(None);
                };
                clauses
                    .own_body
                    .insert(key.clone(), rename_names(&body, &rename));
                if let Some((type_name, operation_name)) = &source_path {
                    clauses.source_body_declarations.insert(
                        key.clone(),
                        vec![type_name.clone(), operation_name.clone(), "body".to_owned()],
                    );
                }
            }
            // `own(m)`: the member's own clauses conjoined in ascending clause
            // name (UTF-8 bytes) under FR-006's short-circuit, whatever their
            // source position, unit or link order (FR-151-AC-19).
            let mut own: Vec<_> = self
                .unit_clauses_for(key)
                .into_iter()
                .filter(|clause| clause.kind == StateClauseKind::Precondition)
                .collect();
            own.sort_by(|left, right| left.name.cmp(&right.name));
            if let (Some((type_name, operation_name)), [clause]) = (&source_path, own.as_slice()) {
                clauses.source_precondition_declarations.insert(
                    key.clone(),
                    vec![
                        type_name.clone(),
                        operation_name.clone(),
                        "precondition".to_owned(),
                        clause.name.clone(),
                    ],
                );
            }
            if let Some((type_name, operation_name)) = &source_path {
                clauses.source_effective_precondition_declarations.insert(
                    key.clone(),
                    vec![
                        type_name.clone(),
                        operation_name.clone(),
                        EFFECTIVE_PRECONDITION.to_owned(),
                    ],
                );
            }
            let mut precondition: Option<Expression> = None;
            for clause in own {
                let Some(term) = receiver_as_parameter(&clause.body) else {
                    return Ok(None);
                };
                precondition = Some(match precondition {
                    None => term,
                    Some(before) => Expression::binary(BinaryOperator::And, before, term),
                });
            }
            if let Some(precondition) = precondition {
                clauses.own_precondition.insert(key.clone(), precondition);
            }
            clauses.parameters.insert(key.clone(), signature);
        }
        Ok(Some(clauses))
    }

    /// Appends what the bridge built for one family of the model `alias`: its
    /// functions after the package's own (a source function keeps its index),
    /// its call sites and its table, with every function index and table
    /// index the bridge numbered from zero moved to its place in the
    /// package. A body function carries the spans of the `operation-body` it
    /// came from, so a refusal at the body resolves to its source region
    /// (FR-096). A call through any object type that conforms to the root's
    /// declaring type, abstract or not, names the family's table, not only a
    /// type whose own member is the root.
    #[implements("FR-096-AC-1", "FR-569-AC-6")]
    fn merge_linked(
        &mut self,
        alias: &str,
        root: &DeclarationKey,
        linked: PackageDeclarations,
        call: Option<CallSite>,
        exact: super::exact_ops::Exact<'_>,
    ) -> Result<(), MergeFault> {
        let function_base = self.functions.len();
        let table_base = self.dispatch_tables.len();
        let PackageDeclarations {
            functions,
            dispatch_operations,
            dispatch_tables,
            mut resolved_signatures,
            model_clauses,
            ..
        } = linked;
        for (offset, function) in functions.into_iter().enumerate() {
            let index = function_base + offset;
            if let Some(signature) = resolved_signatures.remove(offset) {
                self.resolved_signatures.insert(index, signature);
            }
            let clause = model_clauses.get(&offset);
            let body = clause
                .filter(|clause| clause.kind == DeclaredClauseKind::Body)
                .and_then(|clause| {
                    self.operation_body(&clause.declaration)
                        .map(|body| (clause, body))
                });
            let function = match body {
                Some((clause, body)) => function
                    .with_spans(body.spans.clone())
                    .map_err(|_| Box::new(invariant(clause.declaration.clone())))?,
                None => function,
            };
            let source = match clause {
                Some(clause) if clause.kind == DeclaredClauseKind::Body => {
                    self.body_source(&clause.declaration)?
                }
                Some(clause) => self
                    .precondition_site(&clause.declaration)?
                    .and_then(|(_, source)| source),
                None => None,
            };
            // Expression spans and their source come from the same first
            // authored precondition; a candidate's declaration site is separate.
            if let Some((span, _)) = clause
                .filter(|clause| clause.kind == DeclaredClauseKind::Precondition)
                .map(|clause| self.precondition_site(&clause.declaration))
                .transpose()?
                .flatten()
            {
                self.synthesized_spans.insert(index, span);
            }
            if let Some(span) = clause
                .map(|clause| self.clause_declaration_span(clause))
                .transpose()?
                .flatten()
            {
                self.clause_declaration_spans.insert(index, span);
            }
            self.function_sources.insert(index, source);
            self.functions.push(function);
        }
        for (offset, clause) in model_clauses {
            self.model_clauses.insert(function_base + offset, clause);
        }
        self.dispatch_operations
            .extend(
                dispatch_operations
                    .into_iter()
                    .map(|operation| DispatchOperation {
                        table: operation.table + table_base,
                        ..operation
                    }),
            );
        let mut exposed: BTreeSet<EffectiveId> = self
            .dispatch_operations
            .iter()
            .filter(|operation| operation.table == table_base)
            .map(|operation| operation.receiver_type.clone())
            .collect();
        let Some((selected_operation_owner, selected_operation)) = self
            .dispatch_operations
            .iter()
            .find(|operation| operation.table == table_base)
            .map(|operation| {
                (
                    operation.selected_operation_owner.clone(),
                    operation.selected_operation.clone(),
                )
            })
        else {
            return Err(Box::new(invariant(root.clone())).into());
        };
        if let (Some(call), Some(view)) = (&call, self.selected_views.get(alias)) {
            let copy = |value_type: &ValueType| {
                value_type
                    .checked_copy(exact.bounds(), exact.storage())
                    .map_err(MergeFault::Stopped)
            };
            let receivers = self
                .receiver_types(view, &call.owner, exact)
                .map_err(MergeFault::Stopped)?;
            for receiver_type in receivers {
                if exposed.insert(receiver_type.clone()) {
                    self.dispatch_operations.push(DispatchOperation {
                        receiver_type,
                        member: call.member.clone(),
                        parameters: call
                            .parameters
                            .iter()
                            .map(copy)
                            .collect::<Result<_, _>>()?,
                        required_arity: call.required_arity,
                        result: copy(&call.result)?,
                        selected_operation_owner: selected_operation_owner.clone(),
                        selected_operation: selected_operation.clone(),
                        table: table_base,
                    });
                }
            }
        }
        for table in dispatch_tables {
            let entries = table
                .entries()
                .iter()
                .map(|(subtype, candidate)| {
                    (
                        subtype.clone(),
                        filament_checked::construct::dispatch_candidate(
                            candidate.body() + function_base,
                            candidate.precondition().map(|index| index + function_base),
                            candidate
                                .precondition_clauses()
                                .iter()
                                .map(|index| index + function_base)
                                .collect(),
                        ),
                    )
                })
                .collect();
            self.dispatch_tables
                .push(filament_checked::construct::dispatch_table(
                    entries,
                    table.candidate_count(),
                ));
        }
        Ok(())
    }

    /// Every object type of `view` that conforms to `owner`, the declaring
    /// type of a family's root, abstract or not: the static types of the
    /// receivers whose calls name the family.
    fn receiver_types(
        &self,
        view: &EffectiveView,
        owner: &EffectiveId,
        exact: super::exact_ops::Exact<'_>,
    ) -> Result<Vec<EffectiveId>, Stop> {
        let mut receivers = Vec::new();
        for candidate in view.type_identities().values() {
            if self.types.object_type_ref(candidate).is_some()
                && self
                    .types
                    .conforms(candidate, owner, exact.bounds(), exact.storage())?
            {
                receivers.push(candidate.clone());
            }
        }
        Ok(receivers)
    }

    /// Original authoring source of this exact resolved body, independent
    /// of labels shared by different source units.
    #[implements("FR-096-AC-1", "FR-302-AC-7")]
    fn body_source(
        &self,
        key: &DeclarationKey,
    ) -> Result<Option<RawSourceRef>, Box<DispatchLinkCause>> {
        if let Some(source) = self.operation_body_sources.get(key) {
            return Ok(Some(source.clone()));
        }
        if self.operation_body(key).is_some() && self.sources.len() > 1 {
            return Err(Box::new(invariant(key.clone())));
        }
        // Legacy hand-built single-unit bodies have this genuine sole owner.
        Ok((self.operation_body(key).is_some()).then(|| self.source.clone()))
    }

    /// The first original `pre` declaration selected by the existing span
    /// rule, carrying its own retained unit rather than the operation's owner.
    #[implements("FR-096-AC-1")]
    fn precondition_site(
        &self,
        key: &DeclarationKey,
    ) -> Result<Option<(Span, Option<RawSourceRef>)>, Box<DispatchLinkCause>> {
        let Some(clause) = self
            .unit_clauses_for(key)
            .into_iter()
            .find(|clause| clause.kind == StateClauseKind::Precondition)
        else {
            return Ok(None);
        };
        let source = match &clause.source_owner {
            Some(source) => Some(source.clone()),
            None if self.sources.len() <= 1 => Some(self.source.clone()),
            None => return Err(Box::new(invariant(key.clone()))),
        };
        Ok(Some((clause.spans.declaration, source)))
    }

    /// The declaration occurrence keeps its own original span/source pair;
    /// an effective precondition's member is independent of its expression.
    #[implements("FR-569-AC-6", "FR-096-AC-1")]
    #[ix_trace_rs::string_edge]
    fn clause_declaration_span(
        &self,
        clause: &ModelClause,
    ) -> Result<Option<(Span, Option<RawSourceRef>)>, Box<DispatchLinkCause>> {
        let Some(path) = clause.source_declaration.as_ref() else {
            return Ok(None);
        };
        match clause.kind {
            DeclaredClauseKind::Body => self
                .operation_body(&clause.declaration)
                .map(|body| {
                    Ok((
                        body.spans.declaration,
                        self.body_source(&clause.declaration)?,
                    ))
                })
                .transpose(),
            DeclaredClauseKind::Precondition
                if path
                    .get(2)
                    .is_some_and(|kind| kind == EFFECTIVE_PRECONDITION) =>
            {
                let site = self
                    .source_operation_spans
                    .get(&clause.declaration)
                    .cloned();
                if matches!(site.as_ref(), Some((_, None)))
                    || (site.is_none() && self.sources.len() > 1)
                {
                    return Err(Box::new(invariant(clause.declaration.clone())));
                }
                Ok(site)
            }
            _ => Ok(None),
        }
    }

    /// FR-302-AC-8: a body function from `first` on whose `operation-body`
    /// declares a different number of parameters than its operation refuses
    /// `ill_typed`/`type-mismatch`, located at the body.
    fn body_arity_refusals(&self, first: usize) -> Vec<SemanticCheckRefusal> {
        let mut refusals = Vec::new();
        for (index, function) in self.functions.iter().enumerate().skip(first) {
            let Some(clause) = self
                .model_clauses
                .get(&index)
                .filter(|clause| clause.kind == DeclaredClauseKind::Body)
            else {
                continue;
            };
            let Some(body) = self.operation_body(&clause.declaration) else {
                continue;
            };
            if body.parameters.len() != body.operation.declaration().parameters().len() {
                refusals.push(SemanticCheckRefusal::ill_typed(
                    &Location::root(Origin::Body {
                        function: function.name.clone(),
                        index,
                    }),
                    IllTypedCause::TypeMismatch,
                ));
            }
        }
        refusals
    }
}

fn dispatch_link(cause: DispatchLinkCause) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: Location::root(Origin::Expression),
        cause: Box::new(CheckCause::DispatchLink(Box::new(cause))),
    }
}

fn family_root(record: &DomainPackageRecord) -> Option<(&DeclarationKey, &str)> {
    let DomainPackageRecord::OperationMember(operation) = record else {
        return None;
    };
    if operation.redefines.is_some() {
        return None;
    }
    let name = member_identity_name(&operation.owner.node, &operation.key.node)?;
    Some((&operation.key, name))
}

/// Why merging one linked family stopped short.
enum MergeFault {
    /// A broken invariant of the family, refused as its finding.
    Cause(Box<DispatchLinkCause>),
    /// The stage bounds stopped the merge.
    Stopped(Stop),
}

impl From<Box<DispatchLinkCause>> for MergeFault {
    fn from(cause: Box<DispatchLinkCause>) -> Self {
        Self::Cause(cause)
    }
}

/// The signature a call to a family's root names: what every call site
/// through the family's table is checked against.
struct CallSite {
    /// The root's declaring type, which a call through it names.
    owner: EffectiveId,
    member: String,
    /// The arguments after the receiver.
    parameters: Vec<ValueType>,
    /// The minimum number of positional data arguments.
    required_arity: usize,
    result: ValueType,
}

impl CallSite {
    /// The call site of `root` from the data the bridge was given, or `None`
    /// when the bridge would have refused for lack of it.
    fn of(
        root: &DeclarationKey,
        clauses: &OperationClauses,
        exact: super::exact_ops::Exact<'_>,
    ) -> Result<Option<Self>, Stop> {
        let (Some(owner), Some(signature), Some(member), Some(result)) = (
            Self::owner_of(root, clauses),
            clauses.parameters.get(root),
            clauses.member.get(root),
            clauses.result.get(root),
        ) else {
            return Ok(None);
        };
        let copy = |value_type: &ValueType| value_type.checked_copy(exact.bounds(), exact.storage());
        Ok(Some(Self {
            owner: owner.clone(),
            member: member.clone(),
            parameters: signature
                .iter()
                .skip(1)
                .map(|(_, value_type)| copy(value_type))
                .collect::<Result<_, _>>()?,
            required_arity: clauses
                .required_arity
                .get(root)
                .copied()
                .unwrap_or_else(|| signature.len().saturating_sub(1)),
            result: copy(result)?,
        }))
    }

    /// The declaring type of `root`, the receiver its signature names first.
    fn owner_of<'c>(root: &DeclarationKey, clauses: &'c OperationClauses) -> Option<&'c EffectiveId> {
        let (_, ValueType::Reference(owner)) = clauses.parameters.get(root)?.first()? else {
            return None;
        };
        Some(owner)
    }
}

/// `expression` with `self` spelled as the receiver parameter the bridge's
/// functions bind it as; no other node changes. `None` if the rewrite
/// changed the tree's shape, which it cannot: it changes a leaf's payload.
fn receiver_as_parameter(expression: &Expression) -> Option<Expression> {
    expression
        .respelled(|_, node| {
            if matches!(node, ExprNode::SelfRef) {
                *node = ExprNode::Name("self".into());
            }
        })
        .ok()
}

/// The causes for a family the bridge refused: one for each subtype of an
/// ambiguous family, in ascending effective identity (the FSpec FR-272 record
/// names one closed subtype), otherwise one for the family. An ambiguous
/// outcome that names no subtype is an invariant fault.
fn link_causes(
    operation: DeclarationKey,
    refusal: &DispatchBridgeRefusal,
) -> Vec<DispatchLinkCause> {
    match refusal {
        DispatchBridgeRefusal::Unlinked(outcome) => match outcome.as_ref() {
            LinkCheckOutcome::Completed(DispatchLinkOutcome::Ambiguous(failed))
                if failed.is_empty() =>
            {
                vec![invariant(operation)]
            }
            LinkCheckOutcome::Completed(DispatchLinkOutcome::Ambiguous(failed)) => failed
                .iter()
                .map(|failure| {
                    let cause = failure.cause.catalog_code().cause();
                    DispatchLinkCause {
                        operation: operation.clone(),
                        code: Code::AmbiguousDispatch,
                        catalog: CatalogCode::new("ambiguous_dispatch", cause),
                        denial: None,
                        subtype: Some(DispatchSubtypeFailure {
                            subtype: failure.subtype.clone(),
                            cause,
                            candidates: failure.candidates.clone(),
                            dominance_pairs: failure
                                .dominance_pairs
                                .iter()
                                .map(|pair| (pair.dominant.clone(), pair.dominated.clone()))
                                .collect(),
                        }),
                    }
                })
                .collect(),
            LinkCheckOutcome::Completed(DispatchLinkOutcome::Linked(_)) => {
                vec![invariant(operation)]
            }
            LinkCheckOutcome::Refused(model) => vec![model_cause(operation, model)],
            LinkCheckOutcome::Incomplete(incomplete) => vec![DispatchLinkCause {
                operation,
                code: Code::ResourceExhausted,
                catalog: CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
                denial: Some(incomplete.denial()),
                subtype: None,
            }],
            LinkCheckOutcome::OpenClosure(open) => vec![DispatchLinkCause {
                operation,
                code: open.code,
                catalog: open.cause.catalog_code(),
                denial: None,
                subtype: None,
            }],
        },
        DispatchBridgeRefusal::FamilyStepsExceeded(model)
        | DispatchBridgeRefusal::NotAQuery(model)
        | DispatchBridgeRefusal::UnknownCandidate(model) => vec![model_cause(operation, model)],
        DispatchBridgeRefusal::MissingClauseData { .. }
        | DispatchBridgeRefusal::MissingObjectKey { .. }
        | DispatchBridgeRefusal::DuplicateObjectKey { .. } => vec![invariant(operation)],
        // Every caller propagates a stop itself before it asks for the
        // family's link causes.
        DispatchBridgeRefusal::Stopped(_) => vec![invariant(operation)],
    }
}

fn model_cause(operation: DeclarationKey, model: &ModelRefusal) -> DispatchLinkCause {
    DispatchLinkCause {
        operation,
        code: model.code,
        catalog: model.catalog_code(),
        denial: model.cause.denial(),
        subtype: None,
    }
}

/// The checker's own input to the bridge was incomplete: a broken invariant
/// of the assembler, never a property of the source.
fn invariant(operation: DeclarationKey) -> DispatchLinkCause {
    DispatchLinkCause {
        operation,
        code: Code::RuntimeInvariant,
        catalog: CatalogCode::new("runtime_invariant", "established-invariant-broken"),
        denial: None,
        subtype: None,
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// Missing retained source metadata is an original dispatch invariant,
    /// not an absent declaration site or a different source's member.
    #[trace("FR-096-AC-1", "FR-569-AC-6", "FR-302-AC-7")]
    #[test]
    fn authored_multi_unit_sites_refuse_missing_original_sources() {
        let header = "language \"ix:native\" edition \"1-draft\";\nprofile P = \"filament.model.complete/v1\";\n";
        let primary = format!("{header}function unrelated(): Integer pure {{ 1 }}\n");
        let later = format!(
            "{header}object A {{ operation size(): Integer; }}\n\
            body B using P on A::size() {{ 1 }}\n\
            pre Ready using P on A::size {{ true }}\n\
            invariant Call using P on A at current {{ self.size() >= 0 }}\n"
        );
        let units = [
            ("a-primary", primary.as_str()),
            ("z-authored", later.as_str()),
        ]
        .into_iter()
        .map(|(identity, text)| {
            let parsed = fsl_cst::parse(
                &fsl_cst::ParserContext::new(),
                fsl_foundation::SourceIdentity::new("agent-ix", identity),
                "original.native",
                text.as_bytes(),
                fsl_cst::SyntaxLimits::default(),
            )
            .unwrap();
            assert!(parsed.diagnostics().is_empty());
            (
                parsed.source().reference().clone(),
                fsl_forms::build_unit(&parsed).unwrap(),
            )
        })
        .collect::<Vec<_>>();
        let mut declarations = PackageDeclarations::assemble_units(
            "pkg".into(),
            units,
            crate::model::intake::SelectedModels::default(),
            Vec::new(),
            super::super::AssemblyLimits::default(),
            crate::check::test_exact::bounds(),
            crate::check::test_exact::storage(),
        )
        .unwrap();
        let exec = crate::check::stage_exec::StageExec::roomy();
        declarations
            .link_dispatch(Default::default(), exec.bounds(), exec.storage())
            .unwrap();
        let clause = declarations
            .model_clauses
            .values()
            .find(|clause| {
                clause.source_declaration.as_ref().is_some_and(|path| {
                    path.get(2)
                        .is_some_and(|kind| kind == EFFECTIVE_PRECONDITION)
                })
            })
            .expect("the genuine effective source clause")
            .clone();
        let (span, source) = declarations
            .clause_declaration_span(&clause)
            .unwrap()
            .unwrap();
        assert_eq!(source.as_ref().unwrap().identity(), "z-authored");
        assert_eq!(&later[span.start..span.end], "operation size(): Integer;");
        let site = declarations
            .source_operation_spans
            .remove(&clause.declaration)
            .unwrap();
        for original in [None, Some((site.0, None))] {
            if let Some(site) = original {
                declarations
                    .source_operation_spans
                    .insert(clause.declaration.clone(), site);
            }
            let cause = declarations.clause_declaration_span(&clause).unwrap_err();
            assert_eq!(cause.code, Code::RuntimeInvariant);
            assert_eq!(cause.operation, clause.declaration);
        }
        declarations
            .source_operation_spans
            .insert(clause.declaration.clone(), site);
        let body = declarations
            .model_clauses
            .values()
            .find(|clause| clause.kind == DeclaredClauseKind::Body)
            .unwrap()
            .declaration
            .clone();
        assert_eq!(
            declarations.body_source(&body).unwrap().unwrap().identity(),
            "z-authored"
        );
        declarations.operation_body_sources.remove(&body).unwrap();
        assert_eq!(
            declarations.body_source(&body).unwrap_err().code,
            Code::RuntimeInvariant
        );
        let mut model_clause = clause;
        model_clause.source_declaration = None;
        assert!(declarations
            .clause_declaration_span(&model_clause)
            .unwrap()
            .is_none());
    }

    /// FR-302-AC-4: an ambiguous outcome that names no failing subtype yields
    /// the invariant cause, never no cause, so the call's own refusal is
    /// replaced by a record.
    #[trace("TC-794", "FR-302-AC-4")]
    #[test]
    fn an_ambiguous_outcome_naming_no_subtype_is_an_invariant_fault() {
        let refusal = DispatchBridgeRefusal::Unlinked(Box::new(LinkCheckOutcome::Completed(
            DispatchLinkOutcome::Ambiguous(Vec::new()),
        )));
        let causes = link_causes(DeclarationKey::fixture("ix://p/A/size"), &refusal);
        let [cause] = causes.as_slice() else {
            panic!("one cause, got {causes:?}");
        };
        assert_eq!(cause.code, Code::RuntimeInvariant);
        assert_eq!(cause.catalog.code(), "runtime_invariant");
        assert!(cause.subtype.is_none());
    }
}
