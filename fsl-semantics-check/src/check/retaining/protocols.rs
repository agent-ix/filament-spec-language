// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Protocols stage of the checking pass: the refinement declarations and
//! the protocol clauses, and the model admission that has to come between
//! them.

use super::super::*;
use super::clauses::Clauses;
use super::environment::{Declarations, Environment, Remaining};
use super::functions::Functions;
use super::{Budget, CheckRun, ProtocolRefusals, StateClauseRefusals};
use crate::model::normalize::EffectiveView;
use filament_checked::model::temporal::TemporalProfile;
use filament_semantic_value::declaration::PendingTypeEnvironment;
use fsl_forms::ProtocolDeclarationForm;
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::Span;

/// What the refinements and protocol clauses checked to.
pub(in crate::check) struct Protocols {
    /// The protocol clauses that passed their own checks, in source order.
    pub(in crate::check) checked_protocols: Vec<protocol_clause::ProtocolDraft>,
    /// By checked protocol, its attempts' bound operations.
    pub(in crate::check) protocol_bindings: Vec<Vec<protocol_clause::BoundAttempt>>,
    /// By declared protocol, its place in `checked_protocols`.
    pub(in crate::check) protocol_places: Vec<Option<usize>>,
    /// The model views the access classification reads, when a protocol
    /// orders attempts.
    pub(in crate::check) access_views: Option<Vec<EffectiveView>>,
    pub(in crate::check) refinements: Vec<RefinementDraft>,
    /// By refinement, in the order of `refinements`, the clause its rows
    /// select.
    pub(in crate::check) selected_protocols: Vec<Option<refinement::SelectedProtocol>>,
}

/// The [`Clauses`] the later stages go on with. Under
/// [`StateClauseRefusals::KeepOnUnit`] a refused state clause empties
/// `typed_clauses` and `state_clause_forms`.
pub(in crate::check) struct GatedClauses(Clauses);

impl GatedClauses {
    pub(in crate::check) fn clauses(&self) -> &Clauses {
        &self.0
    }

    pub(in crate::check) fn into_clauses(self) -> Clauses {
        self.0
    }
}

/// The stage's output, with the two refusal lists the check goes on with.
pub(in crate::check) struct CheckedStage {
    pub(in crate::check) protocols: Protocols,
    pub(in crate::check) clauses: GatedClauses,
    /// The refusals the check goes on with.
    pub(in crate::check) refusals: Vec<SemanticCheckRefusal>,
    /// The state-clause refusals kept on the unit.
    pub(in crate::check) unit_refusals: Vec<SemanticCheckRefusal>,
}

/// What every step of the stage checks against and adds to.
struct Typing<'a, 'r> {
    unit: &'a Declarations,
    environment: &'a Environment,
    run: &'a CheckRun<'r>,
    budget: &'a mut Budget,
    /// The check's working refusals, in the order they are reported.
    refusals: Vec<SemanticCheckRefusal>,
}

impl<'a> Typing<'a, '_> {
    /// The declarations a body at `location` is typed against, after the
    /// nodes used so far.
    fn declarations<'l>(
        &self,
        location: &'l Location,
        unit: Option<&'l RawSourceRef>,
    ) -> state_clause::ClauseDeclarations<'l>
    where
        'a: 'l,
    {
        state_clause::ClauseDeclarations {
            unit,
            scope: &self.environment.scope,
            signatures: &self.environment.signatures,
            dispatch_tables: &self.environment.dispatch_tables,
            models: &self.environment.models,
            checking_limits: self.run.limits,
            location,
            nodes_used: self.budget.nodes_used,
            cancel: Some(&self.run.cancel),
            staged: None,
            preconditions: &[],
        }
    }

    /// A check context over `declarations` that charges the budget.
    fn context<'c>(
        &'c mut self,
        declarations: &'c state_clause::ClauseDeclarations<'c>,
    ) -> crate::family::CheckContext<'c, state_clause::ClauseDeclarations<'c>> {
        crate::family::CheckContext::new(
            declarations,
            self.budget.contract_limits,
            &mut self.budget.contract_exec,
            &mut self.budget.contract_diagnostics,
            &mut self.budget.contract_scopes,
        )
    }
}

/// The refinements checked so far.
struct Refinements<'f> {
    lists: refinement::ParsedLists,
    /// By refinement declaration, its draft once it checked.
    slots: Vec<Option<RefinementDraft>>,
    /// The refinements that wait for a checked protocol clause, with their
    /// declaration's index.
    pending: Vec<(usize, refinement::ProtocolRefinement<'f>)>,
}

impl<'f> Refinements<'f> {
    fn new(unit: &Declarations) -> Self {
        let declared: BTreeSet<&str> = unit
            .refinements
            .iter()
            .map(|refinement| refinement.form.name.name.as_str())
            .collect();
        Self {
            lists: refinement::ParsedLists::parse(unit.refinement_internals.as_ref(), &declared),
            slots: std::iter::repeat_with(|| None)
                .take(unit.refinements.len())
                .collect(),
            pending: Vec::new(),
        }
    }

    /// The refusals of the refinements still waiting for their clause, which
    /// a check that ends here reports after its own.
    fn deferred(&mut self) -> Vec<SemanticCheckRefusal> {
        std::mem::take(&mut self.pending)
            .into_iter()
            .flat_map(|(_, pending)| pending.into_refusals())
            .collect()
    }

    /// Check one refinement over the protocol clauses in `views`: none
    /// before the clauses are checked.
    ///
    /// # Errors
    ///
    /// The working refusals, when a limit or a cancellation stops the unit.
    fn check_one<'a: 'f>(
        &mut self,
        typing: &mut Typing<'a, '_>,
        index: usize,
        declaration: &'f RefinementDeclaration,
        views: &[refinement::ProtocolView<'_>],
        defer_abstract: bool,
    ) -> Result<(), Vec<SemanticCheckRefusal>> {
        let unit = typing.unit;
        let location = Location::root(Origin::Expression);
        let declarations = typing.declarations(&location, None);
        let env = refinement::RefinementEnv {
            support: unit.refinement_support,
            lists: &self.lists,
            protocols: views,
            defer_abstract_protocol_resolution: defer_abstract,
            clock_reading: &unit.clock_reading,
        };
        let (checked, used) = {
            let mut contract_cx = typing
                .context(&declarations)
                .with_source_owner(unit.source_owners.get(&declaration.form.name.name).cloned());
            refinement::check_refinement(
                declaration,
                &unit.protocols,
                &declarations,
                &mut contract_cx,
                &env,
            )
        };
        typing.budget.nodes_used = used;
        // A limit or a cancellation stops the unit at a refusal, as every
        // other declaration's does.
        let cancel = &typing.run.cancel;
        let (found, stop) = match checked {
            refinement::RefinementCheck::Checked(checked) => {
                self.slots[index] = Some(*checked);
                (Vec::new(), false)
            }
            refinement::RefinementCheck::Protocol(pending) => {
                let stop = pending.exhausted() || cancel.tripped().is_some();
                self.pending.push((index, *pending));
                (Vec::new(), stop)
            }
            refinement::RefinementCheck::Refused(found) => {
                let stop = cancel.tripped().is_some()
                    || found.iter().any(|refusal| {
                        matches!(refusal.cause.unwrapped(), CheckCause::ResourceExhausted(_))
                    });
                (found, stop)
            }
        };
        typing.refusals.extend(found);
        if stop {
            return Err(std::mem::take(&mut typing.refusals));
        }
        Ok(())
    }
}

fn is_protocol_subject(refinement: &RefinementDeclaration) -> bool {
    matches!(
        refinement.form.abstract_side,
        fsl_forms::AbstractSideForm::Protocol { .. }
    )
}

/// The protocol clauses checked so far.
#[derive(Default)]
struct CheckedClauses<'f> {
    checked: Vec<protocol_clause::ProtocolDraft>,
    bindings: Vec<Vec<protocol_clause::BoundAttempt>>,
    /// By declared protocol, its place in `checked`.
    places: Vec<Option<usize>>,
    /// The clauses whose own checks refused something, which a refinement
    /// does not resolve against (FR-147 "Abstract side"): a refinement over
    /// a refused clause reports the clause's refusals alone (FR-136 "Order
    /// of the checks").
    refused: BTreeSet<&'f str>,
}

impl CheckedClauses<'_> {
    /// Each declared protocol with its checked clause, if it has one.
    fn views<'v>(
        &'v self,
        forms: &'v [ProtocolDeclarationForm],
    ) -> Vec<refinement::ProtocolView<'v>> {
        forms
            .iter()
            .map(|form| {
                let place = self
                    .checked
                    .iter()
                    .position(|checked| checked.name == form.name.name.as_str());
                refinement::ProtocolView {
                    form,
                    checked: place
                        .and_then(|place| self.checked.get(place))
                        .filter(|_| !self.refused.contains(form.name.name.as_str())),
                    attempts: place
                        .and_then(|place| self.bindings.get(place))
                        .map_or(&[], Vec::as_slice),
                }
            })
            .collect()
    }
}

/// What every protocol clause of the unit is checked against.
struct ClauseContext<'u> {
    unit_declarations: protocol_requirement::UnitDeclarations<'u>,
    state_clause_forms: &'u [StateClauseDeclaration],
    /// The selected protocol profile, which the structural refusals of a
    /// protocol's control tree name (FR-218, FR-381).
    profile: Option<&'u str>,
    /// The header's temporal profiles with their aliases, in source order:
    /// an `await` reads its clock role under one of them.
    temporal_aliases: Vec<(&'u str, TemporalProfile)>,
    regions: &'u DeclarationRegions,
}

/// The names of the protocol declarations seen so far.
#[derive(Default)]
struct ProtocolNames<'f> {
    declared: BTreeMap<&'f str, Vec<Span>>,
    reported: BTreeSet<(&'f str, usize, usize)>,
}

impl<'f> ProtocolNames<'f> {
    /// Add `protocol`'s name, refusing each locus of a name declared twice
    /// that is not yet refused.
    fn declare(
        &mut self,
        protocol: &'f ProtocolDeclarationForm,
        refusals: &mut Vec<SemanticCheckRefusal>,
    ) {
        let name = protocol.name.name.as_str();
        let loci = self.declared.entry(name).or_default();
        loci.push(protocol.name.span);
        if loci.len() > 1 {
            for &span in loci.iter() {
                if self.reported.insert((name, span.start, span.end)) {
                    refusals.push(SemanticCheckRefusal {
                        location: root(Origin::Expression),
                        cause: Box::new(CheckCause::ProtocolAnchor(Edge::new(
                            ProtocolAnchorCause::Ambiguous {
                                name: protocol.name.name.clone(),
                                loci: loci.clone(),
                                span,
                            },
                        ))),
                    });
                }
            }
        }
    }
}

/// Check the refinements and protocol clauses of `remaining`'s unit,
/// drawing on `budget`.
///
/// This takes `environment`'s model inputs and staged types, which no later
/// stage reads, and the Clauses stage's output, whose clauses it hands back
/// gated.
/// `protocol_check_refusals` receives each refused protocol's refusals.
///
/// # Errors
///
/// The refusals of a unit that ends here, with those of the refinements
/// still waiting for a protocol clause.
#[implements("FR-503-AC-8")]
pub(in crate::check) fn check(
    (clauses, refusals): (Clauses, Vec<SemanticCheckRefusal>),
    remaining: &Remaining,
    environment: &mut Environment,
    pending_types: Option<std::cell::RefCell<PendingTypeEnvironment<'_>>>,
    functions: &Functions,
    budget: &mut Budget,
    run: &CheckRun<'_>,
    protocol_check_refusals: &mut Vec<ProtocolCheckRefusal>,
) -> Result<CheckedStage, Vec<SemanticCheckRefusal>> {
    let model_inputs = environment.model_inputs.take();
    let mut typing = Typing {
        unit: &remaining.declarations,
        environment,
        run,
        budget,
        refusals,
    };
    let mut refinements = Refinements::new(typing.unit);
    // FR-135 to FR-137: each `refinement` declaration, its rows typed as
    // state-clause bodies over the concrete object. FR-147: the
    // `refinement_internals` value is parsed once. A refinement over a
    // concrete protocol is checked in full except for the rows the
    // protocol clause decides, which wait for the clause (FR-136 "Order
    // of the checks"); one whose abstract side is a protocol subject
    // waits for the checked protocol clauses as a whole; its refusals do
    // not stop the unit before the clauses are checked.
    let mut unit_refusals = Vec::new();
    let outcome = check_model_refinements(&mut typing, &mut refinements).and_then(|()| {
        let (clauses, kept) = gate(&mut typing, &mut refinements, clauses)?;
        unit_refusals = kept;
        let access_views = access_views(typing.unit, model_inputs.as_ref());
        let exec = &typing.budget.contract_exec;
        admit_model_types(
            model_inputs,
            pending_types,
            &typing.environment.models,
            &clauses.0,
            crate::check::exact_ops::Exact::new(exec.bounds(), exec.storage()),
        )?;
        let protocols = check_protocols(
            &mut typing,
            &mut refinements,
            &clauses.0,
            &functions.function_kinds,
            &remaining.regions,
            protocol_check_refusals,
        )?;
        Ok((protocols, clauses, access_views))
    });
    let (checked, clauses, access_views) = match outcome {
        Ok(found) => found,
        Err(found) => {
            unit_refusals.extend(with_deferred(found, refinements.deferred()));
            return Err(unit_refusals);
        }
    };
    let (mut refinements, selected_protocols): (Vec<_>, Vec<_>) =
        finish_refinements(&mut typing, refinements, &checked)
            .into_iter()
            .unzip();
    bind_subjects(&mut refinements, typing.environment);
    if run.policy == ProtocolRefusals::StopAfterRefinements && !protocol_check_refusals.is_empty() {
        return Err(typing.refusals);
    }
    Ok(CheckedStage {
        protocols: Protocols {
            checked_protocols: checked.checked,
            protocol_bindings: checked.bindings,
            protocol_places: checked.places,
            access_views,
            refinements,
            selected_protocols,
        },
        clauses,
        refusals: typing.refusals,
        unit_refusals,
    })
}

/// The refinements whose abstract side is a model.
fn check_model_refinements<'a>(
    typing: &mut Typing<'a, '_>,
    refinements: &mut Refinements<'a>,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    // The defects of the `refinement_internals` value are reported
    // whatever the support set says and whatever else the stage refuses.
    for (owner, defect) in &refinements.lists.defects {
        typing.refusals.push(SemanticCheckRefusal {
            location: Location::root(Origin::Expression),
            cause: Box::new(CheckCause::Refinement(Edge::new(RefinementRefusal {
                refinement: owner.clone().unwrap_or_default(),
                span: Span { start: 0, end: 0 },
                cause: RefinementCause::InternalList(defect.clone()),
            }))),
        });
    }
    let unit = typing.unit;
    for (index, refinement) in unit.refinements.iter().enumerate() {
        if !is_protocol_subject(refinement) {
            refinements.check_one(typing, index, refinement, &[], false)?;
        }
    }
    Ok(())
}

/// Decide whether the refusals found ahead of the protocol clauses end the
/// check. Returns the clauses the check goes on with and the refusals kept
/// on the unit.
#[implements("FR-503-AC-6")]
fn gate<'a>(
    typing: &mut Typing<'a, '_>,
    refinements: &mut Refinements<'a>,
    mut clauses: Clauses,
) -> Result<(GatedClauses, Vec<SemanticCheckRefusal>), Vec<SemanticCheckRefusal>> {
    let mut unit_refusals = Vec::new();
    // A protocol subject's own refusals are reported with the unit's
    // other refusals, whichever stage stops the unit before its clause is
    // checked (FR-136-AC-8).
    if typing.refusals.is_empty() {
        return Ok((GatedClauses(clauses), unit_refusals));
    }
    // FR-136: even though the unit cannot check protocol clauses,
    // protocol-abstract refinements still check their model-only
    // headers and rows. Their abstract protocol name is unresolved
    // only because clause checking is deferred, so suppress that
    // one refusal until the normal protocol pass can resolve it.
    let unit = typing.unit;
    for (index, refinement) in unit.refinements.iter().enumerate() {
        if is_protocol_subject(refinement) {
            refinements.check_one(typing, index, refinement, &[], true)?;
        }
    }
    if typing.run.policy != ProtocolRefusals::KeepIndependent(StateClauseRefusals::KeepOnUnit)
        || !typing
            .refusals
            .iter()
            .all(|refusal| matches!(refusal.location.origin, Origin::StateClause { .. }))
    {
        return Err(std::mem::take(&mut typing.refusals));
    }
    unit_refusals.append(&mut typing.refusals);
    // The continuation graph is only used to finish independent
    // protocol checks. Do not carry a refused clause without its
    // typed/lowered counterpart into requirement keying below.
    // The package is refused at the unit boundary, so omitting
    // these clauses from this temporary graph cannot emit them.
    clauses.state_clause_forms.clear();
    clauses.typed_clauses.clear();
    Ok((GatedClauses(clauses), unit_refusals))
}

/// FR-220: the model's views, for the symbolic footprints the access
/// classification of a protocol's `parallel` attempts reads.
fn access_views(
    unit: &Declarations,
    model_inputs: Option<&ModelInputs>,
) -> Option<Vec<EffectiveView>> {
    model_inputs
        .filter(|_| {
            unit.protocols.iter().any(|protocol| {
                !protocol.parallels.is_empty()
                    || protocol
                        .attempts
                        .iter()
                        .any(|attempt| attempt.ordering.is_some())
            })
        })
        .map(|(selected, _, _)| selected.iter().map(|model| model.view.clone()).collect())
}

/// The selected models, their spellings and the normalization meter.
type ModelInputs = (
    Vec<crate::model::intake::SelectedModel>,
    BTreeMap<String, String>,
    crate::model::accounting::NormalizationMeter,
);

/// Run the model conformance stage, then complete the staged type admission.
fn admit_model_types(
    model_inputs: Option<ModelInputs>,
    mut pending_types: Option<std::cell::RefCell<PendingTypeEnvironment<'_>>>,
    models: &[AdmittedModel],
    clauses: &Clauses,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<(), Vec<SemanticCheckRefusal>> {
    let refusal = |cause| SemanticCheckRefusal {
        location: root(Origin::Expression),
        cause: Box::new(cause),
    };
    if let Some((selected, _, mut model_meter)) = model_inputs {
        model_conformance::check(
            &selected,
            &mut model_meter,
            models,
            &clauses.state_clause_forms,
            &clauses.typed_clauses,
            pending_types.as_mut().map(std::cell::RefCell::get_mut),
            exact,
        )
        .map_err(|denial| match denial {
            model_conformance::StageDenial::Pending(failure) => {
                vec![refusal(pending_refusal(failure))]
            }
            model_conformance::StageDenial::MissingModel(identity) => {
                vec![refusal(CheckCause::InternalFault(Box::new(
                    KeyFault::MissingAdmittedModel(identity),
                )))]
            }
            model_conformance::StageDenial::Incomplete(incomplete) => {
                vec![refusal(CheckCause::ModelIncomplete(incomplete))]
            }
            model_conformance::StageDenial::Stopped(stop) => {
                vec![refusal(CheckCause::Stopped(stop))]
            }
            model_conformance::StageDenial::Refused(failures) => failures
                .into_iter()
                .map(|failure| refusal(CheckCause::ModelConformance(Box::new(failure))))
                .collect(),
        })?;
    }
    // FR-110: the staged type admission completes only after the
    // conformance stage found every model redefinition conforming, and
    // before dispatch linking or sealing.
    if let Some(pending) = pending_types.map(std::cell::RefCell::into_inner) {
        pending
            .complete()
            .map_err(|failure| vec![refusal(type_admission(failure))])?;
    }
    Ok(())
}

/// The unit's declarations a `requires temporal` name resolves among, each
/// other kind by its keyword (FR-218 "Requirements").
fn unit_declarations<'u>(
    unit: &'u Declarations,
    scope: &'u Scope,
    clauses: &'u Clauses,
    function_kinds: &'u [(String, fsl_forms::DeclarationKind)],
) -> protocol_requirement::UnitDeclarations<'u> {
    use filament_semantic_value::temporal::StateClauseKind;
    use protocol_requirement::UnitDeclarationKind;
    protocol_requirement::UnitDeclarations::new(
        &unit.temporal_clauses,
        &unit.protocols,
        clauses
            .state_clause_forms
            .iter()
            .map(|clause| {
                (
                    clause.name.as_str(),
                    UnitDeclarationKind::Other(match clause.kind {
                        StateClauseKind::Invariant => "invariant",
                        StateClauseKind::Constraint => "constraint",
                        StateClauseKind::Precondition => "pre",
                        StateClauseKind::Postcondition => "post",
                    }),
                )
            })
            .chain(
                function_kinds
                    .iter()
                    .map(|(name, kind)| (name.as_str(), UnitDeclarationKind::Callable(*kind))),
            )
            .chain(unit.terminals.iter().map(|terminal| {
                (
                    terminal.name.as_str(),
                    UnitDeclarationKind::Other("terminal"),
                )
            }))
            .chain(unit.state_graph_claims.iter().map(|claim| {
                (
                    claim.form.name.name.as_str(),
                    UnitDeclarationKind::Other("claim"),
                )
            }))
            .chain(unit.native_names.iter().map(|name| {
                (
                    name.as_str(),
                    UnitDeclarationKind::Other("dimension or unit"),
                )
            }))
            .chain(
                scope
                    .type_names()
                    .map(|name| (name, UnitDeclarationKind::Other("type"))),
            ),
    )
}

/// Check each protocol clause, then the refinements whose abstract side is a
/// protocol subject.
///
/// FR-113: each protocol declaration's scoped anchors are resolved through
/// its nested control scopes (`check::protocol_clause`), and its binders
/// checked against the package's own aliases and native declarations for the
/// no-shadowing rule. FR-114: each `attempt`'s own `contracts` list is bound
/// against its already-resolved operation and the unit's own checked state
/// clauses. Independent of every other declaration kind otherwise: a
/// protocol's own content is checked from its own form alone. Once those
/// pass and the control tree and its causal edges compile (FR-218), the rest
/// is checked, and any construct no checker reads yet is refused
/// `unsupported_construct`/`not-yet-implemented` (a `predicate` join). A
/// protocol compiles only when every part is checked.
fn check_protocols<'a>(
    typing: &mut Typing<'a, '_>,
    refinements: &mut Refinements<'a>,
    clauses: &Clauses,
    function_kinds: &[(String, fsl_forms::DeclarationKind)],
    regions: &DeclarationRegions,
    protocol_check_refusals: &mut Vec<ProtocolCheckRefusal>,
) -> Result<CheckedClauses<'a>, Vec<SemanticCheckRefusal>> {
    let unit = typing.unit;
    let environment = typing.environment;
    let context = ClauseContext {
        unit_declarations: unit_declarations(unit, &environment.scope, clauses, function_kinds),
        state_clause_forms: &clauses.state_clause_forms,
        profile: environment
            .protocol_profile
            .as_ref()
            .map(|definition| definition.identity.as_str()),
        temporal_aliases: unit
            .profile_selections
            .iter()
            .filter_map(|selection| {
                Some((
                    selection.selection.alias.as_str(),
                    crate::check::temporal_profile_from_identity(&selection.selection.identity)?,
                ))
            })
            .collect(),
        regions,
    };
    let mut found = CheckedClauses::default();
    let mut names = ProtocolNames::default();
    for (index, protocol) in unit.protocols.iter().enumerate() {
        check_protocol(
            typing,
            &context,
            index,
            protocol,
            &mut names,
            &mut found,
            protocol_check_refusals,
        );
        if typing.run.cancel.tripped().is_some() {
            let mut cancelled = std::mem::take(&mut typing.refusals);
            cancelled.extend(
                std::mem::take(protocol_check_refusals)
                    .into_iter()
                    .flat_map(|result| result.refusals),
            );
            return Err(cancelled);
        }
    }
    name_refused_dependencies(protocol_check_refusals);
    // FR-147: the refinements whose abstract side is a protocol subject,
    // now that every protocol clause of the unit is checked (FR-136
    // "Order of the checks"). A clause refused by its own checks
    // reported its refusals; the refinement that names it reports none
    // for it and gives no `RefinementDraft`.
    let views = found.views(&unit.protocols);
    for (index, refinement) in unit.refinements.iter().enumerate() {
        if is_protocol_subject(refinement) {
            refinements.check_one(typing, index, refinement, &views, false)?;
        }
    }
    drop(views);
    Ok(found)
}

/// Check one protocol clause, adding it to `found` or its refusals to
/// `protocol_check_refusals`.
fn check_protocol<'a>(
    typing: &mut Typing<'a, '_>,
    context: &ClauseContext<'_>,
    index: usize,
    protocol: &'a ProtocolDeclarationForm,
    names: &mut ProtocolNames<'a>,
    found: &mut CheckedClauses<'a>,
    protocol_check_refusals: &mut Vec<ProtocolCheckRefusal>,
) {
    let unit = typing.unit;
    let environment = typing.environment;
    let refusals_before = typing.refusals.len();
    names.declare(protocol, &mut typing.refusals);
    let profile_refusals =
        protocol_clause::profile_uses(protocol, &unit.alias_names, &unit.profile_selections);
    let attempts = unit
        .protocol_attempts
        .get(index)
        .map_or(&[][..], Vec::as_slice);
    let anchored = protocol_clause::check(
        protocol,
        &unit.alias_names,
        &unit.native_names,
        &environment.scope,
        &environment.signatures,
        &context.unit_declarations,
        attempts,
        context.state_clause_forms,
        protocol_clause::Selections {
            protocol: context.profile,
            temporal: &context.temporal_aliases,
            profiles: &unit.profile_selections,
        },
        crate::check::exact_ops::Exact::new(
            typing.budget.contract_exec.bounds(),
            typing.budget.contract_exec.storage(),
        ),
    );
    // FR-381: the protocol's activation, captures and compensation
    // templates, through the clause checker over the names each
    // stage may read.
    let location = root(Origin::Expression);
    let declarations = typing.declarations(&location, unit.source_owners.get(&protocol.name.name));
    let obligations = {
        let mut obligation_cx = typing
            .context(&declarations)
            .with_source_owner(unit.source_owners.get(&protocol.name.name).cloned());
        protocol_obligation::check(
            protocol,
            anchored.as_ref().ok().map(|(checked, _)| checked),
            context.profile,
            &context.temporal_aliases,
            &declarations,
            &mut obligation_cx,
        )
    };
    let refused = |refusals| ProtocolCheckRefusal {
        declaration: protocol.name.name.clone(),
        source_index: index,
        declaration_span: protocol.name.span,
        refusals,
    };
    match anchored {
        Ok((mut checked, bound)) => {
            typing
                .refusals
                .extend(profile_refusals.into_iter().map(|(_, refusal)| refusal));
            let content_refused =
                check_declared_parts(typing, context, index, protocol, &mut checked);
            take_obligations(typing, obligations, content_refused, &mut checked);
            check_slots(
                typing,
                context,
                protocol,
                &mut checked,
                &bound,
                &declarations,
                content_refused,
            );
            check_controls(
                typing,
                protocol,
                &mut checked,
                &declarations,
                context.profile,
            );
            if typing.refusals.len() > refusals_before {
                found.refused.insert(protocol.name.name.as_str());
                protocol_check_refusals.push(refused(typing.refusals.split_off(refusals_before)));
                found.places.push(None);
            } else {
                found.bindings.push(bound);
                found.places.push(Some(found.checked.len()));
                found.checked.push(checked);
            }
        }
        Err(protocol_refusals) => {
            found.places.push(None);
            let mut owned_refusals: Vec<SemanticCheckRefusal> = profile_refusals
                .into_iter()
                .map(|(_, refusal)| refusal)
                .collect();
            owned_refusals.extend(protocol_refusals);
            if let protocol_obligation::Obligations::Refused(obligation_refusals) = obligations {
                owned_refusals.extend(obligation_refusals);
            }
            protocol_check_refusals.push(refused(owned_refusals));
        }
    }
}

/// The anchored clause's content, requirements, memory and relationships.
/// Returns whether the content refused.
fn check_declared_parts(
    typing: &mut Typing<'_, '_>,
    context: &ClauseContext<'_>,
    index: usize,
    protocol: &ProtocolDeclarationForm,
    checked: &mut protocol_clause::ProtocolDraft,
) -> bool {
    let unit = typing.unit;
    let environment = typing.environment;
    let exec = &typing.budget.contract_exec;
    let exact = crate::check::exact_ops::Exact::new(exec.bounds(), exec.storage());
    let refusals = &mut typing.refusals;
    let content = protocol_clause::content(
        protocol,
        &unit.alias_names,
        &environment.scope,
        &environment.models,
        exact,
    );
    let content_refused = !content.is_empty();
    refusals.extend(content);
    match protocol_requirement::check(
        index,
        &unit.protocols,
        &unit.temporal_clauses,
        &context.unit_declarations,
    ) {
        Ok(found) => (checked.requirements, checked.requirement_sites) = found,
        Err(requirement_refusals) => refusals.extend(requirement_refusals),
    }
    match protocol_memory::check_models(protocol, &checked.controls) {
        Ok(memory) => checked.memory = memory,
        Err(memory_refusals) => {
            refusals.extend(memory_refusals.into_iter().map(|(_, refusal)| refusal))
        }
    }
    let relationships =
        protocol_relationship::check(protocol, &environment.models, &environment.scope, exact);
    match relationships {
        Ok(found) => (checked.relationships, checked.relationship_spans) = found,
        Err(relationship_refusals) => refusals.extend(
            relationship_refusals
                .into_iter()
                .map(|(_, refusal)| refusal),
        ),
    }
    content_refused
}

/// Put the checked obligations on the clause.
fn take_obligations(
    typing: &mut Typing<'_, '_>,
    obligations: protocol_obligation::Obligations,
    content_refused: bool,
    checked: &mut protocol_clause::ProtocolDraft,
) {
    match obligations {
        protocol_obligation::Obligations::Checked(checked_obligations, used) => {
            let protocol_obligation::ObligationsChecked {
                obligations,
                compensation_spans,
                formed_units,
            } = *checked_obligations;
            checked.obligations = obligations;
            checked.compensation_spans = compensation_spans;
            checked.obligation_units = formed_units;
            typing.budget.nodes_used = used;
        }
        protocol_obligation::Obligations::Refused(obligation_refusals) => {
            typing.refusals.extend(obligation_refusals);
        }
        // `content` refuses a declared type that does not
        // resolve; with none refused the protocol would be
        // compiled without its obligations.
        protocol_obligation::Obligations::Unresolved if !content_refused => {
            typing
                .refusals
                .push(protocol_obligation::unresolved_fault());
        }
        protocol_obligation::Obligations::Unresolved => {}
    }
}

/// FR-218: every slot of the `run` tree and `finish`, over the binders
/// readable at it, after the obligations' node total.
fn check_slots<'d>(
    typing: &mut Typing<'_, '_>,
    context: &ClauseContext<'_>,
    protocol: &ProtocolDeclarationForm,
    checked: &mut protocol_clause::ProtocolDraft,
    bound: &[protocol_clause::BoundAttempt],
    declarations: &state_clause::ClauseDeclarations<'d>,
    content_refused: bool,
) {
    let unit = typing.unit;
    let slot_declarations = state_clause::ClauseDeclarations {
        nodes_used: typing.budget.nodes_used,
        ..declarations.at()
    };
    let slots = {
        let mut slot_cx = typing
            .context(&slot_declarations)
            .with_source_owner(unit.source_owners.get(&protocol.name.name).cloned());
        protocol_slots::check(
            protocol,
            checked,
            bound,
            &slot_declarations,
            &mut slot_cx,
            context.regions,
            context.profile,
            &unit.profile_selections,
        )
    };
    match slots {
        protocol_slots::Slots::Checked(slots, used) => {
            checked.slots = *slots;
            typing.budget.nodes_used = used;
        }
        protocol_slots::Slots::Refused(slot_refusals) => {
            typing.refusals.extend(slot_refusals);
        }
        // `content` refuses a binder type that does not
        // resolve and an owner that is no role; with none
        // refused the protocol would be compiled without
        // its slots.
        protocol_slots::Slots::Unresolved if !content_refused => {
            typing
                .refusals
                .push(protocol_obligation::unresolved_fault());
        }
        protocol_slots::Slots::Unresolved => {}
    }
}

/// FR-218: the protocol's channels, joins and `terminal`/`scheduling`
/// members.
fn check_controls(
    typing: &mut Typing<'_, '_>,
    protocol: &ProtocolDeclarationForm,
    checked: &mut protocol_clause::ProtocolDraft,
    declarations: &state_clause::ClauseDeclarations<'_>,
    profile: Option<&str>,
) {
    let unit = typing.unit;
    let environment = typing.environment;
    let control_declarations = state_clause::ClauseDeclarations {
        nodes_used: typing.budget.nodes_used,
        ..declarations.at()
    };
    let controls = {
        let mut control_cx = typing
            .context(&control_declarations)
            .with_source_owner(unit.source_owners.get(&protocol.name.name).cloned());
        protocol_controls::check(
            protocol,
            &unit.alias_names,
            &checked.relationships,
            &checked.roles,
            &environment.models,
            &control_declarations,
            &mut control_cx,
            profile,
        )
    };
    match controls {
        Ok((channels, spans, used)) => {
            checked.channels = channels;
            checked.channel_spans = spans;
            checked.owners = protocol_clause::owners(protocol, checked);
            typing.budget.nodes_used = used;
        }
        Err(control_refusals) => typing.refusals.extend(control_refusals),
    }
}

/// Rewrite a predicate join naming a protocol that was refused: it is a
/// consequence of that refusal, not an ill-typed join target. Keep both the
/// missing-name reference locus and the target's original typed refusal pair
/// in the structured cause.
fn name_refused_dependencies(protocol_check_refusals: &mut [ProtocolCheckRefusal]) {
    let refused_protocol_causes: BTreeMap<String, _> = protocol_check_refusals
        .iter()
        .filter_map(|result| {
            let refusal = result.refusals.first()?;
            Some((
                result.declaration.clone(),
                (refusal.cause.code(), refusal.cause.cause()?),
            ))
        })
        .collect();
    for result in protocol_check_refusals.iter_mut() {
        for refusal in &mut result.refusals {
            let CheckCause::ProtocolAnchor(cause) = refusal.cause.as_ref() else {
                continue;
            };
            let ProtocolAnchorCause::JoinFunctionKind { function, span, .. } = cause.as_ref()
            else {
                continue;
            };
            let Some((code, dependency_cause)) =
                refused_protocol_causes.get(function.as_str()).copied()
            else {
                continue;
            };
            *refusal.cause =
                CheckCause::ProtocolAnchor(Edge::new(ProtocolAnchorCause::RefusedDependency {
                    function: function.clone(),
                    refused_dependency: Box::new(RefusedProtocolDependency {
                        declaration: function.clone(),
                        code,
                        cause: dependency_cause,
                    }),
                    consequence: true,
                    span: *span,
                }));
        }
    }
}

/// Complete the refinements that waited for a clause, and catalog the
/// clauses of those that select none. Returns each checked refinement with
/// the clause its rows select, in source order.
///
/// FR-136 "Order of the checks": a refinement over a concrete protocol has
/// its rows resolved and its step classes covered now that the clause is
/// checked. A refused clause reports its own refusals alone, and the
/// refinement none beyond those it already found.
fn finish_refinements<'a>(
    typing: &mut Typing<'a, '_>,
    refinements: Refinements<'a>,
    found: &CheckedClauses<'_>,
) -> Vec<(RefinementDraft, Option<refinement::SelectedProtocol>)> {
    let unit = typing.unit;
    let Refinements {
        lists: _,
        mut slots,
        pending,
    } = refinements;
    let mut selected_protocols: Vec<Option<refinement::SelectedProtocol>> =
        std::iter::repeat_with(|| None).take(slots.len()).collect();
    let views = found.views(&unit.protocols);
    for (slot, pending) in pending {
        let index = pending.protocol();
        // A declared protocol has a place exactly when its clause was not
        // refused.
        let clause = found
            .places
            .get(index)
            .copied()
            .flatten()
            .and_then(|place| {
                Some(refinement::ProtocolClause {
                    form: unit.protocols.get(index)?,
                    checked: found.checked.get(place)?,
                    attempts: found.bindings.get(place)?,
                })
            });
        let location = Location::root(Origin::Expression);
        let declarations = typing.declarations(&location, None);
        let (completed, used) = {
            let mut contract_cx = typing.context(&declarations);
            pending.complete(clause.as_ref(), &views, &declarations, &mut contract_cx)
        };
        typing.budget.nodes_used = used;
        match completed {
            Ok((checked, selected)) => {
                slots[slot] = Some(checked);
                selected_protocols[slot] = Some(selected);
            }
            Err(refused) => typing.refusals.extend(refused),
        }
    }
    // FR-375: a model-abstract refinement whose rows select no protocol
    // was checked before any clause; its catalog takes the clauses over
    // its concrete model now.
    let location = Location::root(Origin::Expression);
    let declarations = typing.declarations(&location, None);
    for (checked, selected) in slots.iter_mut().zip(&selected_protocols) {
        let Some(checked) = checked.as_mut().filter(|_| selected.is_none()) else {
            continue;
        };
        let exec = &typing.budget.contract_exec;
        let exact = crate::check::exact_ops::Exact::new(exec.bounds(), exec.storage());
        match checked.catalog_concrete_protocols(&declarations, &views, exact) {
            Ok(()) => {}
            Err(refinement::CatalogFailure::Fault(fault)) => {
                typing.refusals.push(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        fault,
                    )))),
                });
            }
            Err(refinement::CatalogFailure::Stopped(stop)) => {
                typing
                    .refusals
                    .push(crate::check::stage_exec::stop_refusal(&location, &stop));
            }
        }
    }
    slots
        .into_iter()
        .zip(selected_protocols)
        .filter_map(|(checked, selected)| Some((checked?, selected)))
        .collect()
}

/// Name each refinement's package, model versions and subject nodes.
fn bind_subjects(refinements: &mut [RefinementDraft], environment: &Environment) {
    let roots = &environment.model_roots;
    let root_of = |selection: &DomainPackageRef| {
        roots
            .model_selections
            .iter()
            .position(|held| held.identity == selection.identity)
            .and_then(|index| roots.model_roots.get(index).cloned())
    };
    for checked in refinements {
        checked.package_name = Some(environment.package_name.clone());
        checked.abstract_model_version = environment
            .model_versions
            .get(&checked.abstract_model_selection().identity)
            .cloned();
        checked.concrete_model_version = environment
            .model_versions
            .get(&checked.concrete_model_selection().identity)
            .cloned();
        // FSpec FR-375: the refinement's subjects are the selected model
        // packages' `model_root` nodes, of the packages its own unit
        // selects (FR-480 "Selections and imports").
        checked.abstract_subject_node = root_of(checked.abstract_model_selection());
        checked.concrete_subject_node = root_of(checked.concrete_model_selection());
    }
}
