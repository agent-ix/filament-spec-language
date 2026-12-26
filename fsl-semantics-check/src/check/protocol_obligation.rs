// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-381: the `ProtocolClause` family's S3 check of a protocol's
//! `activation`, its captures and its `compensate` templates (ADR-012 §12.2
//! Check row), and FR-218's role model rule.
//!
//! Each expression is checked through the one clause checker (FR-104) over
//! the names its stage may read and no others. A stage is one row of
//! FR-381's table ([`ObligationStage`]); the names it reads are bound as the
//! typer's parameters, so a name outside the row resolves to nothing and the
//! refusal is classified as FR-381 states ([`ReadClass`]): `forward` for a
//! capture written later in the same stage or the capture itself, `foreign`
//! for a name another template declares, `stage` for a name that exists but
//! that the stage may not read and `unbound` for a name nothing declares.
//! The protocol's `over` input is bound in every stage and refused by the
//! stages that bar model state, so that rule has precedence over the table.
//!
//! A refusal inside one template does not stop the other templates, the
//! captures or the activation from being checked, and the refusals come
//! back in source order.

use crate::check::node_walk::NodeWalk;
use crate::check::Edge;
use filament_checked::model::operation::ClauseOperation;
use filament_checked::model::protocol::CaptureOwner;
use filament_checked::model::protocol::CaptureStage;
use filament_checked::node::NodeKind;
mod cause;
#[cfg(all(test, not(feature = "test-heavy")))]
mod tests;

pub use cause::{ObligationCause, ObligationOwner, ObligationStage, ReadClass};

use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{IllTypedCause, Stop, ValueType};
use filament_semantic_value::declaration::CompositeShape;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::temporal::StateClauseKind;
use fsl_forms::{
    ActivationForm, AnchorSite, BinderKind, CaptureForm, ClauseKind, CompensationCommit,
    CompensationForm, DeclaredName, ExprNode, ExpressionForm, IntervalUpper,
    ProtocolDeclarationForm, TypeForm, TypeFormHead,
};
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::check::{
    bind_parameters, reserved_slot_refusal, NamedScope, Scope, StateContext, Typer,
};
use super::exact_ops::Exact;
use super::facts::Definedness;
use super::lookup::{step, RecordBinders};
use super::stage_exec::StageExec;
use super::lowering::{protocol_location, ProtocolSite};
use crate::check::observations_of;
use super::protocol_clause::{Dominance, ProtocolDraft};
use super::refusal::{CheckCause, KeyFault, SemanticCheckRefusal};
use super::state_clause::{population_of, ClauseDeclarations};
use super::type_form::resolve_form;
use crate::family::CheckContext;
use filament_checked::construct;
use filament_checked::model::observation::Observation;
use filament_checked::model::operation::OperationLookup;
use filament_checked::model::protocol::{
    CheckedActivation, CheckedCapture, CheckedCommit, CheckedCompensation,
    CheckedObligations, ProtocolNodeId,
};
use filament_checked::model::temporal::TemporalProfile;
use filament_checked::CheckedBody;

/// A slot no local carries: a protocol has no `self`, so a `self` written in
/// one of its expressions finds no binding.
const NO_SLOT: usize = usize::MAX;

/// The provider obligations of one protocol with the FSL-only facts that go
/// with them.
pub(crate) struct ObligationsChecked {
    pub(crate) obligations: CheckedObligations,
    /// The span of each compensation template, in `obligations` order.
    pub(crate) compensation_spans: Vec<Span>,
    /// The units the obligations' bodies formed.
    pub(crate) formed_units: filament_semantic_value::quantity::UnitTable,
}

/// What [`check`] found.
pub(crate) enum Obligations {
    /// Every obligation checked, with the package's running node total.
    Checked(Box<ObligationsChecked>, u64),
    /// Refusals, in source order.
    Refused(Vec<SemanticCheckRefusal>),
    /// A declared type did not resolve. The binder-type check of
    /// `protocol_clause::content` refuses it, so there is nothing to add.
    Unresolved,
}

/// The types of the names a protocol declares, resolved once. A form that
/// does not resolve is `None`: its refusal is `content`'s.
struct Types {
    input: Option<(String, ValueType)>,
    activation: Option<(String, ValueType)>,
    captures: Vec<Option<ValueType>>,
    templates: Vec<TemplateTypes>,
}

struct TemplateTypes {
    forward: Option<ValueType>,
    trigger: Option<ValueType>,
    earlier: Option<ValueType>,
    later: Option<ValueType>,
    recovery: Option<ValueType>,
    registration: Vec<Option<ValueType>>,
    activation: Vec<Option<ValueType>>,
}

/// One template with its resolved types.
#[derive(Clone, Copy)]
struct Template<'t> {
    index: usize,
    form: &'t CompensationForm,
    types: &'t TemplateTypes,
}

/// Every name a protocol declares, by who declares it, so a refused read is
/// classified (FR-381 "Names a stage may read").
struct Universe {
    protocol: BTreeSet<String>,
    templates: Vec<BTreeSet<String>>,
    nodes: BTreeSet<String>,
}

impl Universe {
    fn of(protocol: &ProtocolDeclarationForm) -> Self {
        let mut names: BTreeSet<String> = protocol
            .binders
            .iter()
            .filter(|binder| binder.kind == BinderKind::Input)
            .map(|binder| binder.name.name.clone())
            .collect();
        if let ActivationForm::Each { parameter, .. } = &protocol.activation {
            names.insert(parameter.name.name.clone());
        }
        names.extend(
            protocol
                .captures
                .iter()
                .map(|capture| capture.parameter.name.name.clone()),
        );
        let templates: Vec<BTreeSet<String>> = protocol
            .compensations
            .iter()
            .map(|template| {
                [
                    &template.forward,
                    &template.trigger,
                    &template.retry.earlier,
                    &template.retry.later,
                    &template.recover.binder,
                ]
                .into_iter()
                .map(|binder| binder.name.name.clone())
                .chain(
                    template
                        .registration_captures
                        .iter()
                        .chain(&template.activation_captures)
                        .map(|capture| capture.parameter.name.name.clone()),
                )
                .collect::<BTreeSet<String>>()
            })
            .collect();
        let nodes = protocol
            .binders
            .iter()
            .filter(|binder| binder.kind == BinderKind::RecordBinder)
            .map(|binder| binder.name.name.clone())
            .collect();
        Self {
            protocol: names,
            templates,
            nodes,
        }
    }

    /// Why `site` may not read `name`.
    fn classify(&self, name: &str, site: &Site) -> ReadClass {
        if site.later.iter().any(|later| later == name) {
            return ReadClass::Forward;
        }
        let foreign = self
            .templates
            .iter()
            .enumerate()
            .any(|(index, names)| Some(index) != site.template && names.contains(name));
        if foreign {
            return ReadClass::Foreign;
        }
        let own = site
            .template
            .and_then(|index| self.templates.get(index))
            .is_some_and(|names| names.contains(name));
        if own || self.protocol.contains(name) || self.nodes.contains(name) {
            ReadClass::Stage
        } else {
            ReadClass::Unbound
        }
    }
}

/// One expression's reading context: its stage, its owner and the names it
/// may read, in slot order.
struct Site {
    stage: ObligationStage,
    owner: ObligationOwner,
    template: Option<usize>,
    bound: Vec<(String, ValueType)>,
    /// The slot of the `over` input among `bound`.
    input: Option<usize>,
    /// The captures of this stage written at or after the one being
    /// checked.
    later: Vec<String>,
    /// The root location the expression's tree is rooted at, where the
    /// expression is lowered into a node of its own (FR-096); `None` keeps
    /// the clause location.
    location: Option<Location>,
}

impl Site {
    /// Bind `name` at a copy of `value_type`, made under `exact`.
    fn bind(
        &mut self,
        name: &str,
        value_type: &Option<ValueType>,
        exact: Exact<'_>,
    ) -> Result<(), Stop> {
        if let Some(value_type) = value_type {
            let copy = value_type.checked_copy(exact.bounds(), exact.storage())?;
            self.bound.push((name.to_owned(), copy));
        }
        Ok(())
    }

    fn bind_pair(&mut self, pair: &Option<(String, ValueType)>, exact: Exact<'_>) -> Result<(), Stop> {
        if let Some((name, value_type)) = pair {
            let copy = value_type.checked_copy(exact.bounds(), exact.storage())?;
            self.bound.push((name.clone(), copy));
        }
        Ok(())
    }

    fn bind_input(&mut self, input: &Option<(String, ValueType)>, exact: Exact<'_>) -> Result<(), Stop> {
        if input.is_some() {
            self.input = Some(self.bound.len());
        }
        self.bind_pair(input, exact)
    }
}

/// What an expression is checked against.
#[derive(Clone, Copy)]
pub(super) enum Goal<'g> {
    /// A Boolean guard, relation or predicate.
    Boolean,
    /// A capture's initializer, against the type the capture declares.
    Declared {
        capture: &'g str,
        declared: &'g ValueType,
    },
    /// No expectation: the expression's own type.
    Infer,
}

/// Checks `protocol`'s roles' obligations: its activation, captures and
/// templates (FR-381). `anchors` is the protocol's resolved scoped anchors,
/// control tree and edge relation when FR-113 resolved them all; the effect
/// and commit nodes of a template and the commit's dominance come from
/// them, so without them those are not checked. `profile` is the selected
/// protocol profile's identity, which a dominance refusal names.
pub(crate) fn check<'a>(
    protocol: &ProtocolDeclarationForm,
    anchors: Option<&ProtocolDraft>,
    profile: Option<&str>,
    temporal: &[(&str, TemporalProfile)],
    declarations: &ClauseDeclarations<'a>,
    cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
) -> Obligations {
    let exec = StageExec::checking(
        &declarations.checking_limits,
        declarations.cancel.cloned().unwrap_or_default(),
    );
    let mut checker = Checker {
        protocol,
        anchors,
        profile,
        temporal,
        input: declarations,
        exec: &exec,
        universe: Universe::of(protocol),
        nodes: declarations.nodes_used,
        refusals: Vec::new(),
        incomplete: false,
        formed_units: filament_semantic_value::quantity::UnitTable::default(),
        compensation_spans: Vec::new(),
        records: RecordBinders::new(protocol),
        anchor_starts: anchor_starts(protocol),
        dominance: anchors.map(|draft| Dominance::new(protocol, &draft.controls)),
    };
    let mut scope_cx = cx.reborrow(declarations.scope);
    let checked = checker.run(&mut scope_cx);
    checker.finish(checked)
}

fn refusal(cause: ObligationCause) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        // A protocol has no expression tree for a `Location` path to walk;
        // `region::DeclarationRegions::refusal_region` reads the cause's own
        // span, so this `Location` is never resolved.
        location: Location::root(Origin::Expression),
        cause: Box::new(CheckCause::ProtocolObligation(Edge::new(cause))),
    }
}

struct Checker<'c, 'a> {
    protocol: &'c ProtocolDeclarationForm,
    anchors: Option<&'c ProtocolDraft>,
    profile: Option<&'c str>,
    /// The unit's temporal profiles by alias: a template reads its clock
    /// under one of them.
    temporal: &'c [(&'c str, TemporalProfile)],
    input: &'c ClauseDeclarations<'a>,
    /// The bounds and storage the obligations' types are copied and checked
    /// under.
    exec: &'c StageExec,
    universe: Universe,
    nodes: u64,
    refusals: Vec<(Span, SemanticCheckRefusal)>,
    /// Some part did not check and produced no refusal of this checker.
    incomplete: bool,
    formed_units: filament_semantic_value::quantity::UnitTable,
    /// The span of each compensation template checked so far.
    compensation_spans: Vec<Span>,
    records: RecordBinders<'c>,
    /// Each scoped anchor's start and position, by start.
    anchor_starts: Vec<(usize, usize)>,
    /// Commit dominance over the control tree, when the anchors resolved.
    dominance: Option<Dominance<'c>>,
}

/// Each of `protocol`'s scoped anchors as its start and position, by start,
/// to find the anchors inside a form without reading the others.
fn anchor_starts(protocol: &ProtocolDeclarationForm) -> Vec<(usize, usize)> {
    let mut starts: Vec<(usize, usize)> = protocol
        .scoped_anchors
        .iter()
        .inspect(|_| step())
        .enumerate()
        .map(|(position, anchor)| (anchor.anchor.span.start, position))
        .collect();
    starts.sort_unstable();
    starts
}

impl<'c> Checker<'c, '_> {
    fn scope(&self) -> &Scope {
        self.input.scope
    }

    /// The bounds and storage of this protocol's check.
    fn exact(&self) -> Exact<'c> {
        Exact::new(self.exec.bounds(), self.exec.storage())
    }

    /// `value_type` copied under this check's bounds.
    fn copy(&self, value_type: &ValueType) -> Result<ValueType, Stop> {
        let exact = self.exact();
        value_type.checked_copy(exact.bounds(), exact.storage())
    }

    /// Record the kernel stop of an operation this check ran: the stop is
    /// the observed cause of the protocol's refusal.
    fn stopped(&mut self, stop: &Stop) {
        let location = protocol_location(&self.protocol.name.name, ProtocolSite::Declaration);
        self.refusals.push((
            Span { start: 0, end: 0 },
            super::stage_exec::stop_refusal(&location, stop),
        ));
    }

    /// The package scope as the protocol's source unit reads its type names.
    fn types(&self) -> crate::check::check::SourceScope<'_> {
        self.input.scope.for_declaration(&self.protocol.name.name, self.exact())
    }

    fn resolve(&self, form: &TypeForm) -> Option<ValueType> {
        resolve_form(&self.types(), form).ok()
    }

    fn refuse(&mut self, cause: ObligationCause) {
        self.refusals.push((cause.span(), refusal(cause)));
    }

    fn finish(mut self, checked: Option<CheckedObligations>) -> Obligations {
        if !self.refusals.is_empty() {
            self.refusals.sort_by_key(|(span, _)| span.start);
            return Obligations::Refused(
                self.refusals
                    .into_iter()
                    .map(|(_, refusal)| refusal)
                    .collect(),
            );
        }
        match checked {
            Some(checked) if !self.incomplete => Obligations::Checked(
                Box::new(ObligationsChecked {
                    obligations: checked,
                    compensation_spans: self.compensation_spans,
                    formed_units: self.formed_units,
                }),
                self.nodes,
            ),
            Some(_) | None => Obligations::Unresolved,
        }
    }

    fn resolve_types(&self) -> Types {
        let protocol = self.protocol;
        let pair = |name: &str, form: &TypeForm| {
            self.resolve(form)
                .map(|value_type| (name.to_owned(), value_type))
        };
        let captures = |captures: &[CaptureForm]| -> Vec<Option<ValueType>> {
            captures
                .iter()
                .map(|capture| self.resolve(&capture.parameter.value_type))
                .collect()
        };
        Types {
            input: protocol
                .binders
                .iter()
                .find(|binder| binder.kind == BinderKind::Input)
                .and_then(|binder| pair(&binder.name.name, &binder.value_type)),
            activation: match &protocol.activation {
                ActivationForm::Origin => None,
                ActivationForm::Each { parameter, .. } => {
                    pair(&parameter.name.name, &parameter.value_type)
                }
            },
            captures: captures(&protocol.captures),
            templates: protocol
                .compensations
                .iter()
                .map(|template| TemplateTypes {
                    forward: self.resolve(&template.forward.value_type),
                    trigger: self.resolve(&template.trigger.value_type),
                    earlier: self.resolve(&template.retry.earlier.value_type),
                    later: self.resolve(&template.retry.later.value_type),
                    recovery: self.resolve(&template.recover.binder.value_type),
                    registration: captures(&template.registration_captures),
                    activation: captures(&template.activation_captures),
                })
                .collect(),
        }
    }

    /// FR-488: every `over` input, activation parameter, capture, trigger,
    /// forward, retry and recovery binder of the protocol written in the
    /// reserved slot form refuses at its own identifier. Returns whether any
    /// did.
    fn refuse_reserved_slot_names(&mut self) -> bool {
        let protocol = self.protocol;
        let owner = protocol.name.name.as_str();
        let declaration = || protocol_location(owner, ProtocolSite::Declaration);
        let mut names: Vec<(&DeclaredName, Location)> = protocol
            .binders
            .iter()
            .map(|binder| (&binder.name, declaration()))
            .collect();
        if let ActivationForm::Each { parameter, .. } = &protocol.activation {
            names.push((&parameter.name, declaration()));
        }
        names.extend(protocol.captures.iter().map(|capture| {
            let name = &capture.parameter.name;
            (
                name,
                protocol_location(owner, ProtocolSite::Capture(&name.name)),
            )
        }));
        for template in &protocol.compensations {
            let at = || protocol_location(owner, ProtocolSite::Compensation(&template.name.name));
            names.extend(
                [
                    &template.forward.name,
                    &template.trigger.name,
                    &template.retry.earlier.name,
                    &template.retry.later.name,
                    &template.recover.binder.name,
                ]
                .into_iter()
                .chain(
                    template
                        .registration_captures
                        .iter()
                        .chain(&template.activation_captures)
                        .map(|capture| &capture.parameter.name),
                )
                .map(|name| (name, at())),
            );
        }
        let before = self.refusals.len();
        for (name, location) in names {
            if let Some(refusal) = reserved_slot_refusal(&name.name, Some(name.span), &location) {
                self.refusals.push((name.span, refusal));
            }
        }
        self.refusals.len() > before
    }

    fn run(&mut self, cx: &mut CheckContext<'_, Scope>) -> Option<CheckedObligations> {
        let protocol = self.protocol;
        let types = self.resolve_types();
        if self.refuse_reserved_slot_names() {
            return None;
        }

        let activation = self.activation(&types, cx);

        let mut captures = Vec::new();
        for (position, (capture, declared)) in
            protocol.captures.iter().zip(&types.captures).enumerate()
        {
            let Some(site) =
                self.site_or_stop(&types, ObligationStage::ProtocolCapture, None, position)
            else {
                self.incomplete = true;
                continue;
            };
            match self.capture(
                &site,
                capture,
                declared,
                (CaptureStage::Protocol, CaptureOwner::Protocol),
                cx,
            ) {
                Some(checked) => captures.push(checked),
                None => self.incomplete = true,
            }
        }

        let mut compensations = Vec::new();
        for (index, (form, template_types)) in protocol
            .compensations
            .iter()
            .zip(&types.templates)
            .enumerate()
        {
            let template = Template {
                index,
                form,
                types: template_types,
            };
            let before = self.refusals.len();
            match self.template(&types, template, &mut captures, cx) {
                Some(checked) => {
                    compensations.push(checked);
                    self.compensation_spans.push(form.span);
                }
                None if self.refusals.len() == before => self.incomplete = true,
                None => {}
            }
        }

        Some(construct::checked_obligations(
            activation?,
            captures,
            compensations,
        ))
    }

    /// The names `stage` may read in `template`, at capture `position` for a
    /// capture stage (FR-381 "Names a stage may read").
    fn site(
        &self,
        types: &Types,
        stage: ObligationStage,
        template: Option<Template<'_>>,
        position: usize,
    ) -> Result<Site, Stop> {
        let protocol = self.protocol;
        let exact = self.exact();
        let owner = template.map_or(ObligationOwner::Protocol, |template| {
            ObligationOwner::Compensation(template.form.name.name.clone())
        });
        let mut site = Site {
            stage,
            owner,
            template: template.map(|template| template.index),
            bound: Vec::new(),
            input: None,
            later: Vec::new(),
            location: None,
        };
        let protocol_captures = |site: &mut Site, count: usize| -> Result<(), Stop> {
            for (capture, declared) in protocol.captures.iter().zip(&types.captures).take(count) {
                site.bind(&capture.parameter.name.name, declared, exact)?;
            }
            Ok(())
        };
        let Some(template) = template else {
            match stage {
                ObligationStage::ProtocolActivation => {
                    site.location = Some(protocol_location(
                        &protocol.name.name,
                        ProtocolSite::ActivationGuard,
                    ));
                    site.bind_pair(&types.activation, exact)?;
                    site.bind_input(&types.input, exact)?;
                }
                ObligationStage::ProtocolCapture => {
                    site.location = protocol.captures.get(position).map(|capture| {
                        protocol_location(
                            &protocol.name.name,
                            ProtocolSite::CaptureInitializer(&capture.parameter.name.name),
                        )
                    });
                    site.bind_input(&types.input, exact)?;
                    site.bind_pair(&types.activation, exact)?;
                    protocol_captures(&mut site, position)?;
                    site.later = protocol
                        .captures
                        .iter()
                        .skip(position)
                        .map(|capture| capture.parameter.name.name.clone())
                        .collect();
                }
                ObligationStage::RegistrationCapture
                | ObligationStage::TriggerGuard
                | ObligationStage::ActivationCapture
                | ObligationStage::Retry
                | ObligationStage::Recovery => {}
            }
            return Ok(site);
        };
        let form = template.form;
        let own = template.types;
        let registration = |site: &mut Site, count: usize| -> Result<(), Stop> {
            for (capture, declared) in form
                .registration_captures
                .iter()
                .zip(&own.registration)
                .take(count)
            {
                site.bind(&capture.parameter.name.name, declared, exact)?;
            }
            Ok(())
        };
        let activation = |site: &mut Site, count: usize| -> Result<(), Stop> {
            for (capture, declared) in form
                .activation_captures
                .iter()
                .zip(&own.activation)
                .take(count)
            {
                site.bind(&capture.parameter.name.name, declared, exact)?;
            }
            Ok(())
        };
        match stage {
            ObligationStage::RegistrationCapture => {
                site.location = Some(protocol_location(
                    &protocol.name.name,
                    ProtocolSite::CompensationBody(
                        &form.name.name,
                        "registration-capture",
                        position,
                    ),
                ));
                site.bind(&form.forward.name.name, &own.forward, exact)?;
                site.bind_input(&types.input, exact)?;
                site.bind_pair(&types.activation, exact)?;
                protocol_captures(&mut site, usize::MAX)?;
                registration(&mut site, position)?;
                site.later = form
                    .registration_captures
                    .iter()
                    .skip(position)
                    .map(|capture| capture.parameter.name.name.clone())
                    .collect();
            }
            ObligationStage::TriggerGuard => {
                site.location = Some(protocol_location(
                    &protocol.name.name,
                    ProtocolSite::CompensationBody(&form.name.name, "trigger-guard", 0),
                ));
                site.bind(&form.trigger.name.name, &own.trigger, exact)?;
                protocol_captures(&mut site, usize::MAX)?;
                registration(&mut site, usize::MAX)?;
                site.bind_input(&types.input, exact)?;
            }
            ObligationStage::ActivationCapture => {
                site.location = Some(protocol_location(
                    &protocol.name.name,
                    ProtocolSite::CompensationBody(&form.name.name, "activation-capture", position),
                ));
                site.bind(&form.trigger.name.name, &own.trigger, exact)?;
                site.bind_input(&types.input, exact)?;
                protocol_captures(&mut site, usize::MAX)?;
                registration(&mut site, usize::MAX)?;
                activation(&mut site, position)?;
                site.later = form
                    .activation_captures
                    .iter()
                    .skip(position)
                    .map(|capture| capture.parameter.name.name.clone())
                    .collect();
            }
            ObligationStage::Retry => {
                site.location = Some(protocol_location(
                    &protocol.name.name,
                    ProtocolSite::CompensationBody(&form.name.name, "retry", 0),
                ));
                site.bind(&form.retry.earlier.name.name, &own.earlier, exact)?;
                site.bind(&form.retry.later.name.name, &own.later, exact)?;
                protocol_captures(&mut site, usize::MAX)?;
                registration(&mut site, usize::MAX)?;
                activation(&mut site, usize::MAX)?;
                site.bind_input(&types.input, exact)?;
            }
            ObligationStage::Recovery => {
                site.location = Some(protocol_location(
                    &protocol.name.name,
                    ProtocolSite::CompensationBody(&form.name.name, "recovery", 0),
                ));
                site.bind(&form.recover.binder.name.name, &own.recovery, exact)?;
                protocol_captures(&mut site, usize::MAX)?;
                registration(&mut site, usize::MAX)?;
                activation(&mut site, usize::MAX)?;
                site.bind_input(&types.input, exact)?;
            }
            ObligationStage::ProtocolActivation | ObligationStage::ProtocolCapture => {}
        }
        Ok(site)
    }

    /// [`Self::site`], a stop recorded as this check's refusal.
    fn site_or_stop(
        &mut self,
        types: &Types,
        stage: ObligationStage,
        template: Option<Template<'_>>,
        position: usize,
    ) -> Option<Site> {
        match self.site(types, stage, template, position) {
            Ok(site) => Some(site),
            Err(stop) => {
                self.stopped(&stop);
                None
            }
        }
    }

    fn activation(
        &mut self,
        types: &Types,
        cx: &mut CheckContext<'_, Scope>,
    ) -> Option<CheckedActivation> {
        let protocol = self.protocol;
        let ActivationForm::Each { parameter, when } = &protocol.activation else {
            return Some(CheckedActivation::Origin);
        };
        let guard = match when {
            None => Some((None, Vec::new())),
            Some(when) => {
                self.site_or_stop(types, ObligationStage::ProtocolActivation, None, 0)
                    .and_then(|site| self.expression(&site, when, Goal::Boolean, cx))
                    .map(|(guard, slot_names)| (Some(guard), slot_names))
            }
        };
        match (&types.activation, guard) {
            (Some((_, record_type)), Some((guard, guard_slot_names))) => {
                let record_type = match self.copy(record_type) {
                    Ok(copy) => copy,
                    Err(stop) => {
                        self.stopped(&stop);
                        return None;
                    }
                };
                Some(CheckedActivation::OnEach {
                    binder: parameter.name.name.clone(),
                    record_type: Box::new(record_type),
                    guard,
                    guard_slot_names,
                })
            }
            _ => {
                self.incomplete = true;
                None
            }
        }
    }

    fn capture(
        &mut self,
        site: &Site,
        form: &CaptureForm,
        declared: &Option<ValueType>,
        (stage, owner): (CaptureStage, CaptureOwner),
        cx: &mut CheckContext<'_, Scope>,
    ) -> Option<CheckedCapture> {
        let declared = declared.as_ref()?;
        let goal = Goal::Declared {
            capture: &form.parameter.name.name,
            declared,
        };
        let (initializer, slot_names) = self.expression(site, &form.value, goal, cx)?;
        let declared = match self.copy(declared) {
            Ok(copy) => copy,
            Err(stop) => {
                self.stopped(&stop);
                return None;
            }
        };
        Some(construct::checked_capture(
            form.parameter.name.name.clone(),
            declared,
            stage,
            initializer,
            slot_names,
            owner,
        ))
    }

    /// The node the anchor at `site` inside `form` resolved to.
    fn anchor(&self, form: &CompensationForm, site: AnchorSite) -> Option<ProtocolNodeId> {
        let checked = self.anchors?;
        let from = self
            .anchor_starts
            .partition_point(|(start, _)| *start < form.span.start);
        let position = self
            .anchor_starts
            .get(from..)?
            .iter()
            .take_while(|(start, _)| *start <= form.span.end)
            .inspect(|_| step())
            .filter(|(_, position)| {
                self.protocol
                    .scoped_anchors
                    .get(*position)
                    .is_some_and(|anchor| {
                        anchor.site == site && contains(form.span, anchor.anchor.span)
                    })
            })
            .map(|(_, position)| *position)
            .min()?;
        checked.resolved_anchors.get(position).copied()
    }

    /// The record type of the `effect` node `effect`: the type of its `as`
    /// binder.
    fn effect_type(&self, effect: ProtocolNodeId) -> Option<ValueType> {
        let binder = self.records.of(self.protocol, effect.index())?;
        self.resolve(&binder.value_type)
    }

    /// FR-381 "Retry, commit and recovery": a `commit` node that dominates
    /// the forward effect -- every execution reaching the effect has passed
    /// it -- refuses at the commit anchor.
    fn commit_dominance(
        &mut self,
        form: &CompensationForm,
        commit: ProtocolNodeId,
        effect: ProtocolNodeId,
    ) {
        let (Some(dominance), CompensationCommit::Node(anchor)) = (&self.dominance, &form.commit)
        else {
            return;
        };
        if !dominance.dominates(commit, effect) {
            return;
        }
        let name = |node: ProtocolNodeId| {
            self.protocol
                .declarations
                .get(node.index())
                .map(|declaration| declaration.name.name.clone())
                .unwrap_or_default()
        };
        self.refuse(ObligationCause::CommitPrecedesEffect {
            profile: self.profile.map(str::to_owned),
            compensation: form.name.name.clone(),
            commit: name(commit),
            effect: name(effect),
            span: anchor.span,
        });
    }

    fn template(
        &mut self,
        types: &Types,
        template: Template<'_>,
        captures: &mut Vec<CheckedCapture>,
        cx: &mut CheckContext<'_, Scope>,
    ) -> Option<CheckedCompensation> {
        let form = template.form;
        let own = template.types;
        let name = form.name.name.as_str();

        let effect = self.anchor(form, AnchorSite::CompensateFor);
        if let (Some(effect), Some(actual)) = (effect, &own.forward) {
            if let Some(expected) = self.effect_type(effect) {
                if expected != *actual {
                    match self.copy(actual) {
                        Ok(actual) => self.refuse(ObligationCause::ForwardType {
                            compensation: name.to_owned(),
                            expected,
                            actual,
                            span: form.forward.value_type.span,
                        }),
                        Err(stop) => {
                            self.stopped(&stop);
                            return None;
                        }
                    }
                }
            }
        }

        let role = self
            .protocol
            .roles
            .iter()
            .position(|role| role.name.name == form.role.name);
        if role.is_none() {
            self.refuse(ObligationCause::MissingRole {
                compensation: name.to_owned(),
                name: form.role.name.clone(),
                span: form.role.span,
            });
        }

        let operation = self.operation(form);
        let frame_population = operation
            .as_ref()
            .and_then(|operation| self.frame_population(form, operation));

        if form.attempts.count == 0 {
            self.refuse(ObligationCause::ZeroAttempts {
                compensation: name.to_owned(),
                span: form.attempts.count_span,
            });
        }
        let attempt_type = self.attempt_type(form);
        if let Some(attempt) = &attempt_type {
            for binder in [&form.retry.earlier, &form.retry.later] {
                if let Some(actual) = self.resolve(&binder.value_type) {
                    if actual != *attempt {
                        match self.copy(attempt) {
                            Ok(expected) => self.refuse(ObligationCause::RetryBinder {
                                compensation: name.to_owned(),
                                binder: binder.name.name.clone(),
                                expected,
                                actual,
                                span: binder.value_type.span,
                            }),
                            Err(stop) => {
                                self.stopped(&stop);
                                return None;
                            }
                        }
                    }
                }
            }
        }

        let within = match form.within.upper {
            IntervalUpper::Finite(upper) if form.within.lower <= upper => {
                Some(construct::checked_deadline(form.within.lower, upper))
            }
            IntervalUpper::Finite(upper) => {
                self.refuse(ObligationCause::Deadline {
                    compensation: name.to_owned(),
                    lower: form.within.lower,
                    upper: Some(upper),
                    span: form.within.span,
                });
                None
            }
            IntervalUpper::Open => {
                self.refuse(ObligationCause::Deadline {
                    compensation: name.to_owned(),
                    lower: form.within.lower,
                    upper: None,
                    span: form.within.span,
                });
                None
            }
        };

        let mut registration = Vec::new();
        for (position, (capture, declared)) in form
            .registration_captures
            .iter()
            .zip(&own.registration)
            .enumerate()
        {
            let site = self.site_or_stop(
                types,
                ObligationStage::RegistrationCapture,
                Some(template),
                position,
            )?;
            registration.extend(self.capture(
                &site,
                capture,
                declared,
                (
                    CaptureStage::Registration,
                    CaptureOwner::Compensation(template.index),
                ),
                cx,
            ));
        }

        let site = self.site_or_stop(types, ObligationStage::TriggerGuard, Some(template), 0)?;
        let guard = self.expression(&site, &form.guard, Goal::Boolean, cx);

        let mut activation = Vec::new();
        for (position, (capture, declared)) in form
            .activation_captures
            .iter()
            .zip(&own.activation)
            .enumerate()
        {
            let site = self.site_or_stop(
                types,
                ObligationStage::ActivationCapture,
                Some(template),
                position,
            )?;
            activation.extend(self.capture(
                &site,
                capture,
                declared,
                (
                    CaptureStage::Activation,
                    CaptureOwner::Compensation(template.index),
                ),
                cx,
            ));
        }

        let site = self.site_or_stop(types, ObligationStage::Retry, Some(template), 0)?;
        let relation = self.expression(&site, &form.retry.relation, Goal::Boolean, cx);

        let site = self.site_or_stop(types, ObligationStage::Recovery, Some(template), 0)?;
        let predicate = self.expression(&site, &form.recover.predicate, Goal::Boolean, cx);

        let commit = match &form.commit {
            CompensationCommit::Never(_) => Some(CheckedCommit::Never),
            CompensationCommit::Node(_) => self
                .anchor(form, AnchorSite::CompensateCommit)
                .map(CheckedCommit::Node),
        };
        if let (Some(CheckedCommit::Node(commit)), Some(effect)) = (commit, effect) {
            self.commit_dominance(form, commit, effect);
        }

        // Each binder's type copied once, before the template is built.
        let exact = self.exact();
        let mut stopped = None;
        let mut binder = |declared: &Option<ValueType>, name: &str| {
            let value_type = declared.as_ref()?;
            match value_type.checked_copy(exact.bounds(), exact.storage()) {
                Ok(copy) => Some(construct::checked_binder(name.to_owned(), copy)),
                Err(stop) => {
                    stopped.get_or_insert(stop);
                    None
                }
            }
        };
        let forward = binder(&own.forward, &form.forward.name.name);
        let trigger = binder(&own.trigger, &form.trigger.name.name);
        let earlier = binder(&own.earlier, &form.retry.earlier.name.name);
        let later = binder(&own.later, &form.retry.later.name.name);
        let recovery = binder(&own.recovery, &form.recover.binder.name.name);
        if let Some(stop) = stopped {
            self.stopped(&stop);
            return None;
        }
        let temporal_profile = self
            .temporal
            .iter()
            .find(|(alias, _)| *alias == form.using.alias)
            .map(|(_, profile)| *profile);
        let build = move || -> Option<CheckedCompensation> {
            let (guard, guard_slot_names) = guard?;
            let (relation, relation_slot_names) = relation?;
            let (predicate, predicate_slot_names) = predicate?;
            let registration_captures =
                (captures.len()..captures.len() + registration.len()).collect::<Vec<_>>();
            let activation_captures = (captures.len() + registration.len()
                ..captures.len() + registration.len() + activation.len())
                .collect::<Vec<_>>();
            let compensation = construct::checked_compensation(
                name.to_owned(),
                form.clock.text.clone(),
                temporal_profile,
                effect?,
                role?,
                operation?,
                frame_population?,
                forward?,
                registration_captures,
                trigger?,
                guard,
                guard_slot_names,
                activation_captures,
                within?,
                form.attempts.count,
                attempt_type?,
                construct::checked_retry(
                    earlier?,
                    later?,
                    relation,
                    relation_slot_names,
                ),
                commit?,
                construct::checked_recovery(
                    recovery?,
                    predicate,
                    predicate_slot_names,
                ),
            );
            captures.extend(registration);
            captures.extend(activation);
            Some(compensation)
        };
        build()
    }

    /// Resolves `M::X::op` as FR-114 resolves an attempt's operation.
    fn operation(&mut self, form: &CompensationForm) -> Option<ClauseOperation> {
        let name = form.name.name.as_str();
        let written = &form.operation;
        let Some((context, member)) = written.name.rsplit_once("::") else {
            self.refuse(ObligationCause::MissingOperation {
                compensation: name.to_owned(),
                name: written.name.clone(),
                span: written.span,
            });
            return None;
        };
        let context_span = Span {
            start: written.span.start,
            end: written.span.start.saturating_add(context.len()),
        };
        let member_span = Span {
            start: written.span.end.saturating_sub(member.len()),
            end: written.span.end,
        };
        let scope = self.input.scope;
        let Some(object) = self.types().object_type_named(context) else {
            self.refuse(ObligationCause::MissingOperation {
                compensation: name.to_owned(),
                name: context.to_owned(),
                span: context_span,
            });
            return None;
        };
        let exact = self.exact();
        let lookup = match scope.operations().resolve(
            scope.types(),
            object,
            member,
            exact.bounds(),
            exact.storage(),
        ) {
            Ok(lookup) => lookup,
            Err(stop) => {
                self.stopped(&stop);
                return None;
            }
        };
        match lookup {
            OperationLookup::Declared {
                declaring,
                operation,
            } => match super::declaration_copy::operation(operation, exact.bounds(), exact.storage())
            {
                Ok(operation) => Some(filament_checked::construct::clause_operation(
                    declaring, operation,
                )),
                Err(stop) => {
                    self.stopped(&stop);
                    None
                }
            },
            OperationLookup::Missing => {
                self.refuse(ObligationCause::MissingOperation {
                    compensation: name.to_owned(),
                    name: member.to_owned(),
                    span: member_span,
                });
                None
            }
            OperationLookup::Ambiguous(_) => {
                self.refuse(ObligationCause::AmbiguousOperation {
                    compensation: name.to_owned(),
                    name: member.to_owned(),
                    span: member_span,
                });
                None
            }
        }
    }

    /// The population domain of the type declaring `operation`, resolved
    /// as FR-114 resolves an attempt's (`None` inside the result when the
    /// type shares no population). Two or more populations covering the
    /// type leave the frame's extent undecided and refuse
    /// `ambiguous_declaration`/`ambiguous-name` at the operation.
    fn frame_population(
        &mut self,
        form: &CompensationForm,
        operation: &ClauseOperation,
    ) -> Option<Option<filament_checked::model::population::PopulationDomain>> {
        match population_of(
            self.input.models,
            operation.declaring().clone(),
            self.scope().types(),
            self.exact(),
        ) {
            Ok(Ok(domain)) => Some(domain),
            Err(stop) => {
                self.stopped(&stop);
                None
            }
            Ok(Err(populations)) => {
                self.refuse(ObligationCause::AmbiguousPopulation {
                    compensation: form.name.name.clone(),
                    populations,
                    span: form.operation.span,
                });
                None
            }
        }
    }

    /// The attempt type `T` of `attempts n of T`: a record type or an event
    /// type (FR-381 "Activation, attempts and deadline").
    fn attempt_type(&mut self, form: &CompensationForm) -> Option<ValueType> {
        let name = form.name.name.clone();
        let record = &form.attempts.record;
        match resolve_form(&self.types(), record) {
            Err(error) => {
                self.refuse(ObligationCause::AttemptTypeName {
                    compensation: name,
                    fault: error.fault,
                    span: error.span,
                });
                None
            }
            Ok(value_type) => match is_record(self.scope(), &value_type, self.exact()) {
                Ok(true) => Some(value_type),
                Err(stop) => {
                    self.stopped(&stop);
                    None
                }
                Ok(false) => {
                self.refuse(ObligationCause::AttemptType {
                    compensation: name,
                    name: match &record.head {
                        TypeFormHead::Name(written) => Some(written.name.clone()),
                        TypeFormHead::Builtin(_)
                        | TypeFormHead::Collection(_)
                        | TypeFormHead::UnitExpression(_)
                        | TypeFormHead::Population => None,
                    },
                    span: record.span,
                    });
                    None
                }
            },
        }
    }

    /// Checks `form` through the clause checker over `site`'s names: the
    /// checked body and the name each of its slots is bound under. A
    /// refusal is recorded and `None` returned.
    #[implements("FR-381-AC-3")]
    fn expression(
        &mut self,
        site: &Site,
        form: &ExpressionForm,
        goal: Goal<'_>,
        cx: &mut CheckContext<'_, Scope>,
    ) -> Option<(CheckedBody, Vec<String>)> {
        if let Some(name) = readable_source_query_binder(form, &site.bound) {
            let location = site.location.as_ref().unwrap_or(self.input.location);
            let refusal = SemanticCheckRefusal {
                location: location.clone(),
                cause: Box::new(CheckCause::AmbiguousName {
                    name,
                    loci: vec![location.clone()],
                }),
            };
            self.convert(site, form, goal, refusal, cx);
            return None;
        }
        let mut nodes = self.nodes;
        let declarations = ClauseDeclarations {
            location: site.location.as_ref().unwrap_or(self.input.location),
            ..*self.input
        };
        // Keep population names available to the stage checker even where
        // model-state reads are barred. That lets the later stage rule
        // report `operator-ineligible` at the read instead of a misleading
        // missing-population error. `bars_model_state` below still refuses
        // those reads before they can enter the checked protocol.
        let named = Some(NamedScope::of(
            self.input.models,
            self.input.scope,
            self.input.unit,
        ));
        if let (Some(query), Some(profile), Some(root_span)) = (
            self.input.scope.authoring.as_ref().filter(|query|
                self.input.unit.is_none_or(|owner| owner == query.source().reference())
            ),
            self.profile,
            form.spans.at(&[]),
        ) {
            if matches!(site.stage, ObligationStage::ProtocolActivation | ObligationStage::ProtocolCapture) {
                let owner = protocol_location(&self.protocol.name.name, ProtocolSite::Declaration);
                let activation = site.stage == ObligationStage::ProtocolActivation;
                query.protocol_scope(
                    declarations.location,
                    root_span,
                    profile,
                    (0..site.bound.len())
                        .filter(|slot| !activation || Some(*slot) != site.input)
                        .map(|slot| {
                            let source_slot = if activation { 1 - slot } else { slot };
                            (slot, crate::check::authoring::binding_site(&owner, source_slot))
                        }),
                );
            } else {
                let template = site.template.and_then(|index| self.protocol.compensations.get(index));
                let selected = template
                    .and_then(|template| self.temporal.iter().find(|(alias, _)| *alias == template.using.alias))
                    .map_or(profile, |(_, profile)| profile.identity());
                query.direct_context(root_span, selected, selected);
                let readable = (0..site.bound.len())
                    .filter(|slot| !site.stage.bars_model_state() || Some(*slot) != site.input);
                query.readable_scope(declarations.location, readable);
                if let Some(template) = template {
                    for declared in [
                        &template.forward.name,
                        &template.trigger.name,
                        &template.retry.earlier.name,
                        &template.retry.later.name,
                        &template.recover.binder.name,
                    ].into_iter().chain(template.registration_captures.iter()
                        .chain(&template.activation_captures)
                        .map(|capture| &capture.parameter.name))
                    {
                        if !query.admit_source_work() { break; }
                        query.direct_context(declared.span, selected, selected);
                    }
                }
            }
        }
        let typed = type_named_body(
            form,
            &site.bound,
            goal,
            &declarations,
            BodyTypingOptions {
                named,
                protocol_capture_definedness: site.stage == ObligationStage::ProtocolCapture,
            },
            &mut nodes,
            cx,
        );
        self.nodes = nodes;
        let (body, slot_names, formed_units) = match typed {
            Ok(named) => named,
            Err(refusal) => {
                self.convert(site, form, goal, refusal, cx);
                return None;
            }
        };
        self.formed_units.append(formed_units);
        if site.stage.bars_model_state() {
            let reads = model_state_reads(&body, form, site.input);
            if !reads.is_empty() {
                for span in reads {
                    self.refuse(ObligationCause::ModelStateRead {
                        stage: site.stage,
                        owner: site.owner.clone(),
                        span,
                    });
                }
                return None;
            }
        }
        let observations = observations_of(body.root(), Observation::Current, site.bound.len());
        let defined = Definedness::new(
            site.bound.len(),
            self.input.dispatch_tables,
            &self.input.scope.dispatch_operations,
            self.exact(),
        )
        .with_source_facts(&self.input.scope.facts)
        .with_observations(&observations)
        .check(body.root());
        if let Err(refusal) = defined {
            self.convert(site, form, goal, refusal, cx);
            return None;
        }
        Some((body, slot_names))
    }

    /// Records the clause checker's `refusal` of `form` at `site` as the
    /// refusal FR-381 states for it.
    fn convert(
        &mut self,
        site: &Site,
        form: &ExpressionForm,
        goal: Goal<'_>,
        refused: SemanticCheckRefusal,
        cx: &mut CheckContext<'_, Scope>,
    ) {
        let SemanticCheckRefusal { location, cause } = refused;
        let span = span_of(form, &location);
        if let (
            CheckCause::IllTyped(IllTypedCause::TypeMismatch),
            Goal::Declared { capture, declared },
        ) = (cause.as_ref(), goal)
        {
            if location.depth() == 0 {
                let mut nodes = self.nodes;
                let actual = type_body(form, &site.bound, Goal::Infer, self.input, &mut nodes, cx)
                    .ok()
                    .map(|body| self.copy(body.root().value_type()));
                if let Some(actual) = actual {
                    match actual.and_then(|actual| Ok((self.copy(declared)?, actual))) {
                        Ok((expected, actual)) => self.refuse(ObligationCause::CaptureType {
                            capture: capture.to_owned(),
                            expected,
                            actual,
                            span,
                        }),
                        Err(stop) => self.stopped(&stop),
                    }
                    return;
                }
            }
        }
        match *cause {
            CheckCause::MissingName(name) => {
                let read = self.universe.classify(&name, site);
                self.refuse(ObligationCause::StageRead {
                    name,
                    stage: site.stage,
                    owner: site.owner.clone(),
                    read,
                    span,
                });
            }
            cause if wraps(&cause) => self.refuse(ObligationCause::Clause {
                stage: site.stage,
                owner: site.owner.clone(),
                cause: Box::new(cause),
                span,
            }),
            // A reached limit, a cancellation or a fault keeps its own
            // cause, which the callers classify by kind.
            cause => self.refusals.push((
                span,
                SemanticCheckRefusal {
                    location,
                    cause: Box::new(cause),
                },
            )),
        }
    }
}

/// FR-390-AC-68: a query binder in a protocol slot cannot shadow one of the
/// values the slot already reads. Ordinary expression checking permits a
/// local binder to shadow a parameter, so protocol slots enforce this source
/// boundary before passing their inputs to the shared typer.
fn readable_source_query_binder(
    form: &ExpressionForm,
    inputs: &[(String, ValueType)],
) -> Option<String> {
    let input_names: BTreeSet<&str> = inputs.iter().map(|(name, _)| name.as_str()).collect();
    let expression = &form.expression;
    let mut pending = vec![expression.root_id()];
    let mut visited = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if !visited.insert(id) {
            continue;
        }
        let node = expression.get(id)?.node();
        let binder = match node {
            ExprNode::Query { binder, .. }
            | ExprNode::Count { binder, .. }
            | ExprNode::Sum { binder, .. } => Some(binder.as_str()),
            _ => None,
        };
        if let Some(name) = binder.filter(|name| input_names.contains(name)) {
            return Some(name.to_owned());
        }
        pending.extend(node.children());
    }
    None
}

/// Whether the clause checker's `cause` is one a stage reports as its own
/// (FR-381 refusals for non-Boolean roots, undischarged obligations and the
/// like).
pub(super) fn wraps(cause: &CheckCause) -> bool {
    matches!(
        *cause,
        CheckCause::IllTyped(_)
            | CheckCause::IdentityObservingForm(_)
            | CheckCause::NonBooleanRoot
            | CheckCause::WrongSnapshot(_)
            | CheckCause::MissingName(_)
            | CheckCause::MissingQualifiedName(_)
            | CheckCause::AmbiguousName { .. }
            | CheckCause::Unproved(_)
            | CheckCause::UnanchoredResult { .. }
            | CheckCause::IntegerOutsideI128(_)
            | CheckCause::MalformedUuidLiteral { .. }
            | CheckCause::MalformedBytesLiteral { .. }
            | CheckCause::MalformedJsonObjectLiteral { .. }
            | CheckCause::TextLiteralOutsideBounds { .. }
            | CheckCause::UnsupportedNavigation(_)
            | CheckCause::ProfileProhibitedOperator(_)
    )
}

/// Types `form` over `bound` as a state clause types its body (FR-104), so a
/// field read through an object reference is a model read.
pub(super) fn type_body(
    form: &ExpressionForm,
    bound: &[(String, ValueType)],
    goal: Goal<'_>,
    input: &ClauseDeclarations<'_>,
    nodes: &mut u64,
    cx: &mut CheckContext<'_, Scope>,
) -> Result<CheckedBody, SemanticCheckRefusal> {
    type_named_body(
        form,
        bound,
        goal,
        input,
        BodyTypingOptions::default(),
        nodes,
        cx,
    )
    .map(|(body, _, _)| body)
}

#[derive(Default)]
pub(super) struct BodyTypingOptions {
    pub(super) named: Option<NamedScope>,
    pub(super) protocol_capture_definedness: bool,
}

/// [`type_body`], with the name each slot of the body is bound under,
/// indexed by slot: `bound`'s names, then the binders the body introduces.
/// Lowering keys each binder's parameter node by its name (FR-093).
/// `named`, when some, makes the body's population positions name the
/// domain-package populations it holds (FR-391), as a state clause's do.
#[implements("FR-381-AC-3")]
pub(super) fn type_named_body(
    form: &ExpressionForm,
    bound: &[(String, ValueType)],
    goal: Goal<'_>,
    input: &ClauseDeclarations<'_>,
    options: BodyTypingOptions,
    nodes: &mut u64,
    cx: &mut CheckContext<'_, Scope>,
) -> Result<
    (
        CheckedBody,
        Vec<String>,
        filament_semantic_value::quantity::UnitTable,
    ),
    SemanticCheckRefusal,
> {
    let mut typer = Typer::new(
        input.scope,
        input.signatures,
        input.checking_limits,
        nodes,
        ClauseKind::Invariant,
    )
    .with_cancel(input.cancel)
    .with_authoring_spans(Some(&form.spans))
    .with_context(cx.reborrow(input.scope));
    if options.protocol_capture_definedness {
        typer = typer.with_protocol_capture_definedness();
    }
    if let Some(named) = options.named {
        typer = typer.with_named_populations(named);
    }
    bind_parameters(&mut typer, bound, input.location)?;
    typer.enter_state_clause(StateContext {
        parent_projections: BTreeMap::new(),
        kind: StateClauseKind::Invariant,
        operation: None,
        authored_operation: None,
        self_slot: NO_SLOT,
        result_slot: None,
    });
    let body = match goal {
        Goal::Boolean => {
            let body = typer.infer(&form.expression, Some(&ValueType::Boolean), input.location)?;
            if body.root().value_type() != &ValueType::Boolean {
                return Err(SemanticCheckRefusal {
                    location: input.location.clone(),
                    cause: Box::new(CheckCause::NonBooleanRoot),
                });
            }
            body
        }
        Goal::Declared { declared, .. } => {
            typer.check_as(&form.expression, declared, input.location)?
        }
        Goal::Infer => typer.infer(&form.expression, None, input.location)?,
    };
    let slot_names = typer.slot_names().to_vec();
    let formed_units = typer.into_formed_units();
    Ok((body, slot_names, formed_units))
}

/// The span of the node `location` reaches in `form`, or the whole
/// expression's.
pub(super) fn span_of(form: &ExpressionForm, location: &Location) -> Span {
    form.spans
        .span_at(location)
        .or_else(|| form.spans.at(&[]))
        .unwrap_or(Span { start: 0, end: 0 })
}

/// Every read of model state in a stage that bars it (FR-218 "Model
/// state"): a field read of an object binder, a field read through a
/// reference-typed value, an explicit dereference, a navigation, a
/// reachability, a lookup or population read and a dispatch call, and every
/// other read of the `over` input. Outermost reads only, in source order.
pub(super) fn model_state_reads(
    body: &CheckedBody,
    form: &ExpressionForm,
    input: Option<usize>,
) -> Vec<Span> {
    let mut spans = Vec::new();
    for node in body.root().descendants() {
        let location = node.location();
        match node.kind() {
            // `deref(r).f` is reported at the `deref(r)`.
            NodeKind::Attribute { derefed: true, .. } => {
                spans.push(span_of(form, &location.child(0)));
            }
            NodeKind::Attribute { .. }
            | NodeKind::Navigate { .. }
            | NodeKind::AllInstances { .. }
            | NodeKind::Lookup { .. }
            | NodeKind::Reaches { .. }
            | NodeKind::ReachesEnd { .. }
            | NodeKind::Dispatch { .. } => spans.push(span_of(form, location)),
            NodeKind::Local(slot) if Some(*slot) == input => spans.push(span_of(form, location)),
            _ => {}
        }
    }
    spans.sort_by_key(|span| (span.start, std::cmp::Reverse(span.end)));
    let mut outermost: Vec<Span> = Vec::new();
    for span in spans {
        if outermost.last().is_some_and(|kept| contains(*kept, span)) {
            continue;
        }
        outermost.push(span);
    }
    outermost
}

/// Whether `inner` lies inside `outer`.
fn contains(outer: Span, inner: Span) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

/// Whether `value_type` is a record type or an event type: the types an
/// attempt may be (FR-381 "Activation, attempts and deadline"). An object
/// type, a scalar, a collection, a tuple and a variant type are not.
fn is_record(scope: &Scope, value_type: &ValueType, exact: Exact<'_>) -> Result<bool, Stop> {
    let ValueType::Composite(key) = value_type else {
        return Ok(false);
    };
    Ok(scope
        .types()
        .composite(key, exact.bounds(), exact.storage())?
        .is_some_and(|declaration| matches!(declaration.shape(), CompositeShape::Record(_))))
}

/// The refusal for a protocol whose declared types did not resolve while
/// `protocol_clause::content` refused none of them: a broken invariant of the
/// check stage, never an input defect.
pub(crate) fn unresolved_fault() -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: Location::root(Origin::Expression),
        cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
            filament_semantic_value::catalog::InternalFault::new(
                "check.protocol",
                "obligation-types-resolved",
            ),
        )))),
    }
}
