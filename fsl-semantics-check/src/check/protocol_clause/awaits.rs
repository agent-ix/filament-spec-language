// SPDX-License-Identifier: AGPL-3.0-or-later
//! An `await`'s own local checks (FSpec FR-466 "Per-operator checks" 2 and
//! 6, FSpec FR-464 "Profiles and laws"): the awaited event is a `receive`,
//! an `effect` or an `event`; `within` is a closed interval with
//! `lower <= upper`; and, since an `await` reads a clock role, the unit
//! selects a `temporal_profile`. A `compensate` template reads a clock
//! role too, so it needs the same selection.

use filament_semantic_value::protocol::ProtocolNodeKind;
use fsl_forms::{IntervalUpper, ProtocolDeclarationForm};
use fsl_foundation::selection::AuthoredProfileSelection;
use fsl_foundation::Span;

use super::refusal;
use crate::check::refusal::{ProtocolAnchorCause, SemanticCheckRefusal};
use filament_checked::construct;
use filament_checked::model::protocol::{CheckedAwait, ProtocolNodeId};
use filament_checked::model::temporal::TemporalProfile;

type CheckedAwaits = Result<(Vec<CheckedAwait>, Vec<Span>), Vec<(Span, SemanticCheckRefusal)>>;

/// The profile selections an `await` reads: the selected protocol
/// profile's identity, which an awaited-form refusal names, and whether the
/// unit selects any `temporal_profile`.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Selections<'a> {
    /// The selected protocol profile's identity, when one is selected.
    pub protocol: Option<&'a str>,
    /// The temporal profiles the unit's header selects, each with its alias,
    /// in source order. Empty when the header selects none.
    pub temporal: &'a [(&'a str, TemporalProfile)],
    /// All header profile selections, used to distinguish a missing alias
    /// from a present alias selecting the wrong kind.
    pub profiles: &'a [AuthoredProfileSelection],
}

/// Every `await` of `protocol` checked, in source order, with each
/// `compensate` template's temporal-profile selection, or the refusals
/// of the ones that are not, each with its span.
pub(super) fn check(
    protocol: &ProtocolDeclarationForm,
    selections: Selections<'_>,
) -> CheckedAwaits {
    let mut checked = Vec::with_capacity(protocol.awaits.len());
    let mut spans = Vec::with_capacity(protocol.awaits.len());
    let mut refusals = Vec::new();
    for form in &protocol.awaits {
        let name = &form.name.name;
        let at = form.name.span;
        if selections.temporal.is_empty()
            && !selections
                .profiles
                .iter()
                .any(|profile| profile.selection.alias == form.using.alias)
        {
            refusals.push((
                at,
                refusal(ProtocolAnchorCause::MissingTemporalProfile {
                    construct: "await",
                    node: name.clone(),
                    span: at,
                }),
            ));
        }
        let event = protocol
            .declarations
            .iter()
            .find(|declaration| declaration.name.span == form.matched.span);
        if let Some(event) = event {
            match event.kind {
                ProtocolNodeKind::Receive | ProtocolNodeKind::Effect | ProtocolNodeKind::Event => {}
                kind => refusals.push((
                    at,
                    refusal(ProtocolAnchorCause::AwaitedForm {
                        node: name.clone(),
                        event: event.name.name.clone(),
                        form: kind.label(),
                        profile: selections.protocol.map(str::to_owned),
                        span: at,
                    }),
                )),
            }
        }
        let within = match form.within.upper {
            IntervalUpper::Finite(upper) if form.within.lower <= upper => {
                Some(construct::checked_deadline(form.within.lower, upper))
            }
            IntervalUpper::Finite(upper) => {
                refusals.push(window(
                    name,
                    form.within.lower,
                    Some(upper),
                    form.within.span,
                ));
                None
            }
            IntervalUpper::Open => {
                refusals.push(window(name, form.within.lower, None, form.within.span));
                None
            }
        };
        if let Some(within) = within {
            spans.push(form.span);
            checked.push(construct::checked_await(
                ProtocolNodeId::new(form.declaration),
                form.name.name.clone(),
                form.clock.text.clone(),
                within,
                selections
                    .temporal
                    .iter()
                    .find(|(alias, _)| *alias == form.using.alias)
                    .map(|(_, profile)| *profile),
            ));
        }
    }
    for template in &protocol.compensations {
        if selections.temporal.is_empty()
            && !selections
                .profiles
                .iter()
                .any(|profile| profile.selection.alias == template.using.alias)
        {
            let at = template.name.span;
            refusals.push((
                at,
                refusal(ProtocolAnchorCause::MissingTemporalProfile {
                    construct: "compensate",
                    node: template.name.name.clone(),
                    span: at,
                }),
            ));
        }
    }
    if refusals.is_empty() {
        Ok((checked, spans))
    } else {
        Err(refusals)
    }
}

fn window(node: &str, lower: u64, upper: Option<u64>, span: Span) -> (Span, SemanticCheckRefusal) {
    (
        span,
        refusal(ProtocolAnchorCause::AwaitWindow {
            node: node.to_owned(),
            lower,
            upper,
            span,
        }),
    )
}
