// SPDX-License-Identifier: AGPL-3.0-or-later
#![allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
//! Shared derived-request helpers used by integration test targets.

use crate::counter::{clause_text, CONTRACT};
use crate::dense_route_support::registry;
use filament_checked::model::capability::Capability;
use fsl_analyze::analyze::{
    derived_model_item as derived_model_item_with_exec, AnalyzeItem, AnalyzeRecord,
    DerivedItemMismatch, ModelItem,
};
use fsl_analyze::model_check::SubjectContext;
use fsl_eval::model_subject::ModelSubject;
use fsl_replay::SubjectIdentity;
use fsl_replay::TerminalValue;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_route::deadlock::{
    ItemObligation, ModelRefinementItem, ModelStateGraphItem, ModelTemporalItem,
    ProtocolTemporalItem,
};
use fsl_route::model_request::{ModelRequest, WrittenRequest};
use fsl_route::request::{AbstractSubject, DerivedLimits, ItemKind, RequestItem};
use fsl_semantics::family::{ClaimExtent, Requirements};
use fsl_semantics::library::LibraryName;
use std::collections::BTreeSet;

/// Run the derived adapter under the fixture's existing bounded route.
pub(crate) fn derived_model_item<'a>(
    derived: &RequestItem,
    obligation: &ItemObligation<SubjectIdentity>,
    item: ModelItem<'a>,
) -> Result<AnalyzeItem<'a>, DerivedItemMismatch> {
    let root = crate::route::TestRoot::new();
    let exec = root.exec();
    derived_model_item_with_exec(derived, obligation, item, &exec)
}

/// Own an obligation when the test passes it to the engine adapter.
pub(crate) fn owned_obligation<S: Clone>(obligation: &ItemObligation<&S>) -> ItemObligation<S> {
    ItemObligation {
        subject: (*obligation.subject).clone(),
        kind: obligation.kind.clone(),
        reductions: obligation.reductions.clone(),
    }
}

/// Reconstruct a model identity from the original subject under fixture bounds.
pub(crate) fn model_obligation(
    obligation: &ItemObligation<&SubjectIdentity>,
    original: &ModelSubject<'_>,
) -> ItemObligation<SubjectIdentity> {
    let subject = SubjectIdentity::of(original, fixture_bounds(), fixture_storage())
        .expect("bounded subject identity");
    assert_eq!(&subject, obligation.subject);
    ItemObligation {
        subject,
        kind: obligation.kind.clone(),
        reductions: obligation.reductions.clone(),
    }
}

/// The derived items, each with its obligation, that
/// `ModelRequest::derived` writes, with EN-1 and EN-6 registered, after
/// `temporal`, `refinements` and `state_graph` in that caller order. Each
/// temporal and state-graph item's subject reads the selections
/// `selections`; a refinement's reads its concrete model. A record's
/// requirements are not read by the derivation, so each caller item is
/// written with a bounded `temporal-satisfaction` record.
pub(crate) fn derived_items<S: Clone + Eq>(
    temporal: &[ModelTemporalItem<'_, '_, S>],
    refinements: &[ModelRefinementItem<'_, '_, S>],
    state_graph: &[ModelStateGraphItem<'_, '_, S>],
    selections: &[&str],
) -> Vec<(RequestItem, ItemObligation<S>)> {
    derived_items_borrowed(temporal, refinements, state_graph, selections)
        .into_iter()
        .map(|(item, obligation)| (item, owned_obligation(&obligation)))
        .collect()
}

/// Retain the request's borrowed subject identity for a non-clonable model subject.
pub(crate) fn derived_items_borrowed<'s, S: Eq>(
    temporal: &[ModelTemporalItem<'s, '_, S>],
    refinements: &[ModelRefinementItem<'s, '_, S>],
    state_graph: &[ModelStateGraphItem<'s, '_, S>],
    selections: &[&str],
) -> Vec<(RequestItem, ItemObligation<&'s S>)> {
    let selections: BTreeSet<&str> = selections.iter().copied().collect();
    let record = Requirements::new(Capability::TemporalSatisfaction, ClaimExtent::Bounded);
    let mut request = ModelRequest::new();
    for item in temporal {
        request.authored(item, &record, &selections);
    }
    for item in refinements {
        let abstract_subject = AbstractSubject {
            library: LibraryName::new("abstract").expect("a library name"),
            initial_states: item.abstract_initial.to_vec(),
        };
        request
            .refinement(item, &record, abstract_subject)
            .expect("the refinement has a record");
    }
    for item in state_graph {
        request.state_graph(item, &selections);
    }
    let written = request
        .derived(
            &registry(),
            None,
            &DerivedLimits::default(),
            (fixture_bounds(), fixture_storage()),
        )
        .expect("bounded request derivation");
    written
        .items()
        .iter()
        .filter(|item| {
            matches!(
                item.item_kind(),
                Some(ItemKind::DeadlockFreedom | ItemKind::TimeLockFreedom)
            )
        })
        .map(|item| {
            let obligation = written.obligation(item.index()).expect("its obligation");
            (
                item.checked_copy(fixture_bounds(), fixture_storage())
                    .expect("bounded request item"),
                ItemObligation {
                    subject: obligation.subject,
                    kind: obligation.kind.clone(),
                    reductions: obligation.reductions.clone(),
                },
            )
        })
        .collect()
}

/// The request `ModelRequest::derived` writes, with EN-1 and EN-6
/// registered, after the temporal items `items` over protocol subjects, in
/// that order, each written with a bounded `temporal-satisfaction` record.
pub(crate) fn protocol_request<'s, S: Clone + Eq>(
    items: &[ProtocolTemporalItem<'s, '_, S>],
) -> WrittenRequest<'s, S> {
    protocol_request_under(items, &DerivedLimits::default())
}

/// [`protocol_request`] with the caller's derived-item settings `limits`.
pub(crate) fn protocol_request_under<'s, S: Clone + Eq>(
    items: &[ProtocolTemporalItem<'s, '_, S>],
    limits: &DerivedLimits,
) -> WrittenRequest<'s, S> {
    let record = Requirements::new(Capability::TemporalSatisfaction, ClaimExtent::Bounded);
    let mut request = ModelRequest::new();
    for item in items {
        request.protocol(item, &record);
    }
    request
        .derived(
            &registry(),
            None,
            limits,
            (fixture_bounds(), fixture_storage()),
        )
        .expect("bounded request derivation")
}

/// The items of `written` of kind `kind`, each with its obligation.
pub(crate) fn items_of_kind<S: Clone + Eq>(
    written: &WrittenRequest<'_, S>,
    kind: ItemKind,
) -> Vec<(RequestItem, ItemObligation<S>)> {
    written
        .items()
        .iter()
        .filter(|item| item.item_kind() == Some(kind))
        .map(|item| {
            let obligation = written.obligation(item.index()).expect("its obligation");
            (
                item.checked_copy(fixture_bounds(), fixture_storage())
                    .expect("bounded request item"),
                owned_obligation(obligation),
            )
        })
        .collect()
}

/// The subject of each derived item of kind `kind` that `written`
/// derives, in derivation order among the written ones and then among the
/// ones settled `unsupported` for want of an anchor.
pub(crate) fn derived_subjects<S: Clone + Eq>(
    written: &WrittenRequest<'_, S>,
    kind: ItemKind,
) -> Vec<S> {
    let unanchored = written
        .unanchored()
        .iter()
        .filter(|item| item.kind == kind)
        .map(|item| (*item.subject).clone());
    items_of_kind(written, kind)
        .into_iter()
        .map(|(_, obligation)| obligation.subject)
        .chain(unanchored)
        .collect()
}

/// The backend and value `record` settled.
pub(crate) fn settled(record: &AnalyzeRecord) -> (String, &TerminalValue) {
    let terminal = record.terminal().expect("a terminal record");
    (
        terminal
            .backend()
            .map(|backend| backend.as_str().to_owned())
            .expect("a backend"),
        terminal.value(),
    )
}

/// Consume the completed request when its native value must leave this scope.
pub(crate) fn settled_owned(record: AnalyzeRecord) -> (String, TerminalValue) {
    let fsl_analyze::analyze::AnalysisSettlement::Terminal(terminal) = record.settlement else {
        panic!("a terminal record");
    };
    let backend = terminal.backend().expect("a backend").as_str().to_owned();
    (backend, (*terminal).into_value())
}

/// The subject's bounded context owns the identity that a request borrows.
pub(crate) fn subject_context<'s, 'p>(subject: &'s ModelSubject<'p>) -> SubjectContext<'s, 'p> {
    SubjectContext::new(subject, &crate::route::TestRoot::new().exec())
        .expect("bounded subject identity")
}

/// The request over `subject` holding the item of its package's first
/// temporal clause, finished with its derived items under `limits`.
pub(crate) fn written<'context>(
    subject: &ModelSubject<'_>,
    context: &'context SubjectContext<'_, '_>,
    limits: &DerivedLimits,
) -> WrittenRequest<'context, SubjectIdentity> {
    let mut request = ModelRequest::new();
    let clause = &subject
        .simulation
        .source_package()
        .expect("a source-route subject")
        .checked()
        .temporal_clauses()[0];
    let authored = context
        .author_clause(&mut request, clause)
        .expect("the clause has a record");
    assert_eq!(authored.get(), 0, "the caller's item comes first");
    request
        .derived(
            &registry(),
            None,
            limits,
            (fixture_bounds(), fixture_storage()),
        )
        .expect("bounded request derivation")
}

/// The Counter unit with `terminal Done` at 3 and one clause over it.
pub(crate) fn counter_body(terminal: &str) -> String {
    format!(
        "{CONTRACT}{terminal}{}",
        clause_text("Bounded", "", "always holds(c.value <= 3)")
    )
}

/// `item`, a deadlock-freedom run over a [`counter_body`] package, settled
/// through `derived_model_item` as the derived item [`written`] writes over
/// its subject, at request index 1: the one public path for a derived item
/// (FR-411).
pub(crate) fn derived_deadlock(item: ModelItem<'_>) -> AnalyzeItem<'_> {
    let (derived, obligation) = {
        let context = subject_context(&item.request.subject);
        let written = written(&item.request.subject, &context, &DerivedLimits::default());
        let derived = written.items()[1]
            .checked_copy(fixture_bounds(), fixture_storage())
            .expect("bounded derived request item");
        let obligation = model_obligation(
            written.obligation(derived.index()).expect("its obligation"),
            &item.request.subject,
        );
        (derived, obligation)
    };
    derived_model_item(&derived, &obligation, item).expect("the deadlock-freedom run")
}
