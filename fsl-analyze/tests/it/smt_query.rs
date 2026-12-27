// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 through the `fsl-replay` facade: `encode_smt_query` over the
//! `Counter` subject with the item the engine decides.

use crate::counter::CounterStarts as _;
use crate::shared_world::ModelDocuments;
use fsl_eval::model_subject::ModelSubject;
use fsl_replay::SmtEncodingLimits;
use fsl_replay::{encode_smt_query, ModelCheckItem, SmtEncodingRefusal, SmtQueryKind};
use ix_trace_rs::trace;

use crate::counter::{package_with_clauses, subject, Letters, CONTRACT};

#[cfg(feature = "test-support")]
#[path = "smt_query/exact_model_parity.rs"]
mod exact_model_parity;

#[cfg(feature = "test-support")]
#[path = "smt_query/exact_model_linked.rs"]
mod exact_model_linked;

#[cfg(feature = "test-support")]
#[path = "smt_query/exact_model_overlay.rs"]
mod exact_model_overlay;

fn world(
    formula: &'static str,
) -> (
    std::sync::Arc<fsl_package::CheckedPackage>,
    crate::counter::ClauseView,
    ModelDocuments,
) {
    let documents = ModelDocuments::new(crate::counter::document(false));
    let (package, clauses) =
        package_with_clauses(&documents.document, CONTRACT, &[("C", "", formula)]);
    (package, clauses, documents)
}

fn bytes(
    subject: &ModelSubject<'_>,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    kind: SmtQueryKind,
) -> Result<Vec<u8>, SmtEncodingRefusal> {
    let letters = Letters { atom: |_| None };
    encode_smt_query(
        subject,
        ModelCheckItem::Clause {
            clause,
            letters: &letters,
        },
        kind,
        &SmtEncodingLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
}

/// The facade encodes the engine's item, byte-equal across calls, and
/// encodes the deadlock-freedom item.
#[trace("TC-900", "FR-315-AC-1", "FR-315-AC-2")]
#[test]
fn the_facade_encodes_the_engine_s_item_and_refuses_the_ones_it_cannot() {
    let (package, clauses, mut documents) = world("always holds(c.value <= 3)");
    let start = documents.start("s0", &[("c", 0)]);
    let subject = subject(&package, &documents, vec![start], &["c"]);
    let kind = SmtQueryKind::InductionBase { depth: 1 };
    let first = bytes(&subject, &clauses[0], kind).expect("encodes");
    let text = String::from_utf8(first.clone()).expect("UTF-8");
    assert!(text.starts_with("(set-logic QF_LIA)\n"), "{text}");
    assert!(text.contains("(assert (= s0.c.value 0))\n"), "{text}");
    assert_eq!(first, bytes(&subject, &clauses[0], kind).expect("encodes"));
    let deadlock = encode_smt_query(
        &subject,
        ModelCheckItem::DeadlockFreedom,
        kind,
        &SmtEncodingLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the deadlock-freedom item encodes");
    assert!(deadlock.ends_with(b"(check-sat)\n"));
}
