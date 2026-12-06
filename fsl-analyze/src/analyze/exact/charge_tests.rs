// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-203 "Certificate-production charges": each pass over a hand-written
//! graph, at its work and storage limits. Every expected count is derived by
//! hand from the rule beside it.

use std::collections::{BTreeMap, BTreeSet};

use filament_exact::Cancel;
use fsl_replay::{
    AccountingLimits, ProbabilityDocumentError, ProbabilityDocumentLimit, ProbabilityDocumentLimits,
};
use ix_trace_rs::trace;

use super::model_graph::{Edge, Graph, Node};
use super::proof_document::Cx;

pub(super) fn edge(target: &str) -> Edge {
    Edge {
        target: target.as_bytes().to_vec(),
        probability: super::proof_document::rational(1),
    }
}

/// A graph from `(label, terminal, successors)` rows; the first row is
/// initial and a row's successors form its one choice.
pub(super) fn graph(rows: &[(&str, Option<bool>, &[&str])]) -> Graph {
    Graph {
        initials: vec![rows[0].0.as_bytes().to_vec()],
        states: rows
            .iter()
            .map(|(label, terminal, successors)| {
                let choice: Vec<Edge> = successors.iter().map(|target| edge(target)).collect();
                (
                    label.as_bytes().to_vec(),
                    Node {
                        terminal: *terminal,
                        choices: if choice.is_empty() {
                            Vec::new()
                        } else {
                            vec![choice]
                        },
                    },
                )
            })
            .collect(),
    }
}

fn limits(work_units: u64, storage_bytes: u64) -> ProbabilityDocumentLimits {
    let mut accounting = AccountingLimits::default().0;
    accounting.work_units = work_units;
    ProbabilityDocumentLimits {
        bytes: 1_000_000,
        storage_bytes,
        states: 16,
        edges: 16,
        scalar_bits: 128,
        accounting,
    }
}

type Pass<'p> = dyn Fn(&mut Cx<'_>) -> Result<(), ProbabilityDocumentError> + 'p;

fn run(work: u64, storage: u64, pass: &Pass<'_>) -> Result<(), ProbabilityDocumentError> {
    let cancel = Cancel::new();
    pass(&mut Cx::new(limits(work, storage), &cancel, None))
}

/// The pass completes on exactly `units` and stops one below.
pub(super) fn work_limit(units: u64, pass: &Pass<'_>) {
    run(units, u64::MAX, pass).unwrap_or_else(|failure| panic!("{units} units: {failure:?}"));
    let short = run(units - 1, u64::MAX, pass);
    assert!(
        matches!(short, Err(ProbabilityDocumentError::Accounting(_))),
        "{} units: {short:?}",
        units - 1
    );
}

/// The pass completes on exactly `bytes` and stops one below.
pub(super) fn storage_limit(bytes: usize, pass: &Pass<'_>) {
    let bytes = u64::try_from(bytes).expect("a small byte count");
    run(u64::MAX, bytes, pass).unwrap_or_else(|failure| panic!("{bytes} bytes: {failure:?}"));
    let short = run(u64::MAX, bytes - 1, pass);
    assert!(
        matches!(
            short,
            Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                bound,
                ..
            }) if bound == bytes - 1
        ),
        "{} bytes: {short:?}",
        bytes - 1
    );
}

/// `stop_at_targets` over `a -> {b, c}`, `b` a target that returns to `a`:
/// three states taken up and the two edges of `a` followed. `b`'s edge is
/// removed before it could be followed.
#[trace("FR-203-AC-38")]
#[test]
fn the_stop_pass_charges_each_state_and_followed_edge() {
    work_limit(3 + 2, &|cx| {
        let mut found = graph(&[
            ("a", None, &["b", "c"]),
            ("b", Some(true), &["a"]),
            ("c", Some(false), &[]),
        ]);
        super::proof_document::stop_at_targets(&mut found, cx)?;
        assert_eq!(found.states.len(), 3);
        Ok(())
    });
}

/// A set of keys the zero states are compared with.
pub(super) fn keys(labels: &[&str]) -> BTreeSet<Vec<u8>> {
    labels
        .iter()
        .map(|label| label.as_bytes().to_vec())
        .collect()
}

/// A one-byte-per-letter map of labels to `values`.
pub(super) fn labelled<T>(
    rows: impl IntoIterator<Item = (&'static str, T)>,
) -> BTreeMap<Vec<u8>, T> {
    rows.into_iter()
        .map(|(label, value)| (label.as_bytes().to_vec(), value))
        .collect()
}
