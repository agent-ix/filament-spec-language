// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cross-layer debug table regression for the public semantics facade.

use filament_exact::{NodeKey, PathSegment};
use filament_semantic_value::node_table::scoped;
use fsl_semantics::check::ConstraintTargetNodes;
use ix_trace_rs::trace;
use std::collections::BTreeMap;
use std::fmt;

/// Keys retained by timed and protocol records join the package's node table
/// even when several different field shapes name the same node.
/// Provenance: QSL-1358, QSL-381; component completeness regression.
#[trace("FR-400-AC-61")]
#[test]
fn retained_timed_and_protocol_keys_share_one_complete_debug_table() {
    use filament_checked::model::protocol::{CheckedJoinPolicy, CheckedProtocolNodeKeys};
    struct Records(
        ConstraintTargetNodes,
        CheckedJoinPolicy,
        CheckedProtocolNodeKeys,
    );
    impl fmt::Debug for Records {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            scoped(f, &(&self.0, &self.1, &self.2))
        }
    }
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let mut key =
                NodeKey::new("retained", vec![PathSegment::Text("leaf".into())], 0).unwrap();
            for ordinal in 0..1_000 {
                key = NodeKey::new(
                    "retained",
                    vec![PathSegment::Text("operand".into()), PathSegment::Node(key)],
                    ordinal,
                )
                .unwrap();
            }
            let records = Records(
                ConstraintTargetNodes::Parameter {
                    operation: key.clone(),
                    parameter: "clock".into(),
                },
                CheckedJoinPolicy::Predicate {
                    function: key.clone(),
                },
                filament_checked::construct::checked_protocol_node_keys(
                    Some(key.clone()),
                    BTreeMap::new(),
                    BTreeMap::new(),
                    BTreeMap::new(),
                    BTreeMap::from([(0, key.clone())]),
                    Some(key),
                    Vec::new(),
                    Vec::new(),
                ),
            );
            let text = format!("{records:?}");
            assert_eq!(
                text.matches("retained:[").count(),
                1_001,
                "every distinct node is written once"
            );
            assert_eq!(text.matches("\"leaf\"").count(), 1);
            assert!(text.contains("operation: #0"), "{text}");
            assert!(text.contains("function: #0"), "{text}");
            assert!(text.contains("clause: Some(#0)"), "{text}");
            assert!(text.contains("compensations: [(0, #0)]"), "{text}");
            assert!(text.contains("terminal: Some(#0)"), "{text}");
        })
        .unwrap()
        .join()
        .unwrap();
}
