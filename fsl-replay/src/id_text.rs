// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared structural identity text owner, used by replay codecs.
pub(crate) mod checked_node;
pub(crate) mod funded;

pub(crate) use fsl_foundation::identity_text::*;

#[cfg(test)]
mod deep_tests {
    use super::*;

    fn deep_key() -> filament_exact::NodeKey {
        let mut key = filament_exact::NodeKey::new(
            "fixture",
            vec![filament_exact::PathSegment::Text("leaf".into())],
            0,
        )
        .expect("a fixture key");
        for ordinal in 1..=200 {
            key = filament_exact::NodeKey::new(
                "fixture",
                vec![filament_exact::PathSegment::Node(key)],
                ordinal,
            )
            .expect("a nested key");
        }
        key
    }

    #[test]
    fn a_deeply_nested_node_round_trips_through_text() {
        let key = deep_key();
        let text = node_text(&key).expect("a deep key spells");
        assert_eq!(node_from_text(&text), Some(key));
    }
}
