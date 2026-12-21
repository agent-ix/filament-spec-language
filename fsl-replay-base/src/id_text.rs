// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared structural identity text owner, used by replay codecs.
#[doc(hidden)]
pub use fsl_foundation::identity_text::*;

#[cfg(test)]
mod deep_tests {
    use super::*;

    fn deep_key() -> filament_exact::NodeKey {
        let mut key = crate::test_support::fixture_key(
            "fixture",
            vec![filament_exact::PathSegment::Text("leaf".into())],
            0,
        );
        for ordinal in 1..=200 {
            key = crate::test_support::fixture_key(
                "fixture",
                vec![filament_exact::PathSegment::Node(key)],
                ordinal,
            );
        }
        key
    }

    #[test]
    fn a_deeply_nested_node_round_trips_through_text() {
        let (bounds, storage) = crate::shared_wire::serde_context();
        let limits = WireLimits::new(bounds, storage);
        let key = deep_key();
        let text = node_text(&key, &limits).expect("a deep key spells");
        assert_eq!(
            node_from_text(&text, &limits).expect("the text reads"),
            Some(key)
        );
    }
}
