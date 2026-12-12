use super::*;
use filament_exact::{
    EffectiveId, Integer, NodeKey, ObjectId, OriginalDeclarationKey, PathSegment, Rational,
    UniverseId,
};
use ix_trace_rs::trace;

fn key(tag: u8) -> ProbabilityProductKey {
    ProbabilityProductKey::from_canonical_bytes(vec![tag])
}

fn value(numerator: i64, denominator: i64) -> Rational {
    Rational::new(Integer::from(numerator), Integer::from(denominator)).unwrap()
}

fn instance(name: &str) -> ObjectReference {
    ObjectReference::new(
        UniverseId::new(
            NodeKey::new("test/timed", vec![PathSegment::Text("Call".into())], 0).unwrap(),
        ),
        EffectiveId::new(None, OriginalDeclarationKey::new("test/timed", "Call")),
        ObjectId::new(name).unwrap(),
    )
}

fn root(instance: ObjectReference, result: Rational) -> OnEachWindowRoot {
    OnEachWindowRoot {
        initial_index: 0,
        initial: key(0),
        over: None,
        instance,
        activations: Vec::new(),
        reset: OnEachWindowReset {
            value: Some(result.clone()),
            values: vec![ExactProbabilityValue {
                state: key(1),
                value: result,
            }],
            policy: Vec::new(),
            ranking: Vec::new(),
        },
    }
}

#[trace("TC-709", "FR-204-AC-57")]
#[test]
fn timed_window_roots_keep_distinct_instance_values_through_wire_and_checker_mapping() {
    let identity = ObligationIdentity::new(
        NodeKey::new("test/timed", vec![PathSegment::Text("Probe".into())], 0).unwrap(),
        None,
        0,
    );
    let document = OnEachWindowDocument {
        identity: identity.clone(),
        roots: vec![
            root(instance("c"), value(1, 4)),
            root(instance("d"), value(3, 4)),
        ],
    };
    let cancel = Cancel::new();
    let bytes = write_on_each_window_document(
        &document,
        ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 8_000_000,
            states: 100,
            edges: 100,
            scalar_bits: 128,
            accounting: crate::AccountingLimits::default().0,
        },
        &cancel,
    )
    .unwrap();
    let wire: WireOnEachWindow = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(identity_of(wire.identity).unwrap(), identity);
    let wire_values = wire
        .roots
        .iter()
        .map(|root| {
            (
                root.instance.clone(),
                root.reset.value.as_ref().map(|ratio| {
                    (
                        ratio.numerator.parse::<i64>().unwrap(),
                        ratio.denominator.parse::<i64>().unwrap(),
                    )
                }),
            )
        })
        .collect::<BTreeMap<_, _>>();
    let c = fsl_eval::simulation::model::reference_canonical_text(&instance("c")).unwrap();
    let d = fsl_eval::simulation::model::reference_canonical_text(&instance("d")).unwrap();
    assert_eq!(wire_values[&c], Some((1, 4)));
    assert_eq!(wire_values[&d], Some((3, 4)));

    let decoded = |name: &str, result: Rational| {
        let reference = instance(name);
        DecodedWindowRoot {
            initial_index: 0,
            initial: key(0),
            over: None,
            instance: fsl_eval::simulation::model::reference_canonical_text(&reference).unwrap(),
            activations: BTreeMap::new(),
            reset: DecodedWindowReset {
                value: Some(result.clone()),
                values: vec![ExactProbabilityValue {
                    state: key(1),
                    value: result,
                }],
                policy: BTreeMap::new(),
                ranking: BTreeMap::new(),
            },
        }
    };
    let mapped =
        map_window_roots(vec![decoded("c", value(1, 4)), decoded("d", value(3, 4))]).unwrap();
    assert_eq!(mapped.len(), 2);
    assert_eq!(mapped[&(0, None, c)].reset.value, Some(value(1, 4)));
    assert_eq!(mapped[&(0, None, d)].reset.value, Some(value(3, 4)));
}

/// Two roots whose base64url text order is the reverse of their decoded
/// key order. The writer orders roots by the decoded key, as the reader
/// requires.
#[trace("TC-709", "FR-204-AC-57")]
#[test]
fn timed_window_roots_written_in_decoded_key_order_read_back() {
    // Model-state keys that differ only in one identity letter, so the
    // byte order of the keys is the letter order; take the first pair
    // whose base64url text sorts the other way.
    let named = |letter: char| {
        let mut model: serde_json::Value =
            serde_json::from_slice(super::super::tests::model_bytes(0)).unwrap();
        model["semantic"]["entries"][0]["value"]["entries"][0]["key"]["identity"] =
            serde_json::Value::String(letter.to_string());
        ProbabilityProductKey::for_model_state(None, &serde_json::to_vec(&model).unwrap()).unwrap()
    };
    let encoded = |key: &ProbabilityProductKey| URL_SAFE_NO_PAD.encode(key.as_bytes());
    let (low, high) = ('a'..='z')
        .flat_map(|first| ('a'..='z').map(move |second| (first, second)))
        .map(|(first, second)| (named(first), named(second)))
        .find(|(low, high)| low < high && encoded(high) < encoded(low))
        .expect("some letter pair sorts differently as bytes and as text");
    let rooted = |initial: &ProbabilityProductKey, result: Rational| {
        let mut window = root(instance("c"), result);
        window.initial = initial.clone();
        window.reset.values[0].state = initial.clone();
        window
    };
    let identity = ObligationIdentity::new(
        NodeKey::new("test/timed", vec![PathSegment::Text("Probe".into())], 0).unwrap(),
        None,
        0,
    );
    // Given high first, so the writer must reorder to decoded-key order.
    let document = OnEachWindowDocument {
        identity: identity.clone(),
        roots: vec![rooted(&high, value(3, 4)), rooted(&low, value(1, 4))],
    };
    let limits = ProbabilityDocumentLimits {
        bytes: 1_000_000,
        storage_bytes: 8_000_000,
        states: 100,
        edges: 100,
        scalar_bits: 128,
        accounting: crate::AccountingLimits::default().0,
    };
    let cancel = Cancel::new();
    let bytes = write_on_each_window_document(&document, limits, &cancel).unwrap();
    let wire: WireOnEachWindow = serde_json::from_slice(&bytes).unwrap();
    let written: Vec<_> = wire.roots.iter().map(|root| root.initial.clone()).collect();
    assert_eq!(written, [encoded(&low), encoded(&high)]);
    assert_eq!(
        timed_window_identity(&bytes, limits, &cancel).unwrap(),
        identity
    );
}

#[trace("TC-709", "FR-204-AC-57")]
#[test]
fn timed_window_root_mapping_rejects_duplicate_instance_identity() {
    let instance_c = instance("c");
    let c = fsl_eval::simulation::model::reference_canonical_text(&instance_c).unwrap();
    let decoded = |result: Rational| DecodedWindowRoot {
        initial_index: 0,
        initial: key(0),
        over: None,
        instance: c.clone(),
        activations: BTreeMap::new(),
        reset: DecodedWindowReset {
            value: Some(result.clone()),
            values: vec![ExactProbabilityValue {
                state: key(1),
                value: result,
            }],
            policy: BTreeMap::new(),
            ranking: BTreeMap::new(),
        },
    };
    assert!(map_window_roots(vec![decoded(value(1, 4)), decoded(value(3, 4))]).is_err());
}

/// The conditional ratio, vacuous and optimum documents are written through
/// the in-order canonical writer, which refuses any member that is not in
/// RFC 8785 order, and the bytes are canonical (they re-read byte for byte).
#[trace("FR-201-AC-9", "FR-255-AC-1", "FR-196-AC-28")]
#[test]
fn conditional_documents_are_written_in_rfc_8785_member_order() {
    let cancel = Cancel::new();
    let limits = super::super::tests::limits();
    let identity = ObligationIdentity::new(
        crate::fixture_node(1),
        Some(crate::ModelIdentity::new("model".to_owned())),
        0,
    );
    let state = super::super::tests::fixture_key(0);
    let rows = vec![ExactProbabilityValue {
        state: state.clone(),
        value: Rational::new(
            filament_exact::Integer::from(1_u64),
            filament_exact::Integer::from(2_u64),
        )
        .expect("nonzero denominator"),
    }];
    let ranks = vec![(state.clone(), 3_u64)];
    let policy = vec![(state, serde_json::json!(["deterministic", "act"]))];

    let ratio = encode(
        &identity,
        Some(Parts {
            numerator: &rows,
            denominator: &rows,
            ranking: &ranks,
        }),
        limits,
        &cancel,
    )
    .expect("the ratio document is in RFC 8785 order");
    let vacuous = encode(&identity, None, limits, &cancel)
        .expect("the vacuous document is in RFC 8785 order");
    let optimum = encode_optimum(
        OptimumDocumentRows {
            identity: &identity,
            optimization: "maximum",
            post: &rows,
            post_ranks: &ranks,
            reset: &rows,
            reset_ranks: &ranks,
            reset_policy: &policy,
        },
        limits,
        &cancel,
    )
    .expect("the optimum document is in RFC 8785 order");

    for bytes in [&ratio, &vacuous, &optimum] {
        let document = filament_canonical::read(bytes, u64::MAX).expect("canonical text");
        assert_eq!(
            &filament_canonical::to_vec(&document, filament_canonical::Limits::new(u64::MAX))
                .expect("re-encodes"),
            bytes,
            "the written bytes are the canonical bytes"
        );
    }
}
