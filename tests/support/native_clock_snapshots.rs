// SPDX-License-Identifier: AGPL-3.0-or-later

/// The original native input document identity.
pub(crate) fn identity() -> fsl_semantics::model::observation::DocumentRef {
    fsl_semantics::model::observation::DocumentRef {
        authority: "test".to_owned(),
        identity: "ordinary-native-clock".to_owned(),
    }
}

/// The required heap Integer observation used by the copy-failure control.
pub(crate) fn snapshots_with_required_heap() -> fsl_semantics::model::observation::DocumentProvision
{
    snapshot(true, false, None)
}

fn snapshot(
    include_heap: bool,
    include_optional_heap: bool,
    optional_heap: Option<serde_json::Value>,
) -> fsl_semantics::model::observation::DocumentProvision {
    use serde_json::json;
    let mut fields = json!({"n":{"integer":"1"},"d":{"integer":"0"}});
    if include_heap {
        fields["heap"] = json!({"integer":"340282366920938463463374607431768211457"});
    }
    if include_optional_heap {
        fields["optionalHeap"] = optional_heap.unwrap_or_else(|| json!({"absent": {}}));
    }
    std::collections::BTreeMap::from([(
        identity(),
        serde_json::to_vec(&json!({
            "format":"filament.state.snapshot/v1",
            "identity":{"authority":"test","identity":"ordinary-native-clock"},
            "observation":"current","model":{"identity":CLOCKS},
            "anchor":{"kind":"initialization","name":"start"},
            "populations":[{
                "population":node(CLOCKS,"calls"),"complete":true,
                "objects":[{"key":"c1","type":node(CLOCKS,"Call"),"fields":fields}]
            }]
        }))
        .expect("the native snapshot encodes"),
    )])
}
