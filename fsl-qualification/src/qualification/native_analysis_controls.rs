// SPDX-License-Identifier: AGPL-3.0-or-later
//! In-place external native-analysis controls for the Driver test harness.

/// Assert the independently authored base pair before running seven in-memory
/// negative oracle mutations through the same production analysis port.
/// The corpus and its listed files are read in place and never rewritten.
///
/// # Panics
/// Panics when corpus preflight, either base comparison or a negative control fails.
pub fn assert_protocol_oracles(
    fspec: &std::path::Path,
    analysis: &dyn crate::qualify::NativeAnalysis,
) {
    use super::{execute_vector_with_analysis, json_equal, Expected, VectorOutcome};
    use serde_json::json;
    use std::ffi::OsString;

    let corpus = fspec.join("proposals/conformance-corpus-v1/fixtures");
    let mut prepared = super::prepare(
        &fspec,
        &[
            OsString::from("--corpus"),
            corpus.into_os_string(),
            OsString::from("--capability"),
            OsString::from("V1-PROT-002"),
        ],
    )
    .expect("external independently authored corpus is valid");
    let mut baselines = std::collections::BTreeMap::new();
    for vector in prepared.corpus.vectors.iter().filter(|vector| {
        matches!(
            vector.id.as_str(),
            "V1-PROT-002-positive" | "V1-PROT-002-refusal"
        )
    }) {
        let (report, bytes) = execute_vector_with_analysis(
            vector,
            &prepared.corpus_root,
            &prepared.limits,
            &prepared.args.limits,
            &prepared.adapters,
            Some(analysis),
            &fsl_replay::Cancel::new(),
        );
        assert_eq!(
            report.outcome,
            VectorOutcome::Passed,
            "{}: {}",
            vector.id,
            serde_json::to_string(&report).unwrap()
        );
        assert!(
            bytes.is_some(),
            "passed operation retains its whole envelope"
        );
        let actual = report.actual;
        assert!(actual["result"].is_null());
        assert_eq!(actual["diagnostics"], json!([]));
        baselines.insert(vector.id.clone(), actual);
    }
    assert_eq!(
        baselines.len(),
        2,
        "both independent protocol oracles execute before negative controls"
    );
    for vector in prepared
        .corpus
        .vectors
        .iter_mut()
        .filter(|vector| baselines.contains_key(&vector.id))
    {
        let actual = baselines[&vector.id].clone();
        let mut mutations = vec![("/registry/0/tool/version", json!("planted"))];
        if vector.id.ends_with("refusal") {
            assert_eq!(actual["category"], "refusal");
            assert_eq!(
                actual["items"][0]["record"]["diagnostic"]["code"],
                "invalid_runtime_input"
            );
            assert_eq!(
                actual["items"][0]["record"]["diagnostic"]["cause"],
                "invalid-value"
            );
            mutations.push(("/items/0/record/diagnostic/cause", json!("planted")));
            mutations.push((
                "/items/0/record/diagnostic/detail",
                json!({"invented":true}),
            ));
        } else {
            assert_eq!(actual["category"], "success");
            assert_eq!(
                actual["items"][0]["obligations"].as_array().unwrap().len(),
                16
            );
            mutations.push(("/items/0/axes/truth", json!("false")));
            mutations.push(("/items/0/axes/settlement", json!("open")));
            mutations.push(("/items/0/obligations/0/witness", json!([999])));
        }
        let original = vector.expected.clone();
        for (pointer, wrong) in mutations {
            vector.expected = original.clone();
            let Expected::Value { value } = &mut vector.expected else {
                panic!("whole typed value oracle")
            };
            *value
                .pointer_mut(pointer)
                .unwrap_or_else(|| panic!("{pointer} in {}", vector.id)) = wrong;
            let (failed, _) = execute_vector_with_analysis(
                vector,
                &prepared.corpus_root,
                &prepared.limits,
                &prepared.args.limits,
                &prepared.adapters,
                Some(analysis),
                &fsl_replay::Cancel::new(),
            );
            assert_eq!(
                failed.outcome,
                VectorOutcome::Failed,
                "{}: {pointer}: {failed:?}",
                vector.id
            );
            assert!(json_equal(&failed.actual, &actual));
        }
        vector.expected = original;
    }
}
