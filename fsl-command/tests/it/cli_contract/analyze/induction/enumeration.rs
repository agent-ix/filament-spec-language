// SPDX-License-Identifier: AGPL-3.0-or-later
//! Persisted enum witnesses retain the declaration as well as the member spelling.

use super::*;
use fsl_replay::value_check::ParameterDomain;

const DECLARATIONS: &str = "
ordered enum Status { READY, BLOCKED }
ordered enum Phase { READY, BLOCKED }
predicate Available using values(a: Status): Boolean { a = Status::READY }
predicate Initial using values(b: Status): Boolean { true }
predicate Move using values(c: Status, d: Status): Boolean { false }
function Level using values(e: Status): Integer pure { 0 }
induction Availability of Available { base Initial; step Move; order Level; }
predicate Enabled using values(f: Phase): Boolean { f = Phase::READY }
predicate Enter using values(g: Phase): Boolean { true }
predicate Change using values(h: Phase, i: Phase): Boolean { false }
function Priority using values(j: Phase): Integer pure { 0 }
induction Enablement of Enabled { base Enter; step Change; order Priority; }
";

#[derive(Debug)]
struct EnumWitness;

impl ExternalProvider for EnumWitness {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _: &Cancel,
        _: &mut OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, OutputAdmissionFailure> {
        let mut answers = Vec::new();
        for item in request.items() {
            let selection = request.induction_selection(item.index()).unwrap();
            let [base] = selection.obligation().base_parameters() else {
                panic!("one parameter in the base predicate")
            };
            let ParameterDomain::Values(members) = base.domain() else {
                panic!("checked enum members")
            };
            let [_, Scalar::Enum(blocked)] = members.as_slice() else {
                panic!("the second member of each ordered enum is BLOCKED")
            };
            answers.push(
                selection
                    .refutation_answer(vec![(base.node(), Scalar::Enum(blocked.clone()))])
                    .unwrap(),
            );
        }
        Ok(answers)
    }
}

#[test]
#[trace("FSpec-FR-347-AC-3", "FSpec-FR-833-AC-11")]
fn induction_base_replays_only_the_checked_enum_declaration() {
    let (case, inputs) = paths_for_source(
        DECLARATIONS,
        json!([
            {"claim":"Available","kind":"value-validity","backend":BACKEND},
            {"claim":"Enabled","kind":"value-validity","backend":BACKEND}
        ]),
    );
    for input in inputs {
        command::with_analyze_execution(
            &case.json("analyze.json", &input),
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut crate::negotiation::Fr290,
            vec![induction_engine(Box::new(EnumWitness))],
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, compute) = execution.into_parts();
                let result = compute.execute().unwrap();
                let bytes = reader.encode(&result, LIMITS).unwrap();
                let read = reader
                    .read(&bytes, LIMITS)
                    .expect("both enum bases reproduce");
                assert_eq!(read.facts().records.len(), 2);
                for record in &read.facts().records {
                    assert!(matches!(record.value(), fsl_replay::TerminalValue::Refuted));
                }
                let mut stored: Value = serde_json::from_slice(&bytes).unwrap();
                let items = &mut stored["outcome"]["items"];
                let value = "/counterexample/values/0/value";
                let other = items[1].pointer(value).unwrap().clone();
                let selected = items[0].pointer_mut(value).unwrap();
                assert_eq!(selected["type"], "enum");
                assert_eq!(selected["member"], "BLOCKED");
                assert_eq!(other["member"], selected["member"]);
                assert_ne!(other["name"], selected["name"]);
                selected["name"] = other["name"].clone();
                assert!(matches!(
                    reader.read(&serde_json::to_vec(&stored).unwrap(), LIMITS),
                    Err(command::AnalyzeReadError::Context(
                        "/items/counterexample/value"
                    ))
                ));
            },
        )
        .expect("admit enum induction");
    }
}
