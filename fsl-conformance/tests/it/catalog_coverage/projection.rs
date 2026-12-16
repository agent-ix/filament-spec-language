// SPDX-License-Identifier: AGPL-3.0-or-later
//! Expression dispatch must agree with the catalog and actual admitted packages.

use super::*;
use filament_contract_model::ApplicationOperator;

/// These application classes are read by their own subject or declaration
/// readers, not as expressions in an evaluator frame.
fn is_expression(operator: ApplicationOperator) -> bool {
    use ApplicationOperator::*;
    match operator {
        Temporal | TemporalFormula | TemporalFairness | ProtocolControl | StateTransition
        | StateClause | Claim => false,
        Call | Unary | Binary | Conditional | Let | Quantify | Collection | Query | Convert
        | Pre | Present | Value | Deref | Reaches | Case | Slots | PlaceRef => true,
    }
}

#[test]
#[trace("FR-390-AC-41", "FR-350-AC-24")]
fn writer_operations_have_reader_projections() {
    let published = catalog_operations();
    let mut emitted = BTreeSet::new();
    for (case, package) in compiled_cases() {
        for identity in emitted_operations(package) {
            let operator = published.get(&identity).unwrap_or_else(|| {
                panic!("{} emitted uncatalogued operation {identity}", case.name)
            });
            if is_expression(*operator) {
                emitted.insert(identity);
            }
        }
    }
    // IR-1491 is an admission refusal, never a waiver for an emitted row.
    let index = UNPRODUCED
        .iter()
        .find(|entry| entry.keys == ["IR-1491"])
        .expect("remove this exception when the index case is admitted");
    let expected: BTreeSet<_> = published
        .into_iter()
        .filter(|(identity, operator)| is_expression(*operator) && identity != index.id)
        .map(|(identity, _)| identity)
        .collect();
    let dispatch = fsl_package::projected_operation_identities();
    let reader: BTreeSet<_> = dispatch.iter().map(|name| (*name).to_owned()).collect();
    assert_eq!(
        reader.len(),
        dispatch.len(),
        "duplicate projection identity"
    );
    let no_case: Vec<_> = expected.difference(&emitted).collect();
    let no_projection: Vec<_> = emitted
        .iter()
        .filter(|name| !reader.contains(*name) || !fsl_package::projects_operation(name))
        .collect();
    let no_producer: Vec<_> = reader.difference(&emitted).collect();
    assert!(
        expected == emitted && no_projection.is_empty() && no_producer.is_empty(),
        "no admitted witness: {no_case:?}, no projection: {no_projection:?}, \
         no writer: {no_producer:?}, unexpectedly admitted: {:?}",
        emitted.difference(&expected).collect::<Vec<_>>()
    );
}
