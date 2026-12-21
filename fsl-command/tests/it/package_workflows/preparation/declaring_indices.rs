// SPDX-License-Identifier: AGPL-3.0-or-later
//! Imported compact identities resolve in their declaring operand table.

use super::*;

#[trace("FR-753-AC-8")]
#[test]
fn imported_compact_node_keys_use_the_librarys_different_same_index_row() {
    use fsl_replay_base::test_support::prelude::FixtureContext;

    let directory = super::super::controls::library_fixture();
    with_input(directory.path(), |owner, _| {
        let fixture = FixtureContext::new();
        let app = owner.package();
        let library = app
            .dependency_views()
            .iter()
            .find(|view| view.package().name() == "lib")
            .unwrap();
        let app_rows = &app.package().resolved_graph().operand_rows;
        let library_rows = &library.package().resolved_graph().operand_rows;
        let selected = library.package().resolved_graph().nodes.iter().find(|node| {
            node.node_id.path.iter().any(|segment| {
                let filament_contract_model::CheckedNodePathSegment::Index(index) = segment else { return false };
                let Ok(index) = usize::try_from(*index) else { return false };
                match (app_rows.get(index), library_rows.get(index)) {
                    (Some(app), Some(library)) => serde_json::to_value(app).unwrap() != serde_json::to_value(library).unwrap(),
                    _ => false,
                }
            })
        }).expect("the genuine app and library fixtures retain different operand rows at a shared compact index");
        let expected = library
            .node_key(&selected.node_id, fixture.bounds(), fixture.storage())
            .unwrap()
            .expect("the selected dependency declaration has a node key");
        let app_key = app
            .node_key(&selected.node_id, fixture.bounds(), fixture.storage())
            .unwrap();
        assert_ne!(
            app_key.as_ref(),
            Some(&expected),
            "root-only row resolution cannot supply this library identity"
        );
        assert_eq!(
            owner
                .prepare_node_key(
                    library,
                    &selected.node_id,
                    fixture.bounds(),
                    fixture.storage(),
                )
                .unwrap(),
            expected
        );
    });
}
