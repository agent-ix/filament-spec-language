// SPDX-License-Identifier: AGPL-3.0-or-later
//! The lock's profile selections are written once each, under the agent-ix
//! authority.

use super::*;

#[trace("FR-530-AC-11")]
#[test]
fn push_selection_keeps_one_copy_of_a_selection() {
    let mut selections = Vec::new();
    let temporal = agent_ix_selection(CheckedSelectionRole::TemporalProfile, "profile-a");
    push_selection(&mut selections, temporal.clone());
    push_selection(&mut selections, temporal.clone());
    assert_eq!(selections, vec![temporal]);
}

#[test]
fn push_selection_keeps_selections_that_differ_in_role_or_identity() {
    let mut selections = Vec::new();
    push_selection(
        &mut selections,
        agent_ix_selection(CheckedSelectionRole::TemporalProfile, "profile-a"),
    );
    push_selection(
        &mut selections,
        agent_ix_selection(CheckedSelectionRole::AssuranceProfile, "profile-a"),
    );
    push_selection(
        &mut selections,
        agent_ix_selection(CheckedSelectionRole::TemporalProfile, "profile-b"),
    );
    assert_eq!(selections.len(), 3);
}

#[test]
fn agent_ix_selection_names_the_agent_ix_authority() {
    let selection = agent_ix_selection(CheckedSelectionRole::AssuranceProfile, "certified");
    assert_eq!(selection.role, CheckedSelectionRole::AssuranceProfile);
    assert_eq!(selection.definition.authority.as_ref(), "agent-ix");
    assert_eq!(selection.definition.identity.as_ref(), "certified");
}
