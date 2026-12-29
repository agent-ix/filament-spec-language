// SPDX-License-Identifier: AGPL-3.0-or-later

//! Replay TLC's structured finite invariant trace with the byte-vector oracle.

use super::{Case, Family};
use crate::{action_count, logical_successors};
use serde_json::{json, Value};

pub(super) fn replay(
    trace: &Value,
    family: Family,
    size: usize,
    case: Case,
) -> Result<Value, String> {
    let (_, expected_depth) = case
        .violation(size)
        .ok_or("unexpected TLC invariant trace")?;
    let witness = &trace["counterexample"];
    let states = witness["state"]
        .as_array()
        .ok_or("TLC trace lacks state rows")?;
    let actions = witness["action"]
        .as_array()
        .ok_or("TLC trace lacks action rows")?;
    if actions.len() != expected_depth || states.len() != actions.len() + 1 {
        return Err(format!(
            "TLC witness has {} actions and {} states, expected depth {expected_depth}",
            actions.len(),
            states.len()
        ));
    }
    let decoded = states
        .iter()
        .enumerate()
        .map(|(index, row)| {
            let row = row
                .as_array()
                .filter(|row| row.len() == 2)
                .ok_or("invalid TLC state row")?;
            if row[0].as_u64() != Some(index as u64 + 1) {
                return Err("invalid TLC state ordinal");
            }
            decode_state(&row[1], family, size)
        })
        .collect::<Result<Vec<_>, _>>()?;
    if decoded[0] != vec![0; size + 1] {
        return Err("TLC trace does not start at the admitted initial state".into());
    }

    let mut labels = Vec::with_capacity(actions.len());
    for (index, action) in actions.iter().enumerate() {
        let action = action
            .as_array()
            .filter(|row| row.len() == 3)
            .ok_or("invalid TLC action row")?;
        if action[0] != states[index] || action[2] != states[index + 1] {
            return Err("TLC action row does not name its adjacent trace states".into());
        }
        if action[1]["location"]["module"].as_str() != Some(family.module_name()) {
            return Err("TLC witness action names another module".into());
        }
        let label = decode_action(&action[1], family, size)?;
        if !logical_successors(family, size, &decoded[index])
            .iter()
            .any(|(candidate, successor)| *candidate == label && successor == &decoded[index + 1])
        {
            return Err(format!(
                "byte-vector replay refused TLC action {label} at depth {index}"
            ));
        }
        labels.push(label);
    }

    let (last, prior) = decoded.split_last().ok_or("TLC trace has no last state")?;
    if prior.iter().any(|state| fails(case, state)) || !fails(case, last) {
        return Err("TLC prefix did not replay to its first invariant failure".into());
    }
    if matches!(case, Case::TerminalStutter { .. }) && !has_only_no_op(family, size, last) {
        return Err(
            "byte-vector replay expected exactly the explicit no-op at the TLC terminal".into(),
        );
    }
    Ok(json!({
        "depth": labels.len(), "action_labels": labels, "byte_states": decoded,
        "independent_replay": "initial_state_exact_actions_and_first_false_reproduced",
        "raw_trace": trace,
    }))
}

fn has_only_no_op(family: Family, size: usize, state: &[u8]) -> bool {
    matches!(
        logical_successors(family, size, state).as_slice(),
        [(label, successor)] if *label == action_count(family, size) && successor.as_slice() == state
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn explicit_no_op_alone_closes_both_terminal_kinds() {
        let family = Family::TwoPhaseCommit;
        assert!(has_only_no_op(family, 3, &[2, 2, 2, 2]));
        assert!(has_only_no_op(family, 3, &[3, 3, 3, 3]));
        assert!(!has_only_no_op(family, 3, &[2, 2, 1, 2]));
        assert!(!has_only_no_op(family, 3, &[3, 3, 0, 3]));
    }
}

fn decode_state(value: &Value, family: Family, size: usize) -> Result<Vec<u8>, &'static str> {
    let (head, field, names): (u8, &str, &[&str]) = match family {
        Family::TwoPhaseCommit => (
            phase(
                &value["coordinator"],
                &["init", "prepared", "committed", "aborted"],
            )?,
            "participants",
            &["init", "ready", "committed", "aborted"],
        ),
        Family::Mutex => (
            value["owner"]
                .as_u64()
                .and_then(|owner| u8::try_from(owner).ok())
                .filter(|&owner| usize::from(owner) <= size)
                .ok_or("invalid TLC owner")?,
            "pc",
            &["idle", "waiting", "critical"],
        ),
        _ => return Err("unsupported TLC invariant witness family"),
    };
    let participants = value[field]
        .as_array()
        .filter(|rows| rows.len() == size)
        .ok_or("invalid TLC participant sequence")?;
    std::iter::once(Ok(head))
        .chain(participants.iter().map(|value| phase(value, names)))
        .collect()
}

fn phase(value: &Value, names: &[&str]) -> Result<u8, &'static str> {
    let value = value.as_str().ok_or("invalid TLC phase")?;
    names
        .iter()
        .position(|&name| name == value)
        .and_then(|index| u8::try_from(index).ok())
        .ok_or("unknown TLC phase")
}

fn decode_action(action: &Value, family: Family, size: usize) -> Result<usize, &'static str> {
    let participant = || {
        action["context"]["i"]
            .as_u64()
            .and_then(|i| usize::try_from(i).ok())
            .filter(|i| (1..=size).contains(i))
            .map(|i| 3 * (i - 1))
            .ok_or("invalid TLC action participant")
    };
    match (family, action["name"].as_str()) {
        (Family::TwoPhaseCommit, Some("Prepare")) => Ok(0),
        (Family::TwoPhaseCommit, Some("Commit")) => Ok(1),
        (Family::TwoPhaseCommit, Some("Abort")) => Ok(2),
        (Family::TwoPhaseCommit, Some("ParticipantReady")) => Ok(participant()? + 3),
        (Family::TwoPhaseCommit, Some("ParticipantCommit")) => Ok(participant()? + 4),
        (Family::TwoPhaseCommit, Some("ParticipantAbort")) => Ok(participant()? + 5),
        (Family::Mutex, Some("Request")) => participant(),
        (Family::Mutex, Some("Enter")) => Ok(participant()? + 1),
        (Family::Mutex, Some("Exit")) => Ok(participant()? + 2),
        _ => Err("unknown TLC witness action"),
    }
}

fn fails(case: Case, state: &[u8]) -> bool {
    match case {
        Case::TerminalStutter { committed } => {
            let phase = if committed { 2 } else { 3 };
            state.iter().all(|&value| value == phase)
        }
        Case::Planted => state[0] == 1,
        _ => false,
    }
}
