// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical state key shapes shared by graph and probability checks.
use filament_canonical::{Node, NodeRef};
use ix_trace_rs::implements;

/// Whether `bytes` are a `filament.simulation.state-key/v1` encoding: the
/// RFC 8785 text of a model state in its outer envelope. It reads the bytes
/// alone, so it says nothing of whether a subject has such a state.
///
/// # Errors
///
/// [`filament_canonical::ReadError::Allocation`] or
/// [`filament_canonical::Error::Allocation`], as the latter, when memory runs
/// out before the bytes are judged.
pub(crate) fn is_model_state_key(bytes: &[u8]) -> Result<bool, filament_canonical::Error> {
    let length = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    let document = match filament_canonical::read(bytes, length) {
        Ok(document) => document,
        Err(filament_canonical::ReadError::Allocation { requested }) => {
            return Err(filament_canonical::Error::Allocation { requested });
        }
        Err(_) => return Ok(false),
    };
    if !model_form(document.root()) {
        return Ok(false);
    }
    // The canonical text of an input can be longer than the input itself, so
    // the comparison, not a byte limit, decides.
    let canonical =
        filament_canonical::to_vec(&document, filament_canonical::Limits::new(u64::MAX))?;
    Ok(canonical == bytes)
}

/// Validate a strict ordinary model-state key under the original caller's
/// bounds and storage, retaining no decoded producer state.
pub(crate) fn is_ordinary_model_state_key(
    bytes: &[u8],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<bool, fsl_replay_base::result::CauseCodecError> {
    fsl_replay_base::result::identity_admission::with_canonical_identity_root(
        bytes,
        bounds,
        storage,
        |root| matches!(root.node(), Node::Object(_)) && model_form(root),
    )
}

#[cfg(test)]
mod tests {
    use super::is_ordinary_model_state_key;
    use filament_exact::{Bounds, StorageBudget, StorageClass};
    use fsl_replay_base::result::CauseCodecError;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-621-AC-54")]
    fn supplied_ordinary_model_key_requires_canonical_form_and_caller_storage() {
        let bounds = Bounds::default();
        let storage = StorageBudget::new(StorageClass::Builder, 65536);
        let canonical = br#"{"bounds":[],"control":[],"memory":[],"observations":[],"queues":[],"roles":[],"semantic":[],"type":"simulation-state"}"#;
        assert!(is_ordinary_model_state_key(canonical, &bounds, &storage).unwrap());
        assert!(
            !is_ordinary_model_state_key(br#"{"type":"simulation-state"}"#, &bounds, &storage)
                .unwrap()
        );
        let padded = [b" ".as_slice(), canonical].concat();
        assert!(matches!(
            is_ordinary_model_state_key(&padded, &bounds, &storage),
            Err(CauseCodecError::Value("canonical_identity")),
        ));
        let denied = StorageBudget::new(StorageClass::Builder, 0);
        assert!(matches!(
            is_ordinary_model_state_key(canonical, &bounds, &denied),
            Err(CauseCodecError::Stopped(_)),
        ));
    }
}

// This is only the owner-defined outer model envelope. Typed state content and
// actual state membership are independently rederived from ModelSystem.
pub(super) fn model_form(node: NodeRef<'_>) -> bool {
    match node.node() {
        Node::Object(members) => {
            let fields = [
                "semantic",
                "control",
                "queues",
                "roles",
                "observations",
                "bounds",
                "memory",
            ];
            members.len() == fields.len() + 1
                && matches!(
                    node.get("type").map(|kind| kind.node()),
                    Some(Node::String("simulation-state"))
                )
                && fields.into_iter().all(|field| node.get(field).is_some())
        }
        Node::Array(parts) => timed_model_form(parts.collect()),
        _ => false,
    }
}

#[allow(
    clippy::needless_bool,
    reason = "False exits the whole validator; it is not an absent-deadline value."
)]
#[implements("FR-920-AC-1", "FR-920-AC-2")]
fn timed_model_form(parts: Vec<NodeRef<'_>>) -> bool {
    timed_model_form_for(parts, false)
}

#[implements("FR-920-AC-11", "FSpec-FR-725-AC-14")]
fn timed_model_form_for(parts: Vec<NodeRef<'_>>, general: bool) -> bool {
    let boundary = matches!(
        parts.first().map(|part| part.node()),
        Some(Node::String("boundary-region"))
    );
    if parts.len() != if boundary { 8 } else { 7 }
        || !matches!(
            parts[0].node(),
            Node::String("digital" | "region" | "boundary-region")
        )
        || !matches!(parts[1].node(), Node::Object(_))
        || !model_form(parts[1])
    {
        return false;
    }
    let region = !matches!(parts[0].node(), Node::String("digital"));
    let Node::Array(unit) = parts[2].node() else {
        return false;
    };
    let unit = unit.collect::<Vec<_>>();
    if unit.len() != 2
        || !matches!(unit[0].node(), Node::String("declared"))
        || !node_key_form(unit[1])
        || canonical_count(parts[3]).is_none_or(|scale| scale == 0)
    {
        return false;
    }
    let Node::Array(clocks) = parts[4].node() else {
        return false;
    };
    let clocks = clocks.collect::<Vec<_>>();
    let mut previous_clock = None;
    for clock in &clocks {
        let Node::Array(clock) = clock.node() else {
            return false;
        };
        let clock = clock.collect::<Vec<_>>();
        if clock.len() != if region { 4 } else { 3 }
            || if general {
                !matches!(clock[0].node(), Node::Object(_))
            } else {
                !matches!(clock[0].node(), Node::Array(identity) if identity.len() == 3)
            }
        {
            return false;
        }
        let Node::Array(identity) = clock[0].node() else {
            return false;
        };
        let identity = identity.collect::<Vec<_>>();
        if !node_key_has_model_object_domain(identity[0]) {
            return false;
        }
        let encoded_identity = match filament_canonical::to_vec(
            &clock[0],
            filament_canonical::Limits::new(u64::MAX),
        ) {
            Ok(encoded) => encoded,
            Err(_) => return false,
        };
        if previous_clock
            .as_ref()
            .is_some_and(|previous: &Vec<u8>| previous >= &encoded_identity)
        {
            return false;
        }
        previous_clock = Some(encoded_identity);
        let Some(value) = canonical_count(clock[1]) else {
            return false;
        };
        let Some(cap) = canonical_count(clock[2]) else {
            return false;
        };
        if value > cap || region && canonical_count(clock[3]).is_none() {
            return false;
        }
    }
    let has_deadline = match parts[5].node() {
        Node::Null => false,
        Node::Array(deadline) => {
            let deadline = deadline.collect::<Vec<_>>();
            // FR-920: `["elapsed",W,e]` carries `null` before activation.
            let elapsed = matches!(
                deadline.first().map(|part| part.node()),
                Some(Node::String("elapsed"))
            );
            // FR-920: a time-window measure's `["window",H,w]`, digital only.
            let window = matches!(
                deadline.first().map(|part| part.node()),
                Some(Node::String("window"))
            );
            let commit = general
                && matches!(
                    deadline.first().map(|part| part.node()),
                    Some(Node::String("commit"))
                );
            if window && region {
                return false;
            }
            if deadline.len() != if region { 4 } else { 3 }
                || if general {
                    !commit
                } else {
                    !(elapsed || window || matches!(deadline[0].node(), Node::String("deadline")))
                }
                || canonical_count(deadline[1]).is_none()
                || canonical_count(deadline[2]).is_none()
                    && !(elapsed && matches!(deadline[2].node(), Node::Null))
                || region && canonical_count(deadline[3]).is_none()
            {
                return false;
            }
            true
        }
        _ => return false,
    };
    if boundary {
        let Node::Array(corner) = parts[7].node() else {
            return false;
        };
        let corner = corner.collect::<Vec<_>>();
        if corner.len() != clocks.len() + usize::from(has_deadline)
            || corner
                .iter()
                .any(|coordinate| canonical_count(*coordinate).is_none())
        {
            return false;
        }
    }
    matches!(
        parts[6].node(),
        Node::String("running" | "idle-ready" | "idle-delayed" | "idle-entry")
    )
}

pub(crate) fn node_key_form(node: NodeRef<'_>) -> bool {
    let Node::Object(members) = node.node() else {
        return false;
    };
    members.len() == 3
        && node.get("package").is_some_and(
            |value| matches!(value.node(), Node::String(package) if !package.is_empty()),
        )
        && node
            .get("path")
            .is_some_and(|value| matches!(value.node(), Node::Array(path) if path.len() > 0))
        && node.get("ordinal").is_some()
}

fn canonical_count(node: NodeRef<'_>) -> Option<u64> {
    let Node::String(text) = node.node() else {
        return None;
    };
    let value = text.parse::<u64>().ok()?;
    (value.to_string() == text).then_some(value)
}

fn node_key_has_model_object_domain(node: NodeRef<'_>) -> bool {
    if !node_key_form(node) {
        return false;
    }
    let Some(path) = node.get("path") else {
        return false;
    };
    let Node::Array(path) = path.node() else {
        return false;
    };
    let path = path.collect::<Vec<_>>();
    path.len() == 3
        && matches!(path[0].node(), Node::String("model"))
        && matches!(path[1].node(), Node::String("object_type"))
        && matches!(path[2].node(), Node::String(name) if !name.is_empty())
}
