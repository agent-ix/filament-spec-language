// SPDX-License-Identifier: AGPL-3.0-or-later

use super::SolverStatus;

/// Read the sole supplied Alethe proof container from exact UNSAT stdout,
/// preserving the enclosed bytes, including an explicitly empty proof.
///
/// # Errors
/// The captured response is malformed or contains an extra response object.
pub fn capture_exact_temporal_proof(stdout: &[u8]) -> Result<Option<&[u8]>, SolverStatus> {
    let invalid = SolverStatus::MalformedResponse;
    let tail = skip_framing(stdout).strip_prefix(b"unsat").ok_or(invalid)?;
    if tail.first().is_some_and(|byte| !byte.is_ascii_whitespace()) {
        return Err(invalid);
    }
    let tail = skip_framing(tail);
    if tail.is_empty() {
        return Ok(None);
    }
    let end = list_end(tail).ok_or(invalid)?;
    if !skip_framing(&tail[end..]).is_empty() {
        return Err(invalid);
    }
    let proof = &tail[1..end - 1];
    let mut commands = skip_comments(proof);
    while !commands.is_empty() {
        let end = list_end(commands).ok_or(invalid)?;
        let head = skip_comments(&commands[1..end - 1]);
        if head.strip_prefix(b"error").is_some_and(|rest| {
            rest.first()
                .is_none_or(|byte| byte.is_ascii_whitespace() || *byte == b'(')
        }) {
            return Err(invalid);
        }
        commands = skip_comments(&commands[end..]);
    }
    Ok(Some(proof))
}

fn skip_framing(mut bytes: &[u8]) -> &[u8] {
    loop {
        bytes = skip_comments(bytes);
        let Some(rest) = bytes.strip_prefix(b"success") else {
            return bytes;
        };
        if rest.first().is_some_and(|byte| !byte.is_ascii_whitespace()) {
            return bytes;
        }
        bytes = rest;
    }
}

fn skip_comments(mut bytes: &[u8]) -> &[u8] {
    loop {
        bytes = bytes.trim_ascii_start();
        if !bytes.starts_with(b";") {
            return bytes;
        }
        bytes = bytes
            .iter()
            .position(|byte| *byte == b'\n')
            .map_or(&[], |end| &bytes[end + 1..]);
    }
}

fn list_end(bytes: &[u8]) -> Option<usize> {
    if !bytes.starts_with(b"(") {
        return None;
    }
    let mut depth = 0usize;
    let mut input = bytes.iter().copied().enumerate().peekable();
    while let Some((index, byte)) = input.next() {
        match byte {
            b'(' => depth = depth.checked_add(1)?,
            b')' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(index + 1);
                }
            }
            b';' => {
                input.find(|(_, byte)| *byte == b'\n');
            }
            b'"' => loop {
                if input.next()?.1 == b'"' && input.next_if(|(_, byte)| *byte == b'"').is_none() {
                    break;
                }
            },
            b'|' => loop {
                match input.next()?.1 {
                    b'|' => break,
                    b'\\' => {
                        input.next()?;
                    }
                    _ => {}
                }
            },
            _ => {}
        }
    }
    None
}
