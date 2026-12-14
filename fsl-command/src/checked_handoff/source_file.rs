// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-517 "The source file name": the one mapping between a source label
//! `<kind>:<path>` and the file `sources/<kind>/<name>` that holds the source
//! inside a handoff directory. The writer and the reader both go through it.

use std::path::PathBuf;

use ix_trace_rs::implements;

use super::Error;
use crate::package_inputs::EmittedPackageInputs;

/// The characters Windows refuses in a file name, besides control characters.
const WINDOWS_INVALID: &str = "<>:\"\\|?*";

/// The device names Windows reserves, whatever the case or extension.
const RESERVED_DEVICES: [&str; 4] = ["CON", "PRN", "AUX", "NUL"];

/// The file under the handoff directory that holds the source labelled
/// `label`, which has the form `<kind>:<path>`. A label of another form, or a
/// path with a `..` segment, is [`Error::Label`].
#[ix_trace_rs::string_edge]
#[implements("FR-517-AC-34")]
pub(super) fn file_for_label(label: &str) -> Result<String, Error> {
    let (kind, path) = label.split_once(':').ok_or_else(|| Error::Label {
        label: label.to_owned(),
    })?;
    if path.split('/').any(|segment| segment == "..") {
        return Err(Error::Label {
            label: label.to_owned(),
        });
    }
    let name: Vec<String> = path.split('/').map(escape_segment).collect();
    Ok(format!("sources/{kind}/{}", name.join("/")))
}

/// The file that holds the unit: the source the command read from
/// `command_source_file`, or else the unit's own source identity.
#[implements("FR-517-AC-34")]
pub(super) fn unit_file(
    compiled: &EmittedPackageInputs,
    command_source_file: Option<&str>,
) -> Result<String, Error> {
    match command_source_file {
        Some(file) => file_for_label(&format!("source:{file}")),
        None => file_for_label(&compiled.checked.source().identity().identity),
    }
}

/// The path a source labelled `<kind>:<path>` was read from, recovered from
/// its handoff file `file`. A file that is not the one [`file_for_label`]
/// writes for `kind` and the path it decodes to is [`Error::Label`].
#[ix_trace_rs::string_edge]
#[implements("FR-517-AC-34")]
pub(super) fn path_for_file(file: &str, kind: &str) -> Result<PathBuf, Error> {
    let refused = || Error::Label {
        label: file.to_owned(),
    };
    let name = file
        .strip_prefix("sources/")
        .and_then(|rest| rest.strip_prefix(kind))
        .and_then(|rest| rest.strip_prefix('/'))
        .ok_or_else(refused)?;
    let segments = name
        .split('/')
        .map(|segment| unescape_segment(segment).ok_or_else(refused))
        .collect::<Result<Vec<_>, _>>()?;
    let path = segments.join("/");
    if file_for_label(&format!("{kind}:{path}"))? == file {
        Ok(PathBuf::from(path))
    } else {
        Err(refused())
    }
}

/// `segment` with every character or ending Windows refuses written as `%` and
/// the upper-case hexadecimal digits of each of its bytes.
fn escape_segment(segment: &str) -> String {
    if segment.is_empty() {
        return "%".to_owned();
    }
    let last = segment.chars().count() - 1;
    let reserved = is_reserved(segment);
    let mut escaped = String::with_capacity(segment.len());
    for (index, character) in segment.chars().enumerate() {
        let ending = index == last && matches!(character, '.' | ' ');
        let device = index == 0 && reserved;
        if character == '%'
            || WINDOWS_INVALID.contains(character)
            || character.is_control()
            || ending
            || device
        {
            let mut buffer = [0; 4];
            for byte in character.encode_utf8(&mut buffer).bytes() {
                escaped.push_str(&format!("%{byte:02X}"));
            }
        } else {
            escaped.push(character);
        }
    }
    escaped
}

/// Whether the text of `segment` before its first `.` names a Windows device.
fn is_reserved(segment: &str) -> bool {
    let stem = segment
        .split('.')
        .next()
        .unwrap_or_default()
        .trim_end_matches(' ')
        .to_ascii_uppercase();
    RESERVED_DEVICES.contains(&stem.as_str())
        || ["COM", "LPT"].iter().any(|device| {
            stem.strip_prefix(device)
                .is_some_and(|number| matches!(number.as_bytes(), [b'1'..=b'9']))
        })
}

/// The text `escaped` stands for, or `None` for a `%` that is not followed by
/// two upper-case hexadecimal digits or bytes that are not UTF-8.
fn unescape_segment(escaped: &str) -> Option<String> {
    if escaped == "%" {
        return Some(String::new());
    }
    let mut bytes = Vec::with_capacity(escaped.len());
    let mut rest = escaped.as_bytes().iter().copied();
    while let Some(byte) = rest.next() {
        if byte == b'%' {
            let high = hex_digit(rest.next()?)?;
            let low = hex_digit(rest.next()?)?;
            bytes.push(high << 4 | low);
        } else {
            bytes.push(byte);
        }
    }
    String::from_utf8(bytes).ok()
}

/// The value of an upper-case hexadecimal digit.
fn hex_digit(digit: u8) -> Option<u8> {
    match digit {
        b'0'..=b'9' => Some(digit - b'0'),
        b'A'..=b'F' => Some(digit - b'A' + 10),
        _ => None,
    }
}
