// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-517 "The source file name": the one mapping between a source's role and
//! request path and the file `sources/<role>/<name>` that holds the source
//! inside a handoff directory. The writer and the reader both go through it.

use std::path::{Path, PathBuf};

use ix_trace_rs::implements;

use super::Error;

/// What a source is to the handoff, which names its directory under `sources/`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Role {
    /// The unit.
    Source,
    /// A library the unit imports.
    Library,
}

impl Role {
    /// The directory under `sources/`.
    const fn directory(self) -> &'static str {
        match self {
            Self::Source => "source",
            Self::Library => "library",
        }
    }
}

/// The characters Windows refuses in a file name, besides control characters.
const WINDOWS_INVALID: &str = "<>:\"\\|?*";

/// The device names Windows reserves on their own.
const RESERVED_DEVICES: [&str; 4] = ["CON", "PRN", "AUX", "NUL"];

/// The numbered device names Windows reserves, with a digit `1` to `9` or a
/// superscript `¹`, `²` or `³` after them.
const NUMBERED_DEVICES: [&str; 2] = ["COM", "LPT"];

/// The file under the handoff directory that holds the source of `role` read
/// from `path`. A `path` with a `..` segment is [`Error::Label`].
#[implements("FR-517-AC-34")]
pub(super) fn file_for(role: Role, path: &str) -> Result<String, Error> {
    if path.split('/').any(|segment| segment == "..") {
        return Err(Error::Label {
            label: format!("{}:{path}", role.directory()),
        });
    }
    let name: Vec<String> = path.split('/').map(escape_segment).collect();
    Ok(format!("sources/{}/{}", role.directory(), name.join("/")))
}

/// The file that holds the unit: the source the command read from
/// `command_source_file`, or else the unit's request `source` path.
#[implements("FR-517-AC-34")]
pub(super) fn unit_file(source: &Path, command_source_file: Option<&str>) -> Result<String, Error> {
    match command_source_file {
        Some(file) => file_for(Role::Source, file),
        None => file_for(Role::Source, &source.display().to_string()),
    }
}

/// The file that holds the library read from `path`.
#[implements("FR-517-AC-35")]
pub(super) fn library_file(path: &str) -> Result<String, Error> {
    file_for(Role::Library, path)
}

/// The path a source of `role` was read from, recovered from its handoff file
/// `file`. A file that is not the one [`file_for`] writes for the path it
/// decodes to is [`Error::Label`].
#[implements("FR-517-AC-34")]
pub(super) fn path_for_file(file: &str, role: Role) -> Result<PathBuf, Error> {
    let refused = || Error::Label {
        label: file.to_owned(),
    };
    let name = file
        .strip_prefix("sources/")
        .and_then(|rest| rest.strip_prefix(role.directory()))
        .and_then(|rest| rest.strip_prefix('/'))
        .ok_or_else(refused)?;
    let segments = name
        .split('/')
        .map(|segment| unescape_segment(segment).ok_or_else(refused))
        .collect::<Result<Vec<_>, _>>()?;
    let path = segments.join("/");
    if file_for(role, &path)? == file {
        Ok(PathBuf::from(path))
    } else {
        Err(refused())
    }
}

/// `segment` with every character or ending Windows refuses written as `%` and
/// the upper-case hexadecimal digits of each of its bytes.
#[implements("FR-517-AC-34")]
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

/// Whether `segment` names a Windows device: its stem, the text before the
/// first `.` with trailing spaces removed, is in any letter case `CON`, `PRN`,
/// `AUX`, `NUL`, or `COM` or `LPT` followed by `1` to `9`, `¹`, `²` or `³`.
#[implements("FR-517-AC-34")]
fn is_reserved(segment: &str) -> bool {
    let stem = segment
        .split('.')
        .next()
        .unwrap_or_default()
        .trim_end_matches(' ')
        .to_ascii_uppercase();
    RESERVED_DEVICES.contains(&stem.as_str())
        || NUMBERED_DEVICES.iter().any(|device| {
            stem.strip_prefix(device).is_some_and(|number| {
                let mut digits = number.chars();
                matches!(
                    (digits.next(), digits.next()),
                    (Some('1'..='9' | '\u{B9}' | '\u{B2}' | '\u{B3}'), None)
                )
            })
        })
}

/// The text `escaped` stands for, or `None` for a `%` that is not followed by
/// two upper-case hexadecimal digits or bytes that are not UTF-8.
#[implements("FR-517-AC-34")]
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

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::{file_for, path_for_file, Role};

    fn written(path: &str) -> String {
        file_for(Role::Source, path).expect("a nameable path")
    }

    /// FR-517-AC-34: the exact spelling of each escape, upper-case hexadecimal,
    /// a literal percent as `%25`, and a colon told apart from the text `%3A`.
    #[trace("FR-517-AC-34")]
    #[test]
    fn escapes_have_one_exact_spelling() {
        assert_eq!(written("a:b?."), "sources/source/a%3Ab%3F%2E");
        assert_eq!(written("100%/x"), "sources/source/100%25/x");
        assert_eq!(written("CON.native"), "sources/source/%43ON.native");
        assert_eq!(written("cOn.txt"), "sources/source/%63On.txt");
        assert_eq!(written("CON .native"), "sources/source/%43ON .native");
        assert_eq!(written("a b "), "sources/source/a b%20");
        assert_eq!(written("a\u{85}b"), "sources/source/a%C2%85b");
        assert_eq!(written("/a//b"), "sources/source/%/a/%/b");
        assert_eq!(written(""), "sources/source/%");
        assert_eq!(written("%"), "sources/source/%25");
        assert_ne!(written("a:b"), written("a%3Ab"));
        assert_eq!(written("a%3Ab"), "sources/source/a%253Ab");
    }

    /// FR-517-AC-34: `COM` and `LPT` with `1` to `9`, `¹`, `²` or `³` are
    /// devices with or without an extension; other names are not.
    #[trace("FR-517-AC-34")]
    #[test]
    fn numbered_and_superscript_devices_are_escaped_and_others_are_not() {
        assert_eq!(
            written("COM\u{B9}.native"),
            "sources/source/%43OM\u{B9}.native"
        );
        assert_eq!(written("lpt\u{B2}.txt"), "sources/source/%6Cpt\u{B2}.txt");
        assert_eq!(written("Com\u{B3}"), "sources/source/%43om\u{B3}");
        assert_eq!(written("COM9"), "sources/source/%43OM9");
        for control in [
            "CONSOLE.native",
            "COM0",
            "COM10",
            "COM",
            "LPT\u{B9}\u{B9}",
            "ACON",
        ] {
            assert_eq!(written(control), format!("sources/source/{control}"));
        }
    }

    /// FR-517-AC-34: the reader accepts exactly what the writer writes.
    #[trace("FR-517-AC-34")]
    #[test]
    fn the_reader_refuses_every_noncanonical_spelling() {
        for path in [
            "a:b?.",
            "100%",
            "CON.native",
            "COM\u{B9}",
            "x/\u{85}",
            "/a//b",
        ] {
            let file = written(path);
            assert_eq!(
                path_for_file(&file, Role::Source).unwrap(),
                std::path::PathBuf::from(path),
                "{path}"
            );
        }
        for refused in [
            "sources/source/%41",
            "sources/source/a%3ab",
            "sources/source/a%2Eb",
            "sources/source/CON.native",
            "sources/source/a:b",
            "sources/source/a%",
            "sources/source/%a",
            "sources/source/%%",
            "sources/source/a/%b",
            "sources/source/a%3",
            "sources/source/a%ZZ",
            "sources/source/%FF",
            "sources/source:a",
            "sources/library/a",
            "sources/source/",
        ] {
            assert!(path_for_file(refused, Role::Source).is_err(), "{refused}");
        }
    }

    /// FR-517-AC-34: a path that leaves the directory has no name.
    #[trace("FR-517-AC-34")]
    #[test]
    fn a_parent_segment_has_no_name() {
        assert!(file_for(Role::Source, "a/../b").is_err());
        assert!(file_for(Role::Library, "..").is_err());
    }
}
