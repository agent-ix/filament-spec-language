// SPDX-License-Identifier: AGPL-3.0-or-later
//! Small display adapters for user-facing diagnostic text.

use alloc::format;
use core::fmt::{self, Display, Formatter};

/// Display a string or path as quoted text with control characters escaped.
pub fn quoted(value: impl Display) -> Quoted<impl Display> {
    Quoted(value)
}

/// A value rendered inside quotes with control characters escaped.
pub struct Quoted<T>(T);

impl<T: Display> Display for Quoted<T> {
    fn fmt(&self, formatter: &mut Formatter<'_>) -> fmt::Result {
        let value = format!("{}", self.0);
        formatter.write_str("\"")?;
        for character in value.chars() {
            match character {
                '"' => formatter.write_str("\\\"")?,
                '\\' => formatter.write_str("\\\\")?,
                '\n' => formatter.write_str("\\n")?,
                '\r' => formatter.write_str("\\r")?,
                '\t' => formatter.write_str("\\t")?,
                character if character.is_control() => {
                    write!(formatter, "\\u{{{:x}}}", character as u32)?;
                }
                character => write!(formatter, "{character}")?,
            }
        }
        formatter.write_str("\"")
    }
}

#[cfg(test)]
mod tests {
    use super::quoted;
    use alloc::string::ToString;
    use std::path::Path;

    #[test]
    fn quoted_text_escapes_strings_and_paths_without_debug_syntax() {
        assert_eq!(quoted("a \"b\"\n").to_string(), "\"a \\\"b\\\"\\n\"");
        let path = Path::new("folder/name");
        assert_eq!(quoted(path.display()).to_string(), "\"folder/name\"");
        assert!(!quoted("a").to_string().contains("{ "));
    }
}
