//! Read tool releases reported by the actual bounded version probes.

use filament_process_runner::version::{ToolVersion, ToolVersionSet};
use ix_trace_rs::implements;

/// Read the Kani and CBMC pair from the launcher's version output.
#[implements("FR-017-AC-71", "FR-028-AC-23", "FR-331-AC-93")]
pub fn parse_kani_versions(text: &str) -> Option<ToolVersionSet> {
    fn release<'a>(text: &'a str, prefix: &str, annotation: &str) -> Option<&'a str> {
        let matches = text
            .lines()
            .filter_map(|line| line.trim().strip_prefix(prefix))
            .map(str::trim)
            .collect::<Vec<_>>();
        let [value] = matches.as_slice() else {
            return None;
        };
        let value = value.strip_suffix(annotation)?;
        let valid = value.starts_with(|c: char| c.is_ascii_digit())
            && !value.chars().any(char::is_whitespace)
            && value
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '-' | '+'));
        valid.then_some(value)
    }
    Some(ToolVersionSet::new([
        ToolVersion::new(
            "Kani",
            release(text, "Kani Rust Verifier ", " (cargo plugin)")?,
        ),
        ToolVersion::new("CBMC", release(text, "CBMC ", "")?),
    ]))
}

fn recognized_verus_release(version: &str) -> bool {
    let parts = version.split('.').collect::<Vec<_>>();
    let ["0", year, month, day, revision] = parts.as_slice() else {
        return false;
    };
    year.len() == 4
        && year.chars().all(|character| character.is_ascii_digit())
        && month.len() == 2
        && month.chars().all(|character| character.is_ascii_digit())
        && month
            .parse::<u8>()
            .is_ok_and(|month| (1..=12).contains(&month))
        && day.len() == 2
        && day.chars().all(|character| character.is_ascii_digit())
        && day.parse::<u8>().is_ok_and(|day| (1..=31).contains(&day))
        && revision.len() == 7
        && revision
            .chars()
            .all(|character| character.is_ascii_hexdigit())
}

/// Read the Verus release and selected Rust toolchain from its version output.
pub fn parse_verus_versions(stdout: &[u8]) -> Option<ToolVersionSet> {
    let stdout = std::str::from_utf8(stdout).ok()?;
    let component = |prefix: &str, name: &str, validate: fn(&str) -> bool| {
        let values = stdout
            .lines()
            .map(str::trim)
            .filter_map(|line| line.strip_prefix(prefix))
            .map(str::trim)
            .collect::<Vec<_>>();
        let [value] = values.as_slice() else {
            return None;
        };
        let mut fields = value.split_whitespace();
        let release = fields.next()?;
        let annotation = fields.collect::<Vec<_>>().join(" ");
        if (!annotation.is_empty()
            && annotation != "(overridden by environment variable RUSTUP_TOOLCHAIN)")
            || !validate(release)
        {
            return None;
        }
        Some(ToolVersion::new(name, release))
    };
    Some(ToolVersionSet::new([
        component("Version:", "Verus", recognized_verus_release)?,
        component("Toolchain:", "Rust toolchain", recognized_rust_toolchain)?,
    ]))
}

fn recognized_rust_toolchain(value: &str) -> bool {
    let Some((version, target)) = value.split_once('-') else {
        return false;
    };
    let version_parts = version.split('.').collect::<Vec<_>>();
    version_parts.len() >= 3
        && version_parts.iter().all(|part| {
            !part.is_empty() && part.chars().all(|character| character.is_ascii_digit())
        })
        && !target.is_empty()
        && target
            .chars()
            .all(|character| character.is_ascii_alphanumeric() || matches!(character, '-' | '_'))
}
