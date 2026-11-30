// SPDX-License-Identifier: AGPL-3.0-or-later
//! Select EN-4 cells before building their model or sample-count preflight.

use regex::Regex;

pub(super) enum BenchmarkSelection {
    All,
    Regex(Regex),
    Exact(String),
    None,
}

impl BenchmarkSelection {
    pub(super) fn from_args<I, S>(arguments: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let mut args = arguments.into_iter().map(Into::into);
        let mut filter = None;
        let mut exact = false;
        let mut ignored = false;
        while let Some(argument) = args.next() {
            match argument.as_str() {
                "--exact" => exact = true,
                "--ignored" => ignored = true,
                "--color"
                | "-c"
                | "--save-baseline"
                | "--baseline"
                | "--baseline-lenient"
                | "--profile-time"
                | "--sample-size"
                | "--warm-up-time"
                | "--measurement-time"
                | "--nresamples"
                | "--noise-threshold"
                | "--confidence-level"
                | "--significance-level"
                | "--format"
                | "--plotting-backend"
                | "--output-format" => {
                    args.next();
                }
                _ if argument.starts_with('-') => {}
                _ if filter.is_none() => filter = Some(argument),
                _ => {}
            }
        }

        if ignored {
            return Self::None;
        }
        match filter {
            Some(filter) if exact => Self::Exact(filter),
            Some(filter) => Self::Regex(Regex::new(&filter).unwrap_or_else(|error| {
                panic!("Unable to parse '{filter}' as a regular expression: {error}")
            })),
            None => Self::All,
        }
    }

    pub(super) fn includes(&self, id: &str) -> bool {
        match self {
            Self::All => true,
            Self::Regex(regex) => regex.is_match(id),
            Self::Exact(exact) => id == exact,
            Self::None => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    #[trace("FR-191-AC-6")]
    #[test]
    fn load_baseline_flag_keeps_following_cell_filter() {
        let selection = super::BenchmarkSelection::from_args([
            "--load-baseline",
            "--baseline",
            "prior-run",
            "en4/sample/400/1",
        ]);

        assert!(selection.includes("en4/sample/400/1"));
        assert!(!selection.includes("en4/sample/120/1"));
    }

    #[trace("FR-191-AC-6")]
    #[test]
    fn exact_filter_selects_only_its_en4_cell() {
        let selection = super::BenchmarkSelection::from_args(["en4/sample/400/1", "--exact"]);

        assert!(selection.includes("en4/sample/400/1"));
        assert!(!selection.includes("en4/sample/400/2"));
    }
}
