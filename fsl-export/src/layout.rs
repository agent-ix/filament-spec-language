// SPDX-License-Identifier: AGPL-3.0-or-later
//! The target fragments and their byte positions before publishing a module.

use std::borrow::Cow;

use ix_trace_rs::implements;

enum Part {
    Syntax(Cow<'static, str>),
    Definition(String),
}

pub(super) struct Layout {
    header: String,
    parts: Vec<Part>,
    footer: Cow<'static, str>,
    position: usize,
}

impl Layout {
    pub(super) fn new(header: String, footer: impl Into<Cow<'static, str>>) -> Self {
        Self {
            position: header.len(),
            header,
            parts: Vec::new(),
            footer: footer.into(),
        }
    }

    pub(super) fn position(&self) -> usize {
        self.position
    }

    pub(super) fn syntax(&mut self, text: impl Into<Cow<'static, str>>) {
        let text = text.into();
        self.position += text.len();
        self.parts.push(Part::Syntax(text));
    }

    pub(super) fn definition(&mut self, text: String) {
        self.position += text.len();
        self.parts.push(Part::Definition(text));
    }

    /// Return the displacement of each previously planned TLA+ definition.
    pub(super) fn add_reals_import(&mut self) -> Option<usize> {
        let (_, rest) = self.header.split_once('\n')?;
        let (imports, _) = rest.split_once('\n')?;
        if imports.contains("Reals") {
            return Some(0);
        }
        const REALS: &str = ", Reals";
        let end_of_imports = self.header.len() - rest.len() + imports.len();
        self.header.insert_str(end_of_imports, REALS);
        self.position += REALS.len();
        Some(REALS.len())
    }

    /// Write each semantic definition only after its step is admitted.
    #[implements("FR-1015-AC-2", "FR-1015-AC-14", "FSpec-FR-817-AC-11")]
    pub(super) fn write(
        self,
        output_bound: u64,
        mut admit: impl FnMut() -> Result<(), u64>,
    ) -> Result<(String, u64), (&'static str, u64)> {
        let mut text = String::new();
        let mut definitions = 0;
        let mut remaining_bytes = output_bound;
        let mut append = |fragment: &str| {
            let refused = ("export.output_bytes", output_bound);
            let bytes = u64::try_from(fragment.len()).map_err(|_| refused)?;
            remaining_bytes = remaining_bytes.checked_sub(bytes).ok_or(refused)?;
            text.push_str(fragment);
            Ok(())
        };
        append(&self.header)?;
        for part in self.parts {
            match part {
                Part::Syntax(syntax) => append(&syntax)?,
                Part::Definition(definition) => {
                    admit().map_err(|bound| ("export.steps", bound))?;
                    append(&definition)?;
                    definitions += 1;
                }
            }
        }
        append(&self.footer)?;
        Ok((text, definitions))
    }
}
