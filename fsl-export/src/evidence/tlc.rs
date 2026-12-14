// SPDX-License-Identifier: AGPL-3.0-or-later
//! Closed TLA+ configuration admission and regeneration for FR-1022.

use ix_trace_rs::implements;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

/// Parsed and validated TLC configuration, excluding tool-controlled entries.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Config {
    checks: BTreeSet<(String, String)>,
    assignments: Vec<(String, String)>,
    constraints: Vec<(String, String)>,
}

/// A configuration the closed grammar does not admit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct InvalidConfig(pub(crate) String);

/// One TLC counterexample state, retaining each admitted variable's value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TraceState {
    /// One-based state number from TLC's trace.
    pub(crate) number: u64,
    /// Variable names and values in this state.
    pub(crate) variables: BTreeMap<String, Value>,
}

/// The closed TLC JSON trace after checking all variable names against the
/// re-derived module's name map.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Trace {
    /// Variable names present across the trace.
    pub(crate) variables: Vec<String>,
    /// Decoded counterexample states in trace order.
    pub(crate) states: Vec<TraceState>,
    /// TLC's action labels, retained and checked against adjacent states.
    pub(crate) actions: Vec<String>,
}

/// A malformed or non-exhaustive TLC trace. This is an observation that
/// cannot settle a verdict, rather than evidence of a violation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct InvalidTrace(pub(crate) String);

/// Decode TLC's JSON error trace and bind its variables to the re-derived
/// TLA module. The state values remain JSON until a type-directed native
/// decoder interprets them.
#[implements("FR-1022-AC-18")]
pub(crate) fn decode_trace(
    bytes: &[u8],
    target_text: &str,
    name_map: &[Value],
) -> Result<Trace, InvalidTrace> {
    let root: Value = serde_json::from_slice(bytes)
        .map_err(|error| InvalidTrace(format!("trace is not valid JSON: {error}")))?;
    let root = root
        .as_object()
        .ok_or_else(|| InvalidTrace("trace root must be an object".to_owned()))?;
    if root
        .keys()
        .any(|key| !["vars", "counterexample"].contains(&key.as_str()))
    {
        return Err(InvalidTrace("trace has an unknown root member".to_owned()));
    }
    let declared = root
        .get("vars")
        .and_then(Value::as_array)
        .ok_or_else(|| InvalidTrace("trace vars must be an array".to_owned()))?;
    let mut variables = Vec::with_capacity(declared.len());
    let mut unique = BTreeSet::new();
    for value in declared {
        let name = value
            .as_str()
            .ok_or_else(|| InvalidTrace("trace variable names must be strings".to_owned()))?;
        if name.is_empty() || !unique.insert(name.to_owned()) {
            return Err(InvalidTrace(
                "trace variable names must be non-empty and unique".to_owned(),
            ));
        }
        variables.push(name.to_owned());
    }
    let module_vars = module_variables(target_text)?;
    if unique != module_vars {
        return Err(InvalidTrace(
            "trace variables do not equal the re-derived module variables".to_owned(),
        ));
    }
    let mapped = name_map
        .iter()
        .filter_map(|entry| entry.get("name").and_then(Value::as_str))
        .collect::<BTreeSet<_>>();
    if variables.iter().any(|name| !mapped.contains(name.as_str())) {
        return Err(InvalidTrace(
            "a trace variable is absent from the re-derived name map".to_owned(),
        ));
    }
    let counterexample = root
        .get("counterexample")
        .and_then(Value::as_object)
        .ok_or_else(|| InvalidTrace("trace counterexample must be an object".to_owned()))?;
    if counterexample
        .keys()
        .any(|key| !["state", "action"].contains(&key.as_str()))
    {
        return Err(InvalidTrace(
            "trace counterexample has an unknown member".to_owned(),
        ));
    }
    let encoded_states = counterexample
        .get("state")
        .and_then(Value::as_array)
        .ok_or_else(|| InvalidTrace("trace states must be an array".to_owned()))?;
    if encoded_states.is_empty() {
        return Err(InvalidTrace(
            "trace must contain an initial state".to_owned(),
        ));
    }
    let mut states = Vec::with_capacity(encoded_states.len());
    let mut previous = 0;
    for encoded in encoded_states {
        let pair = encoded
            .as_array()
            .filter(|pair| pair.len() == 2)
            .ok_or_else(|| {
                InvalidTrace("each trace state must be a [number, values] pair".to_owned())
            })?;
        let number = pair[0]
            .as_u64()
            .filter(|number| *number > previous)
            .ok_or_else(|| InvalidTrace("trace state numbers must increase".to_owned()))?;
        let values = pair[1]
            .as_object()
            .ok_or_else(|| InvalidTrace("trace state values must be an object".to_owned()))?;
        if values.len() != variables.len()
            || values.keys().any(|name| !unique.contains(name))
            || variables.iter().any(|name| !values.contains_key(name))
        {
            return Err(InvalidTrace(
                "trace state does not assign exactly the re-derived variables".to_owned(),
            ));
        }
        previous = number;
        states.push(TraceState {
            number,
            variables: values
                .iter()
                .map(|(name, value)| (name.clone(), value.clone()))
                .collect(),
        });
    }
    let encoded_actions = counterexample
        .get("action")
        .and_then(Value::as_array)
        .ok_or_else(|| InvalidTrace("trace actions must be an array".to_owned()))?;
    if encoded_actions.len() != states.len().saturating_sub(1) {
        return Err(InvalidTrace(
            "trace must have one action for every adjacent state pair".to_owned(),
        ));
    }
    let mut actions = Vec::with_capacity(encoded_actions.len());
    for (index, encoded) in encoded_actions.iter().enumerate() {
        let triple = encoded
            .as_array()
            .filter(|triple| triple.len() == 3)
            .ok_or_else(|| {
                InvalidTrace("each trace action must be a [from, label, to] triple".to_owned())
            })?;
        let from = trace_state_pair(&triple[0], &unique)?;
        let to = trace_state_pair(&triple[2], &unique)?;
        if from != states[index] || to != states[index + 1] {
            return Err(InvalidTrace(
                "trace action endpoints differ from their adjacent states".to_owned(),
            ));
        }
        let label = triple[1]
            .as_object()
            .ok_or_else(|| InvalidTrace("trace action label must be an object".to_owned()))?;
        if label
            .keys()
            .any(|key| !["name", "location"].contains(&key.as_str()))
            || label
                .get("location")
                .is_some_and(|location| !location.is_object())
        {
            return Err(InvalidTrace("trace action label is malformed".to_owned()));
        }
        let name = label
            .get("name")
            .and_then(Value::as_str)
            .filter(|name| !name.is_empty())
            .ok_or_else(|| {
                InvalidTrace("trace action name must be a non-empty string".to_owned())
            })?;
        actions.push(name.to_owned());
    }
    Ok(Trace {
        variables,
        states,
        actions,
    })
}

fn trace_state_pair(
    value: &Value,
    variables: &BTreeSet<String>,
) -> Result<TraceState, InvalidTrace> {
    let pair = value
        .as_array()
        .filter(|pair| pair.len() == 2)
        .ok_or_else(|| {
            InvalidTrace("action endpoint must be a [number, values] pair".to_owned())
        })?;
    let number = pair[0]
        .as_u64()
        .filter(|number| *number > 0)
        .ok_or_else(|| InvalidTrace("action endpoint state number is invalid".to_owned()))?;
    let values = pair[1]
        .as_object()
        .ok_or_else(|| InvalidTrace("action endpoint values must be an object".to_owned()))?;
    if values.len() != variables.len()
        || values.keys().any(|name| !variables.contains(name))
        || variables.iter().any(|name| !values.contains_key(name))
    {
        return Err(InvalidTrace(
            "action endpoint does not assign exactly the re-derived variables".to_owned(),
        ));
    }
    Ok(TraceState {
        number,
        variables: values
            .iter()
            .map(|(name, value)| (name.clone(), value.clone()))
            .collect(),
    })
}

fn module_variables(target_text: &str) -> Result<BTreeSet<String>, InvalidTrace> {
    let line = target_text
        .lines()
        .find(|line| line.starts_with("VARIABLES "))
        .ok_or_else(|| InvalidTrace("re-derived module has no VARIABLES declaration".to_owned()))?;
    let list = line
        .strip_prefix("VARIABLES ")
        .unwrap_or_default()
        .split(',')
        .map(str::trim)
        .collect::<Vec<_>>();
    let count = list.len();
    if list.is_empty()
        || list.iter().any(|name| {
            name.is_empty()
                || !name
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        })
    {
        return Err(InvalidTrace(
            "re-derived module has a malformed VARIABLES declaration".to_owned(),
        ));
    }
    let variables = list.into_iter().map(str::to_owned).collect::<BTreeSet<_>>();
    if variables.len() != count {
        return Err(InvalidTrace(
            "re-derived module repeats a variable name".to_owned(),
        ));
    }
    Ok(variables)
}

impl Config {
    /// Parse the closed line grammar and reject anything TLC could interpret
    /// as a caller-selected specification, tool directive, or continuation.
    #[implements("FR-1022-AC-16")]
    pub(crate) fn parse(bytes: &[u8]) -> Result<Self, InvalidConfig> {
        if bytes.starts_with(&[0xef, 0xbb, 0xbf]) {
            return Err(InvalidConfig(
                "a byte order mark is not admitted".to_owned(),
            ));
        }
        if !bytes.is_ascii() {
            return Err(InvalidConfig("configuration must be ASCII".to_owned()));
        }
        let text = std::str::from_utf8(bytes)
            .map_err(|_| InvalidConfig("configuration must be ASCII".to_owned()))?;
        let mut config = Self::default();
        for (index, raw) in text.split('\n').enumerate() {
            let line = raw.strip_suffix('\r').unwrap_or(raw);
            if line.is_empty() {
                continue;
            }
            if line.contains('\r') || line.starts_with('#') || line.starts_with("\\*") {
                return Err(InvalidConfig(format!("line {} is not admitted", index + 1)));
            }
            let content = line.trim_start_matches([' ', '\t']);
            let mut words = content.split_ascii_whitespace();
            let keyword = words
                .next()
                .ok_or_else(|| InvalidConfig(format!("line {} is empty", index + 1)))?;
            let rest = content[keyword.len()..].trim_start_matches([' ', '\t']);
            match keyword {
                "INVARIANT" | "PROPERTY" => {
                    let names = words.collect::<Vec<_>>();
                    if names.is_empty() || names.iter().any(|name| !identifier(name)) {
                        return Err(InvalidConfig(format!(
                            "line {} must name one or more checks",
                            index + 1
                        )));
                    }
                    for name in names {
                        config.checks.insert((keyword.to_owned(), name.to_owned()));
                    }
                }
                "CONSTRAINT" | "ACTION_CONSTRAINT" => {
                    let names = words.collect::<Vec<_>>();
                    if names.is_empty() || names.iter().any(|name| !identifier(name)) {
                        return Err(InvalidConfig(format!(
                            "line {} must name one or more bounds",
                            index + 1
                        )));
                    }
                    config.constraints.extend(
                        names
                            .into_iter()
                            .map(|name| (keyword.to_owned(), name.to_owned())),
                    );
                }
                "CONSTANT" | "CONSTANTS" => {
                    let assignments = split_values(rest).ok_or_else(|| {
                        InvalidConfig(format!("line {} has malformed assignments", index + 1))
                    })?;
                    for assignment in assignments {
                        let Some((name, value)) = assignment.split_once('=') else {
                            return Err(InvalidConfig(format!(
                                "line {} must assign a closed value",
                                index + 1
                            )));
                        };
                        let name = name.trim();
                        let value = value.trim();
                        if !identifier(name) {
                            return Err(InvalidConfig(format!(
                                "line {} has an invalid constant name",
                                index + 1
                            )));
                        }
                        if !closed_value(value) {
                            return Err(InvalidConfig(format!(
                                "line {} has a value outside the closed grammar",
                                index + 1
                            )));
                        }
                        config.assignments.push((name.to_owned(), value.to_owned()));
                    }
                }
                _ => {
                    return Err(InvalidConfig(format!(
                        "keyword {keyword:?} on line {} is not admitted",
                        index + 1
                    )))
                }
            }
        }
        Ok(config)
    }

    /// Require the export's check definition and rebuild a minimal config.
    #[implements("FR-1022-AC-17")]
    pub(crate) fn regenerate(
        &self,
        check: &str,
    ) -> Result<(String, Vec<(String, String)>), InvalidConfig> {
        if !self.checks.iter().any(|(_, name)| name == check) {
            return Err(InvalidConfig(format!(
                "configuration does not select export check {check}"
            )));
        }
        let mut out = String::from("SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n");
        for (name, value) in &self.assignments {
            out.push_str("CONSTANT ");
            out.push_str(name);
            out.push_str(" = ");
            out.push_str(value);
            out.push('\n');
        }
        for (kind, name) in &self.checks {
            out.push_str(kind);
            out.push(' ');
            out.push_str(name);
            out.push('\n');
        }
        for (kind, name) in &self.constraints {
            out.push_str(kind);
            out.push(' ');
            out.push_str(name);
            out.push('\n');
        }
        Ok((out, self.constraints.clone()))
    }
}

fn identifier(text: &str) -> bool {
    let mut bytes = text.bytes();
    bytes
        .next()
        .is_some_and(|byte| byte.is_ascii_alphabetic() || byte == b'_')
        && bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

/// The admitted constant grammar consists of names, integer and Boolean
/// literals, quoted ASCII strings, and recursively nested set/tuple literals.
fn closed_value(value: &str) -> bool {
    let mut parser = ValueParser {
        bytes: value.trim().as_bytes(),
        cursor: 0,
    };
    parser.value() && parser.skip_space() && parser.cursor == parser.bytes.len()
}

fn split_values(text: &str) -> Option<Vec<&str>> {
    let mut parts = Vec::new();
    let mut start = 0;
    let mut braces = 0usize;
    let mut tuple = 0usize;
    let mut quoted = false;
    let mut escaped = false;
    let bytes = text.as_bytes();
    for (index, byte) in bytes.iter().copied().enumerate() {
        if quoted {
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == b'"' {
                quoted = false;
            }
            continue;
        }
        match byte {
            b'"' => quoted = true,
            b'{' => braces = braces.checked_add(1)?,
            b'}' => braces = braces.checked_sub(1)?,
            b'<' if bytes.get(index + 1) == Some(&b'<') => tuple = tuple.checked_add(1)?,
            b'>' if bytes.get(index + 1) == Some(&b'>') => tuple = tuple.checked_sub(1)?,
            b',' if braces == 0 && tuple == 0 => {
                parts.push(text[start..index].trim());
                start = index + 1;
            }
            _ => {}
        }
    }
    if quoted || braces != 0 || tuple != 0 {
        return None;
    }
    parts.push(text[start..].trim());
    (!parts.iter().any(|part| part.is_empty())).then_some(parts)
}

struct ValueParser<'a> {
    bytes: &'a [u8],
    cursor: usize,
}

impl ValueParser<'_> {
    fn skip_space(&mut self) -> bool {
        while self
            .bytes
            .get(self.cursor)
            .is_some_and(u8::is_ascii_whitespace)
        {
            self.cursor += 1;
        }
        true
    }

    fn value(&mut self) -> bool {
        let mut sequences: Vec<SequenceFrame> = Vec::new();
        let mut value_required = true;

        loop {
            if value_required {
                self.skip_space();

                if let Some(sequence) = sequences.last().copied() {
                    if sequence.state == SequenceState::FirstOrClose
                        && self.starts_with(sequence.close)
                    {
                        self.advance(sequence.close.len());
                        sequences.pop();
                        if let Some(parent) = sequences.last_mut() {
                            parent.state = SequenceState::AfterValue;
                            value_required = false;
                            continue;
                        }
                        return true;
                    }
                    if sequence.state == SequenceState::ValueRequired
                        && self.starts_with(sequence.close)
                    {
                        return false;
                    }
                }

                match self.bytes.get(self.cursor).copied() {
                    Some(b'{') => {
                        self.cursor += 1;
                        if sequences.try_reserve(1).is_err() {
                            return false;
                        }
                        sequences.push(SequenceFrame {
                            close: SequenceClose::Set,
                            state: SequenceState::FirstOrClose,
                        });
                    }
                    Some(b'<') if self.bytes.get(self.cursor + 1) == Some(&b'<') => {
                        self.cursor += 2;
                        if sequences.try_reserve(1).is_err() {
                            return false;
                        }
                        sequences.push(SequenceFrame {
                            close: SequenceClose::Tuple,
                            state: SequenceState::FirstOrClose,
                        });
                    }
                    Some(b'"') => {
                        if !self.string() {
                            return false;
                        }
                        if let Some(sequence) = sequences.last_mut() {
                            sequence.state = SequenceState::AfterValue;
                            value_required = false;
                        } else {
                            return true;
                        }
                    }
                    Some(byte) if byte.is_ascii_digit() => {
                        if !self.number() {
                            return false;
                        }
                        if let Some(sequence) = sequences.last_mut() {
                            sequence.state = SequenceState::AfterValue;
                            value_required = false;
                        } else {
                            return true;
                        }
                    }
                    Some(byte) if byte.is_ascii_alphabetic() || byte == b'_' => {
                        if !self.name() {
                            return false;
                        }
                        if let Some(sequence) = sequences.last_mut() {
                            sequence.state = SequenceState::AfterValue;
                            value_required = false;
                        } else {
                            return true;
                        }
                    }
                    _ => return false,
                }
                continue;
            }

            self.skip_space();
            let Some(sequence) = sequences.last_mut() else {
                return false;
            };
            if self.starts_with(sequence.close) {
                let close_len = sequence.close.len();
                self.advance(close_len);
                sequences.pop();
                if let Some(parent) = sequences.last_mut() {
                    parent.state = SequenceState::AfterValue;
                    continue;
                }
                return true;
            }
            if self.bytes.get(self.cursor) == Some(&b',') {
                self.cursor += 1;
                sequence.state = SequenceState::ValueRequired;
                value_required = true;
                continue;
            }
            return false;
        }
    }

    fn starts_with(&self, close: SequenceClose) -> bool {
        match close {
            SequenceClose::Set => self.bytes.get(self.cursor) == Some(&b'}'),
            SequenceClose::Tuple => self.bytes[self.cursor..].starts_with(b">>"),
        }
    }

    fn advance(&mut self, count: usize) {
        self.cursor += count;
    }

    fn number(&mut self) -> bool {
        let start = self.cursor;
        while self.bytes.get(self.cursor).is_some_and(u8::is_ascii_digit) {
            self.cursor += 1;
        }
        self.cursor > start
    }

    fn name(&mut self) -> bool {
        let start = self.cursor;
        while self
            .bytes
            .get(self.cursor)
            .is_some_and(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
        {
            self.cursor += 1;
        }
        self.cursor > start
    }

    fn string(&mut self) -> bool {
        self.cursor += 1;
        while let Some(byte) = self.bytes.get(self.cursor).copied() {
            self.cursor += 1;
            match byte {
                b'"' => return true,
                b'\\' => {
                    let Some(escape) = self.bytes.get(self.cursor).copied() else {
                        return false;
                    };
                    self.cursor += 1;
                    if !matches!(escape, b'"' | b'\\' | b'n' | b't') {
                        return false;
                    }
                }
                0x20..=0x7e => {}
                _ => return false,
            }
        }
        false
    }
}

#[derive(Clone, Copy)]
struct SequenceFrame {
    close: SequenceClose,
    state: SequenceState,
}

#[derive(Clone, Copy)]
enum SequenceClose {
    Set,
    Tuple,
}

impl SequenceClose {
    fn len(self) -> usize {
        match self {
            Self::Set => 1,
            Self::Tuple => 2,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SequenceState {
    FirstOrClose,
    ValueRequired,
    AfterValue,
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1022-AC-16", "FR-1022-AC-17")]
    fn closed_configuration_is_regenerated_and_requires_the_export_check() {
        let parsed = Config::parse(
            b"INVARIANT c_Bounded\r\n  CONSTANTS N = 3, Flag = TRUE\n CONSTRAINT Bound\n",
        )
        .unwrap();
        let (generated, constraints) = parsed.regenerate("c_Bounded").unwrap();
        assert_eq!(
            constraints,
            vec![("CONSTRAINT".to_owned(), "Bound".to_owned())]
        );
        assert!(generated.starts_with("SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n"));
        assert!(generated.contains("CONSTANT N = 3\n"));
        assert!(generated.contains("CONSTANT Flag = TRUE\n"));
        assert!(generated.contains("INVARIANT c_Bounded\n"));
        assert!(parsed.regenerate("c_Other").is_err());
    }

    #[test]
    #[trace("FR-1022-AC-16")]
    fn configuration_excludes_directives_comments_and_open_values() {
        for invalid in [
            b"SPECIFICATION Spec\n".as_slice(),
            b"\xef\xbb\xbfINVARIANT c_Bounded",
            b"INVARIANT c_Bounded \\* comment",
            b"CONSTANT X = Foo <- Bar",
            b"CONSTANT X = {1, (2)}",
            b"INVARIANT c_Bounded\n  continued",
        ] {
            assert!(Config::parse(invalid).is_err(), "{invalid:?}");
        }
    }

    #[test]
    #[trace("FR-1022-AC-16")]
    fn deeply_nested_constant_values_are_parsed_without_recursion() {
        let depth = 100_000;
        let mut valid = String::with_capacity(depth * 2 + 1);
        valid.push_str(&"{".repeat(depth));
        valid.push('1');
        valid.push_str(&"}".repeat(depth));
        assert!(closed_value(&valid));

        let mut malformed = valid;
        malformed.pop();
        assert!(!closed_value(&malformed));
    }

    #[test]
    #[trace("FR-1022-AC-18")]
    fn trace_decoder_binds_every_state_to_the_rederived_name_map() {
        let text = "---- MODULE M ----\nVARIABLES v_Counter\n====\n";
        let map = [serde_json::json!({"name": "v_Counter", "node": "counter"})];
        let bytes = br#"{"vars":["v_Counter"],"counterexample":{"state":[[1,{"v_Counter":{"c1":{"fld_value":0}}}],[2,{"v_Counter":{"c1":{"fld_value":-1}}}]],"action":[[[1,{"v_Counter":{"c1":{"fld_value":0}}}],{"name":"op_Counter_dec"},[2,{"v_Counter":{"c1":{"fld_value":-1}}}]]]}}"#;
        let trace = decode_trace(bytes, text, &map).unwrap();
        assert_eq!(trace.variables, ["v_Counter"]);
        assert_eq!(trace.states.len(), 2);
        assert_eq!(trace.actions, ["op_Counter_dec"]);
        assert_eq!(
            trace.states[1].variables["v_Counter"]["c1"]["fld_value"],
            -1
        );
    }

    #[test]
    #[trace("FR-1022-AC-18")]
    fn trace_decoder_fails_closed_on_unknown_missing_or_mutated_variables() {
        let text = "---- MODULE M ----\nVARIABLES v_Counter\n====\n";
        let map = [serde_json::json!({"name": "v_Counter", "node": "counter"})];
        let valid = br#"{"vars":["v_Counter"],"counterexample":{"state":[[1,{"v_Counter":{"c1":{"fld_value":0}}}]],"action":[]}}"#;
        assert!(decode_trace(valid, text, &map).is_ok());
        let malformed = [
            br#"{"vars":["v_Counter"],"counterexample":{"state":[],"action":[]}}"#.as_slice(),
            br#"{"vars":["v_Counter"],"counterexample":{"state":[[1,{"v_Other":{}}]],"action":[]}}"#,
            br#"{"vars":["v_Counter"],"counterexample":{"state":[[1,{"v_Counter":{"c1":{}}}],[1,{"v_Counter":{"c1":{}}}]],"action":[]}}"#,
            br#"{"vars":["v_Counter"],"counterexample":{"state":[[1,{"v_Counter":{"c1":{}}}],[2,{"v_Counter":{"c1":{}}}]],"action":[]}}"#,
            br#"{"vars":["v_Counter"],"counterexample":{"state":[[1,{"v_Counter":{"c1":{}}}],[2,{"v_Counter":{"c1":{}}}]],"action":[[[1,{"v_Counter":{"c1":{}}}],{},[2,{"v_Counter":{"c1":{}}}]]]}}"#,
            br#"{"vars":["v_Counter"],"counterexample":{"state":[[1,{"v_Counter":{"c1":{}}}],[2,{"v_Counter":{"c1":{}}}]],"action":[[[1,{"v_Counter":{"c1":{}}}],{"name":"step"},[3,{"v_Counter":{"c1":{}}}]]]}}"#,
            br#"{"vars":["v_Other"],"counterexample":{"state":[[1,{"v_Other":{}}]],"action":[]}}"#,
            br#"{"vars":["v_Counter"],"counterexample":{"state":[[1,{"v_Counter":{}}]],"action":[],"other":true}}"#,
        ];
        for bytes in malformed {
            assert!(decode_trace(bytes, text, &map).is_err(), "{bytes:?}");
        }
    }
}
