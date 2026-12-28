// SPDX-License-Identifier: AGPL-3.0-or-later
//! Executable wire and segmentation fixtures for FR-1070. This contract-only
//! fixture does not admit or implement a native finite provider.

use ix_trace_rs::trace;

#[derive(Clone, Debug)]
struct Candidate {
    parent: u32,
    ordinal: u32,
    charge: u64,
    rule: Rule,
}

#[derive(Clone, Debug)]
enum Rule {
    Enabled {
        occurrence: u32,
        origin: u32,
    },
    GuardFalse {
        diagnostic: &'static str,
        locus: &'static str,
    },
    InvariantViolation {
        code: &'static str,
        state: u32,
        occurrence: u32,
    },
    CandidateLimit {
        bound: u64,
        needed: u64,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Outcome {
    Rejected {
        code: &'static str,
        cause: &'static str,
        occurrence: u64,
        fields: Vec<(&'static str, &'static str)>,
    },
    Stopped {
        setting: &'static str,
        cause: &'static str,
        bound: u64,
        needed: u64,
        losses: Vec<(&'static str, u64)>,
    },
    Finding {
        kind: &'static str,
        state: u64,
        occurrence: u64,
    },
    Post {
        slot: u64,
        descriptor: &'static str,
        effects: Vec<&'static str>,
        origins: Vec<u64>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Event {
    parent: u32,
    candidate: u32,
    occurrence: u64,
    charge: u64,
    outcome: Outcome,
}

fn fixture() -> Vec<Candidate> {
    vec![
        Candidate {
            parent: 0,
            ordinal: 0,
            charge: 2,
            rule: Rule::Enabled {
                occurrence: 40,
                origin: 100,
            },
        },
        Candidate {
            parent: 0,
            ordinal: 1,
            charge: 1,
            rule: Rule::GuardFalse {
                diagnostic: "guard-false",
                locus: "/guard",
            },
        },
        Candidate {
            parent: 0,
            ordinal: 2,
            charge: 3,
            rule: Rule::Enabled {
                occurrence: 42,
                origin: 102,
            },
        },
        Candidate {
            parent: 1,
            ordinal: 0,
            charge: 2,
            rule: Rule::Enabled {
                occurrence: 50,
                origin: 200,
            },
        },
        Candidate {
            parent: 1,
            ordinal: 1,
            charge: 2,
            rule: Rule::InvariantViolation {
                code: "invariant",
                state: 20,
                occurrence: 51,
            },
        },
        Candidate {
            parent: 1,
            ordinal: 2,
            charge: 4,
            rule: Rule::GuardFalse {
                diagnostic: "undefined-clause",
                locus: "/post",
            },
        },
        Candidate {
            parent: 1,
            ordinal: 3,
            charge: 1,
            rule: Rule::Enabled {
                occurrence: 53,
                origin: 203,
            },
        },
        Candidate {
            parent: 1,
            ordinal: 4,
            charge: 5,
            rule: Rule::CandidateLimit {
                bound: 19,
                needed: 20,
            },
        },
        Candidate {
            parent: 2,
            ordinal: 0,
            charge: 7,
            rule: Rule::Enabled {
                occurrence: 60,
                origin: 300,
            },
        },
    ]
}

fn evaluate(candidate: &Candidate) -> Event {
    let occurrence = (u64::from(candidate.parent) << 32) | u64::from(candidate.ordinal);
    let outcome = match &candidate.rule {
        Rule::Enabled { occurrence, origin } => Outcome::Post {
            slot: u64::from(candidate.parent) * 3 + u64::from(candidate.ordinal),
            descriptor: "transition-v1",
            effects: vec!["state-write"],
            origins: vec![u64::from(*origin), u64::from(*occurrence)],
        },
        Rule::GuardFalse { diagnostic, locus } => Outcome::Rejected {
            code: diagnostic,
            cause: "undefined",
            occurrence,
            fields: vec![("location", locus)],
        },
        Rule::InvariantViolation {
            code,
            state,
            occurrence,
        } => Outcome::Finding {
            kind: code,
            state: u64::from(*state),
            occurrence: u64::from(*occurrence),
        },
        Rule::CandidateLimit { bound, needed } => Outcome::Stopped {
            setting: "expansion.max_candidates",
            cause: "search-limit",
            bound: *bound,
            needed: *needed,
            losses: vec![("candidate", *needed)],
        },
    };
    Event {
        parent: candidate.parent,
        candidate: candidate.ordinal,
        occurrence,
        charge: candidate.charge,
        outcome,
    }
}

fn reference_events() -> Vec<Event> {
    // Independently authored oracle rows. They are not produced by evaluate.
    vec![
        Event {
            parent: 0,
            candidate: 0,
            occurrence: 0,
            charge: 2,
            outcome: Outcome::Post {
                slot: 0,
                descriptor: "transition-v1",
                effects: vec!["state-write"],
                origins: vec![100, 40],
            },
        },
        Event {
            parent: 0,
            candidate: 1,
            occurrence: 1,
            charge: 1,
            outcome: Outcome::Rejected {
                code: "guard-false",
                cause: "undefined",
                occurrence: 1,
                fields: vec![("location", "/guard")],
            },
        },
        Event {
            parent: 0,
            candidate: 2,
            occurrence: 2,
            charge: 3,
            outcome: Outcome::Post {
                slot: 2,
                descriptor: "transition-v1",
                effects: vec!["state-write"],
                origins: vec![102, 42],
            },
        },
        Event {
            parent: 1,
            candidate: 0,
            occurrence: 1 << 32,
            charge: 2,
            outcome: Outcome::Post {
                slot: 3,
                descriptor: "transition-v1",
                effects: vec!["state-write"],
                origins: vec![200, 50],
            },
        },
        Event {
            parent: 1,
            candidate: 1,
            occurrence: (1 << 32) | 1,
            charge: 2,
            outcome: Outcome::Finding {
                kind: "invariant",
                state: 20,
                occurrence: 51,
            },
        },
        Event {
            parent: 1,
            candidate: 2,
            occurrence: (1 << 32) | 2,
            charge: 4,
            outcome: Outcome::Rejected {
                code: "undefined-clause",
                cause: "undefined",
                occurrence: (1 << 32) | 2,
                fields: vec![("location", "/post")],
            },
        },
        Event {
            parent: 1,
            candidate: 3,
            occurrence: (1 << 32) | 3,
            charge: 1,
            outcome: Outcome::Post {
                slot: 6,
                descriptor: "transition-v1",
                effects: vec!["state-write"],
                origins: vec![203, 53],
            },
        },
        Event {
            parent: 1,
            candidate: 4,
            occurrence: (1 << 32) | 4,
            charge: 5,
            outcome: Outcome::Stopped {
                setting: "expansion.max_candidates",
                cause: "search-limit",
                bound: 19,
                needed: 20,
                losses: vec![("candidate", 20)],
            },
        },
    ]
}

fn reference_wire() -> Vec<u8> {
    // Deliberately independent encoder for the fixed expected rows. A change
    // to the backend wire writer cannot silently update this oracle.
    let mut bytes = Vec::new();
    for event in reference_events() {
        bytes.extend_from_slice(&1_u16.to_le_bytes());
        let outcome_tag = match &event.outcome {
            Outcome::Rejected { .. } => 0,
            Outcome::Stopped { .. } => 1,
            Outcome::Finding { .. } => 2,
            Outcome::Post { .. } => 3,
        };
        bytes.push(outcome_tag);
        bytes.extend_from_slice(&u64::from(event.parent).to_le_bytes());
        bytes.extend_from_slice(&u64::from(event.candidate).to_le_bytes());
        for _ in 0..6 {
            bytes.extend_from_slice(&u64::MAX.to_le_bytes());
        }
        bytes.extend_from_slice(&event.occurrence.to_le_bytes());
        bytes.extend_from_slice(&1_u16.to_le_bytes());
        let name = b"expansion.max_candidates";
        bytes.extend_from_slice(&(name.len() as u32).to_le_bytes());
        bytes.extend_from_slice(name);
        bytes.extend_from_slice(&event.charge.to_le_bytes());
        match event.outcome {
            Outcome::Rejected {
                code,
                cause,
                occurrence,
                fields,
            } => {
                for text in [code.as_bytes(), cause.as_bytes()] {
                    bytes.extend_from_slice(&(text.len() as u32).to_le_bytes());
                    bytes.extend_from_slice(text);
                }
                bytes.extend_from_slice(&occurrence.to_le_bytes());
                bytes.extend_from_slice(&(fields.len() as u16).to_le_bytes());
                for (field, value) in fields {
                    for text in [field.as_bytes(), value.as_bytes()] {
                        bytes.extend_from_slice(&(text.len() as u32).to_le_bytes());
                        bytes.extend_from_slice(text);
                    }
                }
            }
            Outcome::Stopped {
                setting,
                cause,
                bound,
                needed,
                losses,
            } => {
                for text in [setting.as_bytes(), cause.as_bytes()] {
                    bytes.extend_from_slice(&(text.len() as u32).to_le_bytes());
                    bytes.extend_from_slice(text);
                }
                bytes.extend_from_slice(&bound.to_le_bytes());
                bytes.push(0); // Needed::Exact
                bytes.extend_from_slice(&needed.to_le_bytes());
                bytes.extend_from_slice(&(losses.len() as u16).to_le_bytes());
                for (field, amount) in losses {
                    bytes.extend_from_slice(&(field.len() as u32).to_le_bytes());
                    bytes.extend_from_slice(field.as_bytes());
                    bytes.extend_from_slice(&amount.to_le_bytes());
                }
            }
            Outcome::Finding {
                kind,
                state,
                occurrence,
            } => {
                bytes.extend_from_slice(&(kind.len() as u32).to_le_bytes());
                bytes.extend_from_slice(kind.as_bytes());
                bytes.extend_from_slice(&state.to_le_bytes());
                bytes.extend_from_slice(&occurrence.to_le_bytes());
            }
            Outcome::Post {
                slot,
                descriptor,
                effects,
                origins,
            } => {
                bytes.extend_from_slice(&slot.to_le_bytes());
                bytes.extend_from_slice(&(descriptor.len() as u32).to_le_bytes());
                bytes.extend_from_slice(descriptor.as_bytes());
                bytes.extend_from_slice(&(effects.len() as u32).to_le_bytes());
                for effect in effects {
                    bytes.extend_from_slice(&(effect.len() as u32).to_le_bytes());
                    bytes.extend_from_slice(effect.as_bytes());
                }
                bytes.extend_from_slice(&(origins.len() as u32).to_le_bytes());
                for origin in origins {
                    bytes.extend_from_slice(&origin.to_le_bytes());
                }
            }
        }
    }
    bytes
}

fn put_u16(bytes: &mut Vec<u8>, value: u16) {
    bytes.extend_from_slice(&value.to_le_bytes());
}
fn put_u32(bytes: &mut Vec<u8>, value: u32) {
    bytes.extend_from_slice(&value.to_le_bytes());
}
fn put_u64(bytes: &mut Vec<u8>, value: u64) {
    bytes.extend_from_slice(&value.to_le_bytes());
}
fn put_text(bytes: &mut Vec<u8>, value: &str) {
    put_u32(bytes, value.len() as u32);
    bytes.extend_from_slice(value.as_bytes());
}

fn wire(events: &[Event]) -> Vec<u8> {
    let mut bytes = Vec::new();
    for event in events {
        put_u16(&mut bytes, 1);
        bytes.push(match &event.outcome {
            Outcome::Rejected { .. } => 0,
            Outcome::Stopped { .. } => 1,
            Outcome::Finding { .. } => 2,
            Outcome::Post { .. } => 3,
        });
        put_u64(&mut bytes, u64::from(event.parent));
        put_u64(&mut bytes, u64::from(event.candidate));
        for _ in 0..6 {
            put_u64(&mut bytes, u64::MAX);
        }
        put_u64(&mut bytes, event.occurrence);
        put_u16(&mut bytes, 1);
        put_text(&mut bytes, "expansion.max_candidates");
        put_u64(&mut bytes, event.charge);
        match &event.outcome {
            Outcome::Rejected {
                code,
                cause,
                occurrence,
                fields,
            } => {
                put_text(&mut bytes, code);
                put_text(&mut bytes, cause);
                put_u64(&mut bytes, *occurrence);
                put_u16(&mut bytes, fields.len() as u16);
                for (name, value) in fields {
                    put_text(&mut bytes, name);
                    put_text(&mut bytes, value);
                }
            }
            Outcome::Stopped {
                setting,
                cause,
                bound,
                needed,
                losses,
            } => {
                put_text(&mut bytes, setting);
                put_text(&mut bytes, cause);
                put_u64(&mut bytes, *bound);
                bytes.push(0);
                put_u64(&mut bytes, *needed);
                put_u16(&mut bytes, losses.len() as u16);
                for (name, amount) in losses {
                    put_text(&mut bytes, name);
                    put_u64(&mut bytes, *amount);
                }
            }
            Outcome::Finding {
                kind,
                state,
                occurrence,
            } => {
                put_text(&mut bytes, kind);
                put_u64(&mut bytes, *state);
                put_u64(&mut bytes, *occurrence);
            }
            Outcome::Post {
                slot,
                descriptor,
                effects,
                origins,
            } => {
                put_u64(&mut bytes, *slot);
                put_text(&mut bytes, descriptor);
                put_u32(&mut bytes, effects.len() as u32);
                for effect in effects {
                    put_text(&mut bytes, effect);
                }
                put_u32(&mut bytes, origins.len() as u32);
                for origin in origins {
                    put_u64(&mut bytes, *origin);
                }
            }
        }
    }
    bytes
}

fn expand_range(inputs: &[Candidate], start: usize, end: usize) -> Vec<Event> {
    let mut events = Vec::new();
    for input in &inputs[start..end] {
        let event = evaluate(input);
        let stopped = matches!(&event.outcome, Outcome::Stopped { .. });
        events.push(event);
        if stopped {
            break;
        }
    }
    events
}

#[trace("FR-1070-AC-10", "FR-1070-AC-12", "TC-3315", "TC-3316", "TC-3318")]
#[test]
fn every_candidate_split_matches_the_independent_reference_rows() {
    let inputs = fixture();
    let expected = reference_wire();
    for split in 0..=inputs.len() {
        let mut events = expand_range(&inputs, 0, split);
        if !events
            .iter()
            .any(|event| matches!(&event.outcome, Outcome::Stopped { .. }))
        {
            events.extend(expand_range(&inputs, split, inputs.len()));
        }
        assert_eq!(
            wire(&events),
            expected,
            "split at candidate boundary {split}"
        );
    }
    let mut events = expand_range(&inputs, 0, inputs.len());
    assert_eq!(wire(&events), expected);
    assert!(!events.iter().any(|event| event.parent == 2));
    events[0].charge += 1;
    assert_ne!(
        wire(&events),
        expected,
        "rounding or charge mutation fails the independent vector"
    );
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Binding {
    package: u8,
    subject: u8,
    clauses: Vec<u8>,
    semantics: u16,
    layout: u16,
    source_map: u8,
    capabilities: u8,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct CacheEntry {
    binding: Binding,
    work: u64,
    code_bytes: u64,
    table_bytes: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct PrepareLimits {
    work: u64,
    code_bytes: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum ByteNeed {
    Exact(u64),
    Unrepresentable,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum PrepareError {
    BindingMismatch,
    WorkLimit { bound: u64, needed: u64 },
    CodeLimit { bound: u64, needed: ByteNeed },
    Cancelled,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct RequestState {
    frontier: Vec<u32>,
    origins: Vec<u32>,
}

fn prepare(
    cache: &CacheEntry,
    admitted: &Binding,
    plan: &Binding,
    limits: PrepareLimits,
    cancelled: bool,
) -> Result<RequestState, PrepareError> {
    if &cache.binding != admitted || plan != admitted {
        return Err(PrepareError::BindingMismatch);
    }
    if cancelled {
        return Err(PrepareError::Cancelled);
    }
    if cache.work > limits.work {
        return Err(PrepareError::WorkLimit {
            bound: limits.work,
            needed: cache.work,
        });
    }
    let Some(code_and_table_bytes) = cache.code_bytes.checked_add(cache.table_bytes) else {
        return Err(PrepareError::CodeLimit {
            bound: limits.code_bytes,
            needed: ByteNeed::Unrepresentable,
        });
    };
    if code_and_table_bytes > limits.code_bytes {
        return Err(PrepareError::CodeLimit {
            bound: limits.code_bytes,
            needed: ByteNeed::Exact(code_and_table_bytes),
        });
    }
    Ok(RequestState {
        frontier: Vec::new(),
        origins: Vec::new(),
    })
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Receipt {
    version: u16,
    disposition: u8,
    parent_start: u64,
    parent_end: u64,
    candidate_start: u64,
    candidate_end: u64,
    event_count: u64,
    post_count: u64,
    finding_count: u64,
    first_stop: Option<u64>,
    first_finding: Option<u64>,
    word_high_water: u64,
    output_high_water: u64,
    transfer_complete: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct WordSpan {
    version: u16,
    element_bits: u8,
    alignment_bytes: u8,
    length: u64,
    initialized: u64,
}

fn validate(
    receipt: &Receipt,
    span: &WordSpan,
    events: &[Event],
    inputs: &[Candidate],
    parent_count: u64,
) -> Result<(), &'static str> {
    if receipt.version != 1 || span.version != 1 {
        return Err("version");
    }
    if receipt.disposition > 4 {
        return Err("disposition");
    }
    if receipt.parent_start > receipt.parent_end || receipt.candidate_start > receipt.candidate_end
    {
        return Err("range");
    }
    if receipt.parent_end > parent_count || receipt.candidate_end > inputs.len() as u64 {
        return Err("request-range");
    }
    if receipt.event_count != receipt.candidate_end - receipt.candidate_start {
        return Err("event-count");
    }
    if receipt.event_count != events.len() as u64 {
        return Err("event-count");
    }
    let start = usize::try_from(receipt.candidate_start).map_err(|_| "request-range")?;
    let end = usize::try_from(receipt.candidate_end).map_err(|_| "request-range")?;
    for (event, input) in events.iter().zip(&inputs[start..end]) {
        if event.parent != input.parent || event.candidate != input.ordinal {
            return Err("event-position");
        }
    }
    if receipt.post_count > receipt.event_count || receipt.finding_count > receipt.event_count {
        return Err("outcome-count");
    }
    if receipt.first_stop.is_some_and(|i| i >= receipt.event_count) {
        return Err("stop-index");
    }
    if receipt
        .first_finding
        .is_some_and(|i| i >= receipt.event_count)
    {
        return Err("finding-index");
    }
    if receipt.first_stop.is_some() && receipt.first_stop == receipt.first_finding {
        return Err("overlapping-outcomes");
    }
    if receipt.word_high_water > span.length || receipt.output_high_water > span.length {
        return Err("high-water");
    }
    if span.initialized > span.length
        || receipt.word_high_water > span.initialized
        || receipt.output_high_water > span.initialized
    {
        return Err("initialized");
    }
    if span.element_bits != 64 {
        return Err("word-width");
    }
    if span.alignment_bytes < 8 {
        return Err("word-alignment");
    }
    let first_stop = events
        .iter()
        .position(|event| matches!(&event.outcome, Outcome::Stopped { .. }))
        .map(|index| index as u64);
    let first_finding = events
        .iter()
        .position(|event| matches!(&event.outcome, Outcome::Finding { .. }))
        .map(|index| index as u64);
    if receipt.first_stop != first_stop || receipt.first_finding != first_finding {
        return Err("event-index");
    }
    let post_count = events
        .iter()
        .filter(|event| matches!(&event.outcome, Outcome::Post { .. }))
        .count() as u64;
    let finding_count = events
        .iter()
        .filter(|event| matches!(&event.outcome, Outcome::Finding { .. }))
        .count() as u64;
    if receipt.post_count != post_count || receipt.finding_count != finding_count {
        return Err("outcome-count");
    }
    let mut output_high_water = 0;
    for event in events {
        if let Outcome::Post { slot, .. } = &event.outcome {
            if *slot >= span.initialized {
                return Err("output-slot");
            }
            output_high_water = output_high_water.max(*slot + 1);
        }
    }
    if receipt.output_high_water != output_high_water {
        return Err("high-water");
    }
    if !receipt.transfer_complete {
        return Err("transfer");
    }
    Ok(())
}

fn receipt_wire(r: &Receipt) -> Vec<u8> {
    let mut b = Vec::new();
    put_u16(&mut b, r.version);
    b.push(r.disposition);
    for value in [
        r.parent_start,
        r.parent_end,
        r.candidate_start,
        r.candidate_end,
        r.event_count,
        r.post_count,
        r.finding_count,
        r.first_stop.unwrap_or(u64::MAX),
        r.first_finding.unwrap_or(u64::MAX),
        r.word_high_water,
        r.output_high_water,
    ] {
        put_u64(&mut b, value);
    }
    b.push(u8::from(r.transfer_complete));
    b
}

fn span_wire(span: &WordSpan, words: &[u64]) -> Vec<u8> {
    assert_eq!(words.len() as u64, span.length);
    let mut bytes = Vec::new();
    put_u16(&mut bytes, span.version);
    bytes.push(span.element_bits);
    bytes.push(span.alignment_bytes);
    put_u64(&mut bytes, span.length);
    put_u64(&mut bytes, span.initialized);
    for word in words {
        put_u64(&mut bytes, *word);
    }
    bytes
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum AdvanceError {
    Cancelled,
    CounterOverflow,
    Terminal,
}

#[derive(Default)]
struct Resident {
    next: usize,
    committed_parent_end: u64,
    charged: u64,
    terminal: bool,
    settled_finding: bool,
    staged_finding_parents: Vec<u32>,
}

impl Resident {
    fn advance(
        &mut self,
        inputs: &[Candidate],
        budget: usize,
        cancelled: bool,
    ) -> Result<(Vec<Event>, Receipt), AdvanceError> {
        if cancelled {
            return Err(AdvanceError::Cancelled);
        }
        if self.terminal {
            return Err(AdvanceError::Terminal);
        }
        let start = self.next;
        if budget == 0 || start >= inputs.len() {
            return Ok((
                Vec::new(),
                Receipt {
                    version: 1,
                    disposition: if self.settled_finding { 2 } else { 0 },
                    parent_start: self.committed_parent_end,
                    parent_end: self.committed_parent_end,
                    candidate_start: start as u64,
                    candidate_end: start as u64,
                    event_count: 0,
                    post_count: 0,
                    finding_count: 0,
                    first_stop: None,
                    first_finding: None,
                    word_high_water: 0,
                    output_high_water: 0,
                    transfer_complete: true,
                },
            ));
        }
        let end = start.saturating_add(budget).min(inputs.len());
        let mut events = Vec::new();
        let mut next = start;
        let mut charged = self.charged;
        let mut counter_overflow = false;
        for input in &inputs[start..end] {
            let Some(next_charge) = charged.checked_add(input.charge) else {
                counter_overflow = true;
                break;
            };
            charged = next_charge;
            let event = evaluate(input);
            let stopped = matches!(&event.outcome, Outcome::Stopped { .. });
            events.push(event);
            next += 1;
            if stopped {
                break;
            }
        }
        let first_stop = events
            .iter()
            .position(|e| matches!(&e.outcome, Outcome::Stopped { .. }))
            .map(|i| i as u64);
        let first_finding = events
            .iter()
            .position(|e| matches!(&e.outcome, Outcome::Finding { .. }))
            .map(|i| i as u64);
        for event in &events {
            if matches!(&event.outcome, Outcome::Finding { .. }) {
                self.staged_finding_parents.push(event.parent);
            }
        }
        let last_processed = next.saturating_sub(1);
        let stop_parent = first_stop.map(|i| events[i as usize].parent);
        let mut parent_end = self.committed_parent_end;
        while let Some(parent) = inputs
            .iter()
            .find(|c| u64::from(c.parent) == parent_end)
            .map(|c| c.parent)
        {
            if stop_parent == Some(parent) {
                break;
            }
            let last = inputs
                .iter()
                .rposition(|c| c.parent == parent)
                .expect("parent exists");
            if last > last_processed {
                break;
            }
            parent_end += 1;
        }
        if let Some(stopped_parent) = stop_parent {
            self.staged_finding_parents
                .retain(|parent| *parent != stopped_parent);
        }
        let committed_finding = self
            .staged_finding_parents
            .iter()
            .any(|parent| u64::from(*parent) < parent_end);
        self.settled_finding |= committed_finding;
        if counter_overflow && !self.settled_finding {
            return Err(AdvanceError::CounterOverflow);
        }
        self.staged_finding_parents
            .retain(|parent| u64::from(*parent) >= parent_end);
        let output_high_water = events
            .iter()
            .filter_map(|event| match &event.outcome {
                Outcome::Post { slot, .. } => Some(slot + 1),
                _ => None,
            })
            .max()
            .unwrap_or(0);
        let receipt = Receipt {
            version: 1,
            disposition: if self.settled_finding {
                2
            } else if first_stop.is_some() {
                1
            } else if counter_overflow {
                4
            } else {
                0
            },
            parent_start: self.committed_parent_end,
            parent_end,
            candidate_start: start as u64,
            candidate_end: next as u64,
            event_count: events.len() as u64,
            post_count: events
                .iter()
                .filter(|e| matches!(&e.outcome, Outcome::Post { .. }))
                .count() as u64,
            finding_count: events
                .iter()
                .filter(|e| matches!(&e.outcome, Outcome::Finding { .. }))
                .count() as u64,
            first_stop,
            first_finding,
            word_high_water: events.len() as u64,
            output_high_water,
            transfer_complete: true,
        };
        self.next = next;
        self.charged = charged;
        self.committed_parent_end = parent_end;
        self.terminal = first_stop.is_some() || counter_overflow;
        Ok((events, receipt))
    }
}

#[trace(
    "FR-1070-AC-9",
    "FR-1070-AC-11",
    "FR-1070-AC-12",
    "TC-3314",
    "TC-3317",
    "TC-3318"
)]
#[test]
fn cache_receipts_resident_advances_and_stops_are_checked() {
    let binding = Binding {
        package: 1,
        subject: 2,
        clauses: vec![3, 4],
        semantics: 1,
        layout: 1,
        source_map: 5,
        capabilities: 1,
    };
    let cache = CacheEntry {
        binding: binding.clone(),
        work: 5,
        code_bytes: 7,
        table_bytes: 11,
    };
    let limits = PrepareLimits {
        work: 5,
        code_bytes: 18,
    };
    let mut changed = binding.clone();
    changed.package += 1;
    assert_eq!(
        prepare(&cache, &binding, &changed, limits, false),
        Err(PrepareError::BindingMismatch)
    );
    changed = binding.clone();
    changed.subject += 1;
    assert_eq!(
        prepare(&cache, &binding, &changed, limits, false),
        Err(PrepareError::BindingMismatch)
    );
    changed = binding.clone();
    changed.clauses.reverse();
    assert_eq!(
        prepare(&cache, &binding, &changed, limits, false),
        Err(PrepareError::BindingMismatch)
    );
    changed = binding.clone();
    changed.semantics += 1;
    assert_eq!(
        prepare(&cache, &binding, &changed, limits, false),
        Err(PrepareError::BindingMismatch)
    );
    changed = binding.clone();
    changed.layout += 1;
    assert_eq!(
        prepare(&cache, &binding, &changed, limits, false),
        Err(PrepareError::BindingMismatch)
    );
    changed = binding.clone();
    changed.source_map += 1;
    assert_eq!(
        prepare(&cache, &binding, &changed, limits, false),
        Err(PrepareError::BindingMismatch)
    );
    changed = binding.clone();
    changed.capabilities += 1;
    assert_eq!(
        prepare(&cache, &binding, &changed, limits, false),
        Err(PrepareError::BindingMismatch)
    );
    let mut first = prepare(&cache, &binding, &binding, limits, false)
        .expect("exact cached limits are admitted");
    assert_eq!(
        prepare(
            &cache,
            &binding,
            &binding,
            PrepareLimits {
                code_bytes: 17,
                ..limits
            },
            false
        ),
        Err(PrepareError::CodeLimit {
            bound: 17,
            needed: ByteNeed::Exact(18)
        })
    );
    let overflowing_cache = CacheEntry {
        code_bytes: u64::MAX,
        table_bytes: 1,
        ..cache.clone()
    };
    assert_eq!(
        prepare(
            &overflowing_cache,
            &binding,
            &binding,
            PrepareLimits {
                code_bytes: u64::MAX,
                ..limits
            },
            false
        ),
        Err(PrepareError::CodeLimit {
            bound: u64::MAX,
            needed: ByteNeed::Unrepresentable
        })
    );
    assert_eq!(
        prepare(
            &cache,
            &binding,
            &binding,
            PrepareLimits { work: 4, ..limits },
            false
        ),
        Err(PrepareError::WorkLimit {
            bound: 4,
            needed: 5
        })
    );
    assert_eq!(
        prepare(&cache, &binding, &binding, limits, true),
        Err(PrepareError::Cancelled)
    );
    first.frontier.push(7);
    first.origins.push(9);
    let second = prepare(&cache, &binding, &binding, limits, false)
        .expect("cache hit has fresh request state");
    assert_eq!(second.frontier, Vec::<u32>::new());
    assert_eq!(second.origins, Vec::<u32>::new());

    let span = WordSpan {
        version: 1,
        element_bits: 64,
        alignment_bytes: 8,
        length: 8,
        initialized: 8,
    };
    let encoded_span = span_wire(&span, &[11, 0, 12, 20, 0, 0, 21, 0]);
    assert_eq!(&encoded_span[..4], &[1, 0, 64, 8]);
    assert_eq!(encoded_span.len(), 4 + 16 + 8 * 8);
    let valid_events = reference_events();
    let valid_inputs = fixture();
    let valid = Receipt {
        version: 1,
        disposition: 1,
        parent_start: 0,
        parent_end: 1,
        candidate_start: 3,
        candidate_end: 8,
        event_count: 5,
        post_count: 2,
        finding_count: 1,
        first_stop: Some(4),
        first_finding: Some(1),
        word_high_water: 5,
        output_high_water: 7,
        transfer_complete: true,
    };
    assert_eq!(
        validate(&valid, &span, &valid_events[3..8], &valid_inputs, 3),
        Ok(()),
        "a staged finding can precede a stop in one parent expansion"
    );
    let mut bad = valid.clone();
    bad.version = 2;
    assert_eq!(
        validate(&bad, &span, &valid_events[3..8], &valid_inputs, 3),
        Err("version")
    );
    bad = valid.clone();
    bad.disposition = 5;
    assert_eq!(
        validate(&bad, &span, &valid_events[3..8], &valid_inputs, 3),
        Err("disposition")
    );
    bad = valid.clone();
    bad.candidate_end = 2;
    assert_eq!(
        validate(&bad, &span, &valid_events[3..8], &valid_inputs, 3),
        Err("range")
    );
    bad = valid.clone();
    bad.event_count = 2;
    assert_eq!(
        validate(&bad, &span, &valid_events[3..8], &valid_inputs, 3),
        Err("event-count")
    );
    bad = valid.clone();
    bad.post_count = 6;
    assert_eq!(
        validate(&bad, &span, &valid_events[3..8], &valid_inputs, 3),
        Err("outcome-count")
    );
    bad = valid.clone();
    bad.first_stop = Some(5);
    assert_eq!(
        validate(&bad, &span, &valid_events[3..8], &valid_inputs, 3),
        Err("stop-index")
    );
    bad = valid.clone();
    bad.first_finding = Some(5);
    assert_eq!(
        validate(&bad, &span, &valid_events[3..8], &valid_inputs, 3),
        Err("finding-index")
    );
    bad = valid.clone();
    bad.first_finding = bad.first_stop;
    assert_eq!(
        validate(&bad, &span, &valid_events[3..8], &valid_inputs, 3),
        Err("overlapping-outcomes")
    );
    bad = valid.clone();
    bad.word_high_water = 9;
    assert_eq!(
        validate(&bad, &span, &valid_events[3..8], &valid_inputs, 3),
        Err("high-water")
    );
    bad = valid.clone();
    bad.transfer_complete = false;
    assert_eq!(
        validate(&bad, &span, &valid_events[3..8], &valid_inputs, 3),
        Err("transfer")
    );
    let mut malformed_span = span.clone();
    malformed_span.initialized = 9;
    assert_eq!(
        validate(
            &valid,
            &malformed_span,
            &valid_events[3..8],
            &valid_inputs,
            3
        ),
        Err("initialized")
    );
    malformed_span = span.clone();
    malformed_span.element_bits = 32;
    assert_eq!(
        validate(
            &valid,
            &malformed_span,
            &valid_events[3..8],
            &valid_inputs,
            3
        ),
        Err("word-width")
    );
    malformed_span = span.clone();
    malformed_span.alignment_bytes = 4;
    assert_eq!(
        validate(
            &valid,
            &malformed_span,
            &valid_events[3..8],
            &valid_inputs,
            3
        ),
        Err("word-alignment")
    );
    assert_eq!(
        validate(&valid, &span, &valid_events[3..8], &valid_inputs, 0),
        Err("request-range")
    );
    let mut shifted = valid.clone();
    shifted.candidate_start += 1;
    shifted.candidate_end += 1;
    assert_eq!(
        validate(&shifted, &span, &valid_events[3..8], &valid_inputs, 3),
        Err("event-position")
    );
    let mut forged_events = valid_events[3..8].to_vec();
    forged_events[0].parent = 99;
    assert_eq!(
        validate(&valid, &span, &forged_events, &valid_inputs, 3),
        Err("event-position")
    );
    forged_events = valid_events[3..8].to_vec();
    forged_events[0].outcome = Outcome::Post {
        slot: 99,
        descriptor: "transition-v1",
        effects: vec!["state-write"],
        origins: vec![200, 50],
    };
    assert_eq!(
        validate(&valid, &span, &forged_events, &valid_inputs, 3),
        Err("output-slot")
    );
    let mut split_finding = Resident::default();
    let (_, before_parent_commit) = split_finding
        .advance(&fixture(), 5, false)
        .expect("candidate range ends inside the next parent");
    assert_eq!(before_parent_commit.parent_end, 1);
    assert_eq!(before_parent_commit.disposition, 0);
    assert_eq!(before_parent_commit.first_finding, Some(4));
    let mut no_stop = fixture();
    no_stop[7].rule = Rule::Enabled {
        occurrence: 54,
        origin: 204,
    };
    let mut split_commit = Resident::default();
    let (_, first_segment) = split_commit
        .advance(&no_stop, 5, false)
        .expect("first segment stages its parent finding");
    assert_eq!(first_segment.disposition, 0);
    let (_, completing_segment) = split_commit
        .advance(&no_stop, 4, false)
        .expect("second segment completes the parent");
    assert_eq!(completing_segment.disposition, 2);
    assert_eq!(completing_segment.parent_end, 3);
    let (_, exhausted_after_finding) = split_commit
        .advance(&no_stop, 1, false)
        .expect("an exhausted advance preserves the settled finding");
    assert_eq!(exhausted_after_finding.disposition, 2);

    // An earlier canonical parent finding wins over a later parent stop,
    // whether both arrive in one segment or across resident advances.
    let mut earlier_finding = fixture();
    earlier_finding[1].rule = Rule::InvariantViolation {
        code: "invariant-violation",
        state: 10,
        occurrence: 41,
    };
    let mut one_segment = Resident::default();
    let (_, one_receipt) = one_segment
        .advance(&earlier_finding, 8, false)
        .expect("later stop is observed after earlier parent settles");
    assert_eq!(one_receipt.disposition, 2);
    assert_eq!(one_receipt.parent_end, 1);
    let mut split_segments = Resident::default();
    let (_, first_receipt) = split_segments
        .advance(&earlier_finding, 3, false)
        .expect("first parent settles before the later stop");
    assert_eq!(first_receipt.disposition, 2);
    let (_, second_receipt) = split_segments
        .advance(&earlier_finding, 5, false)
        .expect("resident finding remains settled");
    assert_eq!(second_receipt.disposition, 2);

    let mut overflow_after_finding = Resident {
        charged: u64::MAX - 6,
        ..Resident::default()
    };
    let (_, earlier_found) = overflow_after_finding
        .advance(&earlier_finding, 8, false)
        .expect("a later parent overflow cannot erase an earlier finding");
    assert_eq!(earlier_found.disposition, 2);
    assert_eq!(earlier_found.parent_end, 1);

    let mut resident = Resident::default();
    let (partial, r0) = resident
        .advance(&fixture(), 2, false)
        .expect("partial parent expands");
    assert_eq!(partial.len(), 2);
    assert_eq!((r0.parent_start, r0.parent_end), (0, 0));
    assert_eq!(validate(&r0, &span, &partial, &fixture(), 3), Ok(()));
    let (empty, r_empty) = resident
        .advance(&fixture(), 0, false)
        .expect("zero budget is empty");
    assert!(empty.is_empty());
    assert_eq!(r_empty.event_count, 0);
    assert_eq!(validate(&r_empty, &span, &empty, &fixture(), 3), Ok(()));
    let (complete, r1) = resident
        .advance(&fixture(), 1, false)
        .expect("parent continuation completes");
    assert_eq!(complete.len(), 1);
    assert_eq!((r1.parent_start, r1.parent_end), (0, 1));
    assert_eq!(validate(&r1, &span, &complete, &fixture(), 3), Ok(()));
    let (tail, r2) = resident
        .advance(&fixture(), 6, false)
        .expect("next parent is expanded");
    assert!(tail
        .iter()
        .any(|event| matches!(&event.outcome, Outcome::Finding { .. })));
    assert!(tail.iter().any(|event| matches!(
        &event.outcome,
        Outcome::Stopped {
            setting: "expansion.max_candidates",
            cause: "search-limit",
            ..
        }
    )));
    assert_eq!(r2.disposition, 1);
    assert!(r2.first_finding.is_some() && r2.first_stop.is_some());
    assert_eq!(validate(&r2, &span, &tail, &fixture(), 3), Ok(()));
    assert_eq!(receipt_wire(&r2).len(), 3 + 11 * 8 + 1);
    assert!(!tail.iter().any(|event| event.parent == 2));
    assert_eq!(
        resident.advance(&fixture(), 1, false),
        Err(AdvanceError::Terminal)
    );

    let mut cancelled = Resident::default();
    assert_eq!(
        cancelled.advance(&fixture(), 1, true),
        Err(AdvanceError::Cancelled)
    );
    let mut overflowing = Resident {
        charged: u64::MAX,
        ..Resident::default()
    };
    assert_eq!(
        overflowing.advance(&fixture(), 1, false),
        Err(AdvanceError::CounterOverflow)
    );
}
