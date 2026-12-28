// SPDX-License-Identifier: AGPL-3.0-or-later
//! Executable wire and segmentation fixtures for FR-1070's finite execution
//! boundary. These fixtures pin the contract; they do not claim that a native
//! finite provider is implemented or admitted yet.

use ix_trace_rs::trace;
use serde::Serialize;

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct Candidate {
    parent: u32,
    index: u32,
    charge: u64,
    action: Action,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
enum Action {
    Post {
        state: u32,
        occurrence: u32,
        origin: u32,
    },
    Reject {
        diagnostic: &'static str,
        cause: &'static str,
        locus: &'static str,
    },
    Finding {
        code: &'static str,
        state: u32,
        occurrence: u32,
    },
    Stop {
        setting: &'static str,
        bound: u64,
        needed: u64,
        cause: &'static str,
        locus: &'static str,
        losses: u8,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct StepEvent {
    parent: u32,
    candidate: u32,
    charge: u64,
    action: Action,
}

fn candidates() -> Vec<Candidate> {
    vec![
        Candidate {
            parent: 0,
            index: 0,
            charge: 2,
            action: Action::Post {
                state: 11,
                occurrence: 40,
                origin: 100,
            },
        },
        Candidate {
            parent: 0,
            index: 1,
            charge: 1,
            action: Action::Reject {
                diagnostic: "guard-false",
                cause: "undefined",
                locus: "/guard",
            },
        },
        Candidate {
            parent: 0,
            index: 2,
            charge: 3,
            action: Action::Post {
                state: 12,
                occurrence: 42,
                origin: 102,
            },
        },
        Candidate {
            parent: 1,
            index: 0,
            charge: 2,
            action: Action::Post {
                state: 20,
                occurrence: 50,
                origin: 200,
            },
        },
        Candidate {
            parent: 1,
            index: 1,
            charge: 2,
            action: Action::Finding {
                code: "invariant",
                state: 20,
                occurrence: 51,
            },
        },
        Candidate {
            parent: 1,
            index: 2,
            charge: 4,
            action: Action::Reject {
                diagnostic: "undefined-clause",
                cause: "undefined",
                locus: "/post",
            },
        },
        Candidate {
            parent: 1,
            index: 3,
            charge: 1,
            action: Action::Post {
                state: 21,
                occurrence: 53,
                origin: 203,
            },
        },
        Candidate {
            parent: 1,
            index: 4,
            charge: 5,
            action: Action::Stop {
                setting: "model_check.max_walk_steps",
                bound: 19,
                needed: 20,
                cause: "search-limit",
                locus: "/parent/1/candidate/4",
                losses: 0,
            },
        },
        Candidate {
            parent: 2,
            index: 0,
            charge: 7,
            action: Action::Post {
                state: 30,
                occurrence: 60,
                origin: 300,
            },
        },
    ]
}

fn reference_wire() -> Vec<u8> {
    // This stream is the fixed oracle vector, authored separately from the
    // segmented expansion path below. Mutating a backend event cannot mutate
    // this expected value through shared evaluation logic.
    let reference = vec![
        StepEvent {
            parent: 0,
            candidate: 0,
            charge: 2,
            action: Action::Post {
                state: 11,
                occurrence: 40,
                origin: 100,
            },
        },
        StepEvent {
            parent: 0,
            candidate: 1,
            charge: 1,
            action: Action::Reject {
                diagnostic: "guard-false",
                cause: "undefined",
                locus: "/guard",
            },
        },
        StepEvent {
            parent: 0,
            candidate: 2,
            charge: 3,
            action: Action::Post {
                state: 12,
                occurrence: 42,
                origin: 102,
            },
        },
        StepEvent {
            parent: 1,
            candidate: 0,
            charge: 2,
            action: Action::Post {
                state: 20,
                occurrence: 50,
                origin: 200,
            },
        },
        StepEvent {
            parent: 1,
            candidate: 1,
            charge: 2,
            action: Action::Finding {
                code: "invariant",
                state: 20,
                occurrence: 51,
            },
        },
        StepEvent {
            parent: 1,
            candidate: 2,
            charge: 4,
            action: Action::Reject {
                diagnostic: "undefined-clause",
                cause: "undefined",
                locus: "/post",
            },
        },
        StepEvent {
            parent: 1,
            candidate: 3,
            charge: 1,
            action: Action::Post {
                state: 21,
                occurrence: 53,
                origin: 203,
            },
        },
        StepEvent {
            parent: 1,
            candidate: 4,
            charge: 5,
            action: Action::Stop {
                setting: "model_check.max_walk_steps",
                bound: 19,
                needed: 20,
                cause: "search-limit",
                locus: "/parent/1/candidate/4",
                losses: 0,
            },
        },
    ];
    wire(&reference)
}

fn expand_range(inputs: &[Candidate], start: usize, end: usize) -> Vec<StepEvent> {
    let mut output = Vec::new();
    for input in &inputs[start..end] {
        output.push(StepEvent {
            parent: input.parent,
            candidate: input.index,
            charge: input.charge,
            action: input.action.clone(),
        });
        if matches!(&input.action, Action::Stop { .. }) {
            break;
        }
    }
    output
}

fn parent_is_complete(inputs: &[Candidate], parent: u32, start: usize, end: usize) -> bool {
    let Some(first) = inputs
        .iter()
        .position(|candidate| candidate.parent == parent)
    else {
        return false;
    };
    let last = inputs
        .iter()
        .rposition(|candidate| candidate.parent == parent)
        .expect("first candidate implies last candidate");
    start <= first && end > last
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

fn wire(events: &[StepEvent]) -> Vec<u8> {
    let mut bytes = Vec::new();
    for event in events {
        put_u16(&mut bytes, 1);
        bytes.push(match &event.action {
            Action::Reject { .. } => 0,
            Action::Stop { .. } => 1,
            Action::Finding { .. } => 2,
            Action::Post { .. } => 3,
        });
        put_u64(&mut bytes, u64::from(event.parent));
        put_u64(&mut bytes, u64::from(event.candidate));
        for _ in 0..6 {
            put_u64(&mut bytes, u64::MAX);
        }
        put_u64(
            &mut bytes,
            (u64::from(event.parent) << 32) | u64::from(event.candidate),
        );
        put_u16(&mut bytes, 1);
        put_text(&mut bytes, "model_check.max_walk_steps");
        put_u64(&mut bytes, event.charge);
        match &event.action {
            Action::Reject {
                diagnostic,
                cause,
                locus,
            } => {
                put_text(&mut bytes, diagnostic);
                put_text(&mut bytes, cause);
                put_text(&mut bytes, locus);
            }
            Action::Stop {
                setting,
                bound,
                needed,
                cause,
                locus,
                losses,
            } => {
                put_text(&mut bytes, setting);
                put_u64(&mut bytes, *bound);
                put_u64(&mut bytes, *needed);
                put_text(&mut bytes, cause);
                put_text(&mut bytes, locus);
                bytes.push(*losses);
            }
            Action::Finding {
                code,
                state,
                occurrence,
            } => {
                put_text(&mut bytes, code);
                put_u32(&mut bytes, *state);
                put_u32(&mut bytes, *occurrence);
            }
            Action::Post {
                state,
                occurrence,
                origin,
            } => {
                put_u32(&mut bytes, *state);
                put_u32(&mut bytes, *occurrence);
                put_u32(&mut bytes, *origin);
            }
        }
    }
    bytes
}

#[trace("FR-1070-AC-10", "FR-1070-AC-12", "TC-3315", "TC-3316", "TC-3318")]
#[test]
fn every_candidate_split_matches_the_fixed_reference_vector() {
    let inputs = candidates();
    let expected = reference_wire();
    for split in 0..=inputs.len() {
        let mut events = expand_range(&inputs, 0, split);
        if !events
            .iter()
            .any(|event| matches!(&event.action, Action::Stop { .. }))
        {
            events.extend(expand_range(&inputs, split, inputs.len()));
        }
        assert_eq!(
            wire(&events),
            expected,
            "split at flattened boundary {split}"
        );
    }

    let mut events = Vec::new();
    for index in 0..inputs.len() {
        if events
            .iter()
            .any(|event: &StepEvent| matches!(&event.action, Action::Stop { .. }))
        {
            break;
        }
        events.extend(expand_range(&inputs, index, index + 1));
    }
    assert_eq!(wire(&events), expected);
    assert!(events
        .iter()
        .any(|event| event.parent == 1 && event.candidate == 4));
    assert!(!events.iter().any(|event| event.parent == 2));
    assert!(!parent_is_complete(&inputs, 1, 3, 5));
    assert!(parent_is_complete(&inputs, 1, 3, 8));

    let mut wrong_backend = events;
    wrong_backend[0].charge += 1;
    assert_ne!(
        wire(&wrong_backend),
        expected,
        "a wrong charge fails the oracle gate"
    );
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct PlanBinding {
    package: u8,
    subject: u8,
    clauses: Vec<u8>,
    semantics: u16,
    layout: u16,
    source_map: u8,
    capabilities: u8,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum PrepareError {
    BindingMismatch,
    WorkLimit { bound: u64, needed: u64 },
    Cancelled,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct PreparedRequest {
    binding: PlanBinding,
    frontier: Vec<u32>,
    origins: Vec<u32>,
}

fn prepare(
    admitted: &PlanBinding,
    supplied: &PlanBinding,
    work_limit: u64,
    required_work: u64,
    cancelled: bool,
) -> Result<PreparedRequest, PrepareError> {
    if supplied != admitted {
        return Err(PrepareError::BindingMismatch);
    }
    if cancelled {
        return Err(PrepareError::Cancelled);
    }
    if required_work > work_limit {
        return Err(PrepareError::WorkLimit {
            bound: work_limit,
            needed: required_work,
        });
    }
    Ok(PreparedRequest {
        binding: supplied.clone(),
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

fn validate(receipt: &Receipt, span: &WordSpan) -> Result<(), &'static str> {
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
    if receipt.event_count != receipt.candidate_end - receipt.candidate_start {
        return Err("event-count");
    }
    if receipt.post_count > receipt.event_count || receipt.finding_count > receipt.event_count {
        return Err("outcome-count");
    }
    if receipt
        .first_stop
        .is_some_and(|index| index >= receipt.event_count)
    {
        return Err("stop-index");
    }
    if receipt
        .first_finding
        .is_some_and(|index| index >= receipt.event_count)
    {
        return Err("finding-index");
    }
    if (receipt.disposition == 1) != receipt.first_stop.is_some() {
        return Err("stop-disposition");
    }
    if (receipt.disposition == 2) != receipt.first_finding.is_some() {
        return Err("finding-disposition");
    }
    if receipt.word_high_water > span.length
        || receipt.word_high_water > span.initialized
        || receipt.output_high_water > span.initialized
    {
        return Err("high-water");
    }
    if span.element_bits != 64 {
        return Err("word-width");
    }
    if span.alignment_bytes < 8 {
        return Err("word-alignment");
    }
    if !receipt.transfer_complete {
        return Err("transfer");
    }
    Ok(())
}

fn receipt_wire(receipt: &Receipt) -> Vec<u8> {
    let mut bytes = Vec::new();
    put_u16(&mut bytes, receipt.version);
    bytes.push(receipt.disposition);
    for value in [
        receipt.parent_start,
        receipt.parent_end,
        receipt.candidate_start,
        receipt.candidate_end,
        receipt.event_count,
        receipt.post_count,
        receipt.finding_count,
        receipt.first_stop.unwrap_or(u64::MAX),
        receipt.first_finding.unwrap_or(u64::MAX),
        receipt.word_high_water,
        receipt.output_high_water,
    ] {
        put_u64(&mut bytes, value);
    }
    bytes.push(u8::from(receipt.transfer_complete));
    bytes
}

fn span_wire(span: &WordSpan, words: &[u64]) -> Vec<u8> {
    assert_eq!(
        words.len() as u64,
        span.length,
        "span payload covers its declared length"
    );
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
}

fn advance(
    inputs: &[Candidate],
    start: usize,
    budget: usize,
    cancelled: bool,
    charge_before: u64,
) -> Result<(Vec<StepEvent>, Receipt), AdvanceError> {
    if cancelled {
        return Err(AdvanceError::Cancelled);
    }
    let end = start
        .checked_add(budget)
        .ok_or(AdvanceError::CounterOverflow)?
        .min(inputs.len());
    let mut charged = charge_before;
    let mut events = Vec::new();
    for candidate in &inputs[start..end] {
        charged = charged
            .checked_add(candidate.charge)
            .ok_or(AdvanceError::CounterOverflow)?;
        events.push(StepEvent {
            parent: candidate.parent,
            candidate: candidate.index,
            charge: candidate.charge,
            action: candidate.action.clone(),
        });
        if matches!(&candidate.action, Action::Stop { .. }) {
            break;
        }
    }
    let receipt = Receipt {
        version: 1,
        disposition: if events
            .iter()
            .any(|event| matches!(&event.action, Action::Stop { .. }))
        {
            1
        } else {
            0
        },
        parent_start: u64::from(inputs[start].parent),
        parent_end: u64::from(
            events
                .last()
                .expect("budget admits at least one input")
                .parent
                + 1,
        ),
        candidate_start: u64::from(inputs[start].index),
        candidate_end: u64::from(inputs[start].index) + events.len() as u64,
        event_count: events.len() as u64,
        post_count: events
            .iter()
            .filter(|event| matches!(&event.action, Action::Post { .. }))
            .count() as u64,
        finding_count: events
            .iter()
            .filter(|event| matches!(&event.action, Action::Finding { .. }))
            .count() as u64,
        first_stop: events
            .iter()
            .position(|event| matches!(&event.action, Action::Stop { .. }))
            .map(|index| index as u64),
        first_finding: events
            .iter()
            .position(|event| matches!(&event.action, Action::Finding { .. }))
            .map(|index| index as u64),
        word_high_water: events.len() as u64,
        output_high_water: events
            .iter()
            .filter(|event| matches!(&event.action, Action::Post { .. }))
            .count() as u64,
        transfer_complete: true,
    };
    debug_assert!(charged >= charge_before);
    Ok((events, receipt))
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
fn binding_receipts_cancellation_and_overflow_are_checked() {
    let binding = PlanBinding {
        package: 1,
        subject: 2,
        clauses: vec![3, 4],
        semantics: 1,
        layout: 1,
        source_map: 5,
        capabilities: 1,
    };
    let mut changed = binding.clone();
    changed.package += 1;
    assert_eq!(
        prepare(&binding, &changed, 9, 5, false),
        Err(PrepareError::BindingMismatch)
    );
    changed = binding.clone();
    changed.subject += 1;
    assert_eq!(
        prepare(&binding, &changed, 9, 5, false),
        Err(PrepareError::BindingMismatch)
    );
    changed = binding.clone();
    changed.clauses.reverse();
    assert_eq!(
        prepare(&binding, &changed, 9, 5, false),
        Err(PrepareError::BindingMismatch)
    );
    changed = binding.clone();
    changed.semantics += 1;
    assert_eq!(
        prepare(&binding, &changed, 9, 5, false),
        Err(PrepareError::BindingMismatch)
    );
    changed = binding.clone();
    changed.layout += 1;
    assert_eq!(
        prepare(&binding, &changed, 9, 5, false),
        Err(PrepareError::BindingMismatch)
    );
    changed = binding.clone();
    changed.source_map += 1;
    assert_eq!(
        prepare(&binding, &changed, 9, 5, false),
        Err(PrepareError::BindingMismatch)
    );
    changed = binding.clone();
    changed.capabilities += 1;
    assert_eq!(
        prepare(&binding, &changed, 9, 5, false),
        Err(PrepareError::BindingMismatch)
    );

    let mut first = prepare(&binding, &binding, 5, 5, false).expect("exact limit prepares");
    assert_eq!(
        prepare(&binding, &binding, 4, 5, false),
        Err(PrepareError::WorkLimit {
            bound: 4,
            needed: 5
        })
    );
    assert_eq!(
        prepare(&binding, &binding, 5, 5, true),
        Err(PrepareError::Cancelled)
    );
    let second =
        prepare(&binding, &binding, 5, 5, false).expect("a later cache hit rechecks the request");
    first.frontier.push(9);
    first.origins.push(10);
    assert_eq!(first.frontier, vec![9]);
    assert_eq!(second.origins, Vec::<u32>::new());
    assert_eq!(second.frontier, Vec::<u32>::new());

    let span = WordSpan {
        version: 1,
        element_bits: 64,
        alignment_bytes: 8,
        length: 8,
        initialized: 8,
    };
    let receipt = Receipt {
        version: 1,
        disposition: 1,
        parent_start: 1,
        parent_end: 2,
        candidate_start: 4,
        candidate_end: 5,
        event_count: 1,
        post_count: 0,
        finding_count: 0,
        first_stop: Some(0),
        first_finding: None,
        word_high_water: 1,
        output_high_water: 0,
        transfer_complete: true,
    };
    assert_eq!(validate(&receipt, &span), Ok(()));
    let encoded_receipt = receipt_wire(&receipt);
    assert_eq!(&encoded_receipt[..3], &[1, 0, 1]);
    assert_eq!(*encoded_receipt.last().expect("transfer byte exists"), 1);
    let encoded_span = span_wire(&span, &[11, 12, 13, 14, 15, 16, 17, 18]);
    assert_eq!(&encoded_span[..4], &[1, 0, 64, 8]);
    assert_eq!(encoded_span.len(), 4 + 8 + 8 + 8 * 8);
    let mut invalid = receipt.clone();
    invalid.version = 2;
    assert_eq!(validate(&invalid, &span), Err("version"));
    invalid = receipt.clone();
    invalid.disposition = 9;
    assert_eq!(validate(&invalid, &span), Err("disposition"));
    invalid = receipt.clone();
    invalid.candidate_end = invalid.candidate_start - 1;
    assert_eq!(validate(&invalid, &span), Err("range"));
    invalid = receipt.clone();
    invalid.event_count = 2;
    assert_eq!(validate(&invalid, &span), Err("event-count"));
    invalid = receipt.clone();
    invalid.post_count = 2;
    assert_eq!(validate(&invalid, &span), Err("outcome-count"));
    invalid = receipt.clone();
    invalid.first_stop = Some(1);
    assert_eq!(validate(&invalid, &span), Err("stop-index"));
    invalid = receipt.clone();
    invalid.disposition = 0;
    assert_eq!(validate(&invalid, &span), Err("stop-disposition"));
    invalid = receipt.clone();
    invalid.word_high_water = 9;
    assert_eq!(validate(&invalid, &span), Err("high-water"));
    invalid = receipt.clone();
    invalid.transfer_complete = false;
    assert_eq!(validate(&invalid, &span), Err("transfer"));
    let mut invalid_span = span.clone();
    invalid_span.element_bits = 32;
    assert_eq!(validate(&receipt, &invalid_span), Err("word-width"));
    invalid_span = span.clone();
    invalid_span.alignment_bytes = 4;
    assert_eq!(validate(&receipt, &invalid_span), Err("word-alignment"));
    invalid_span = span;
    invalid_span.initialized = 0;
    assert_eq!(validate(&receipt, &invalid_span), Err("high-water"));

    let inputs = candidates();
    assert_eq!(
        advance(&inputs, 0, 2, true, 0),
        Err(AdvanceError::Cancelled)
    );
    assert_eq!(
        advance(&inputs, 0, 2, false, u64::MAX),
        Err(AdvanceError::CounterOverflow)
    );
    let (events, receipt) = advance(&inputs, 0, 2, false, 0).expect("bounded segment advances");
    assert_eq!(events.len(), 2);
    assert_eq!(
        validate(
            &receipt,
            &WordSpan {
                version: 1,
                element_bits: 64,
                alignment_bytes: 8,
                length: 8,
                initialized: 8
            }
        ),
        Ok(())
    );
}
