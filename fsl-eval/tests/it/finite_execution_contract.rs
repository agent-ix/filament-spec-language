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
    charge: u32,
    result: CandidateResult,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
enum CandidateResult {
    Accepted {
        state: u32,
        origin: u32,
    },
    Rejected {
        diagnostic: &'static str,
    },
    Finding {
        code: &'static str,
        state: u32,
    },
    Stop {
        setting: &'static str,
        bound: u64,
        needed: u64,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct StepEvent {
    parent: u32,
    candidate: u32,
    charge: u32,
    result: CandidateResult,
}

fn fixture() -> Vec<Candidate> {
    vec![
        Candidate {
            parent: 0,
            index: 0,
            charge: 2,
            result: CandidateResult::Accepted {
                state: 11,
                origin: 100,
            },
        },
        Candidate {
            parent: 0,
            index: 1,
            charge: 1,
            result: CandidateResult::Rejected {
                diagnostic: "guard-false",
            },
        },
        Candidate {
            parent: 0,
            index: 2,
            charge: 3,
            result: CandidateResult::Accepted {
                state: 12,
                origin: 102,
            },
        },
        Candidate {
            parent: 1,
            index: 0,
            charge: 2,
            result: CandidateResult::Accepted {
                state: 20,
                origin: 200,
            },
        },
        Candidate {
            parent: 1,
            index: 1,
            charge: 2,
            result: CandidateResult::Finding {
                code: "invariant",
                state: 20,
            },
        },
        Candidate {
            parent: 1,
            index: 2,
            charge: 4,
            result: CandidateResult::Rejected {
                diagnostic: "undefined-clause",
            },
        },
        Candidate {
            parent: 1,
            index: 3,
            charge: 1,
            result: CandidateResult::Accepted {
                state: 21,
                origin: 203,
            },
        },
        Candidate {
            parent: 1,
            index: 4,
            charge: 5,
            result: CandidateResult::Stop {
                setting: "model_check.work_units",
                bound: 19,
                needed: 20,
            },
        },
        // This candidate must not be evaluated after the admitted stop.
        Candidate {
            parent: 2,
            index: 0,
            charge: 7,
            result: CandidateResult::Accepted {
                state: 30,
                origin: 300,
            },
        },
    ]
}

fn expand(candidates: &[Candidate], start: usize, end: usize) -> Vec<StepEvent> {
    let mut events = Vec::new();
    for candidate in &candidates[start..end] {
        events.push(StepEvent {
            parent: candidate.parent,
            candidate: candidate.index,
            charge: candidate.charge,
            result: candidate.result.clone(),
        });
        if matches!(&candidate.result, CandidateResult::Stop { .. }) {
            break;
        }
    }
    events
}

fn wire(events: &[StepEvent]) -> Vec<u8> {
    serde_json::to_vec(events).expect("fixture events serialize deterministically")
}

#[trace("FR-1070-AC-10", "FR-1070-AC-12", "TC-3315", "TC-3316", "TC-3318")]
#[test]
fn every_candidate_split_preserves_events_and_does_not_advance_past_stop() {
    let candidates = fixture();
    let reference = expand(&candidates, 0, candidates.len());
    let expected = wire(&reference);

    for split in 0..=candidates.len() {
        let mut events = expand(&candidates, 0, split);
        if !events
            .iter()
            .any(|event| matches!(&event.result, CandidateResult::Stop { .. }))
        {
            events.extend(expand(&candidates, split, candidates.len()));
        }
        assert_eq!(
            wire(&events),
            expected,
            "split at flattened boundary {split}"
        );
    }

    let mut events = Vec::new();
    for index in 0..candidates.len() {
        if events
            .iter()
            .any(|event: &StepEvent| matches!(&event.result, CandidateResult::Stop { .. }))
        {
            break;
        }
        events.extend(expand(&candidates, index, index + 1));
    }
    assert_eq!(wire(&events), expected);
    assert!(events
        .iter()
        .any(|event| event.parent == 1 && event.candidate == 4));
    assert!(!events.iter().any(|event| event.parent == 2));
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
struct Receipt {
    version: u16,
    start: u32,
    end: u32,
    event_count: u32,
    post_count: u32,
    high_water: u32,
    discriminants_valid: bool,
    transferred: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct WordSpan {
    element_bits: u8,
    alignment_bytes: u8,
    length: u32,
    initialized: u32,
}

fn validate_receipt(receipt: &Receipt, span: &WordSpan) -> Result<(), &'static str> {
    if receipt.version != 1 {
        return Err("version");
    }
    if receipt.start > receipt.end {
        return Err("range");
    }
    if receipt.event_count != receipt.end - receipt.start {
        return Err("event-count");
    }
    if receipt.post_count > receipt.event_count {
        return Err("post-count");
    }
    if receipt.high_water > span.length || receipt.high_water > span.initialized {
        return Err("high-water");
    }
    if span.element_bits != 64 {
        return Err("word-width");
    }
    if span.alignment_bytes < 8 {
        return Err("word-alignment");
    }
    if !receipt.discriminants_valid {
        return Err("discriminant");
    }
    if !receipt.transferred {
        return Err("transfer");
    }
    Ok(())
}

#[trace("FR-1070-AC-9", "FR-1070-AC-11", "TC-3314", "TC-3317")]
#[test]
fn binding_mismatches_and_malformed_receipts_are_rejected() {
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
    assert_ne!(binding, changed);
    changed = binding.clone();
    changed.subject += 1;
    assert_ne!(binding, changed);
    changed = binding.clone();
    changed.clauses.reverse();
    assert_ne!(
        binding, changed,
        "selected clause order is part of the binding"
    );
    changed = binding.clone();
    changed.semantics += 1;
    assert_ne!(binding, changed);
    changed = binding.clone();
    changed.layout += 1;
    assert_ne!(binding, changed);
    changed = binding.clone();
    changed.source_map += 1;
    assert_ne!(binding, changed);
    changed = binding.clone();
    changed.capabilities += 1;
    assert_ne!(binding, changed);

    let valid = Receipt {
        version: 1,
        start: 4,
        end: 7,
        event_count: 3,
        post_count: 2,
        high_water: 5,
        discriminants_valid: true,
        transferred: true,
    };
    let span = WordSpan {
        element_bits: 64,
        alignment_bytes: 8,
        length: 8,
        initialized: 8,
    };
    assert_eq!(validate_receipt(&valid, &span), Ok(()));
    let mut invalid = valid.clone();
    invalid.version = 2;
    assert_eq!(validate_receipt(&invalid, &span), Err("version"));
    invalid = valid.clone();
    invalid.event_count = 2;
    assert_eq!(validate_receipt(&invalid, &span), Err("event-count"));
    invalid = valid.clone();
    invalid.post_count = 4;
    assert_eq!(validate_receipt(&invalid, &span), Err("post-count"));
    invalid = valid.clone();
    invalid.high_water = 9;
    assert_eq!(validate_receipt(&invalid, &span), Err("high-water"));
    invalid = valid.clone();
    invalid.discriminants_valid = false;
    assert_eq!(validate_receipt(&invalid, &span), Err("discriminant"));
    invalid = valid.clone();
    invalid.transferred = false;
    assert_eq!(validate_receipt(&invalid, &span), Err("transfer"));
    let mut invalid_span = span.clone();
    invalid_span.element_bits = 32;
    assert_eq!(validate_receipt(&invalid, &invalid_span), Err("word-width"));
    invalid_span = span.clone();
    invalid_span.alignment_bytes = 4;
    assert_eq!(
        validate_receipt(&invalid, &invalid_span),
        Err("word-alignment")
    );
    invalid_span = span.clone();
    invalid_span.initialized = 4;
    let invalid_receipt = Receipt {
        high_water: 5,
        ..valid
    };
    assert_eq!(
        validate_receipt(&invalid_receipt, &invalid_span),
        Err("high-water")
    );
}
