// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use fsl_foundation::Span;
use ix_trace_rs::trace;
use std::fmt;

const SPAN: Span = Span { start: 17, end: 31 };

fn raw(depth: usize) -> TemporalCause {
    (0..depth).fold(TemporalCause::MissingInterval { span: SPAN }, |cause, _| {
        TemporalCause::Multiple {
            causes: vec![cause],
        }
    })
}

struct RefusingSink {
    remaining: usize,
    written: String,
}

impl fmt::Write for RefusingSink {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let count = self.remaining.min(text.len());
        self.written.push_str(&text[..count]);
        self.remaining -= count;
        if count < text.len() {
            Err(fmt::Error)
        } else {
            Ok(())
        }
    }
}

#[trace("FR-356-AC-14")]
#[test]
fn native_cause_formatter_propagates_original_failure() {
    let value = TemporalCause::Multiple {
        causes: vec![
            TemporalCause::ClockBoundNotConstant { span: SPAN },
            TemporalCause::MissingInterval { span: SPAN },
        ],
    };
    let rendered = format!("{value:?}");
    for limit in [0, 1, 7, 31, 83, 200] {
        let mut sink = RefusingSink {
            remaining: limit,
            written: String::new(),
        };
        assert_eq!(
            fmt::write(&mut sink, format_args!("{value:?}")).is_err(),
            limit < rendered.len()
        );
        assert_eq!(sink.written.len(), limit.min(rendered.len()));
    }
}

#[derive(Default)]
struct CountSink(usize);
impl fmt::Write for CountSink {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0 += text.len();
        Ok(())
    }
}

#[trace("FR-356-AC-14")]
#[test]
fn native_cause_debug_and_drop_are_stack_safe() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let value = raw(100_000);
            let mut sink = CountSink::default();
            fmt::write(&mut sink, format_args!("{value:?}")).unwrap();
            assert!(sink.0 > 100_000);
            drop(value);
        })
        .unwrap()
        .join()
        .unwrap();
}
