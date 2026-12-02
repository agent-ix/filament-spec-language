// SPDX-License-Identifier: AGPL-3.0-or-later
//! Generated protocol sources and their saved refusal mutations use the same
//! public pipeline as the protocol-source fuzz entry.

use ix_trace_rs::trace;

#[trace("FR-218-AC-21", "FR-383-AC-4")]
#[test]
fn a_generated_protocol_round_trips_through_the_reader() {
    fsl_bench::protocol_source::check_generated_protocols();
}

#[trace(
    "FR-218-AC-2",
    "FR-218-AC-5",
    "FR-218-AC-6",
    "FR-218-AC-10",
    "FR-218-AC-11",
    "FR-218-AC-14",
    "FR-218-AC-17",
    "FR-218-AC-19",
    "FR-218-AC-22",
    "FR-218-AC-23",
    "FR-218-AC-24",
    "FR-218-AC-30",
    "FR-218-AC-31",
    "FR-218-AC-35"
)]
#[test]
fn each_fr218_mutation_is_refused_with_its_code() {
    fsl_bench::protocol_source::check_saved_mutations();
}
