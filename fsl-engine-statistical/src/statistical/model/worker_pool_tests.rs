use super::*;
use ix_trace_rs::trace;

#[trace("FR-191-AC-6", "FR-191-AC-8")]
#[test]
fn failed_send_preserves_the_earlier_in_flight_sample() {
    let (first_sender, first_worker) = std::sync::mpsc::sync_channel(1);
    let (failed_sender, failed_worker) = std::sync::mpsc::sync_channel(1);
    drop(failed_worker);
    let pool = WorkerPool {
        senders: vec![first_sender, failed_sender],
        results: Vec::new(),
    };
    let test = TestSubject {
        initial: 0,
        binding: None,
        reference: None,
    };

    let sent = pool.send_chunk(&test, 7, 0, &[0, 1], false);
    assert_eq!(sent, 1, "the second worker has disconnected");
    let WorkerCommand::Sample { index, trace, .. } = first_worker.recv().expect("sent sample");
    assert_eq!(
        (index, trace),
        (0, 0),
        "the earlier in-flight trace is still delivered after the second worker disconnects"
    );
}

#[trace("FR-191-AC-8")]
#[test]
fn resolves_the_host_ceiling_once_and_skips_it_for_one_worker() {
    let serial_queries = std::cell::Cell::new(0);
    assert_eq!(
        resolve_model_worker_count(1, || {
            serial_queries.set(serial_queries.get() + 1);
            8
        }),
        1
    );
    assert_eq!(serial_queries.get(), 0);

    let parallel_queries = std::cell::Cell::new(0);
    assert_eq!(
        resolve_model_worker_count(8, || {
            parallel_queries.set(parallel_queries.get() + 1);
            3
        }),
        3
    );
    assert_eq!(parallel_queries.get(), 1);
}
