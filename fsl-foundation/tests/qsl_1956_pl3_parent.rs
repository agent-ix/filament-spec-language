// SPDX-License-Identifier: AGPL-3.0-or-later
//! Process qualification for the raw transport and typed PL-3 gateway.

#![cfg(all(target_os = "linux", feature = "native-parent-qualification"))]

use std::io::{self, Write};
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use filament_eval::CallFailure;
use filament_exact::{Cancel, CancelCause, StorageBudget, StorageClass};
use filament_semantic_value::call::InputRefusal;
use fsl_foundation::identity_text::WireLimits;
use ix_trace_rs::trace;
use rustix::time::{clock_gettime, ClockId};

use fsl_foundation::native_pl3::framing;
#[path = "../src/native_pl3_qualification/gateway_fixture.rs"]
mod gateway_fixture;
use fsl_foundation::native_pl3::native_call;
#[path = "../src/native_pl3_qualification/native_parent.rs"]
mod native_parent;
#[path = "../src/native_pl3_qualification/process_fixture.rs"]
mod process_fixture;

use framing::{write_native_request, Binding, FrameBudget, Kind};
use gateway_fixture::{bounds, exchange_budget, owners as make_owners, FUNCTION, REQUEST_ID};
use native_call::NativeCallCodec;
use native_parent::{
    run_parent, ChildLimits, MonotonicDeadline, ParentError, ParentLimits, RequestBuffer,
};
use process_fixture::{native_binding, ContentDigest, RAW_PARTIAL, RAW_REPORT};

const NATIVE_CHILD_BYTES: u64 = 128 * 1024;
const REQUEST_BYTES: usize = 1024;
const REPLY_BYTES: usize = 32;
const ENCODE_WORKSPACE: u64 = 128;
const OWNER_BYTES: u64 = 4096;
const RUN_TIME: Duration = Duration::from_secs(10);

fn child() -> &'static Path {
    Path::new(env!("CARGO_BIN_EXE_qsl_1956_pl3_child"))
}

fn limits(reply_bytes: usize) -> ParentLimits {
    ParentLimits {
        request_bytes: REQUEST_BYTES,
        reply_bytes,
        cancel_bytes: 256,
        encode_workspace_bytes: ENCODE_WORKSPACE,
        child_bytes: OWNER_BYTES,
        remaining: RUN_TIME,
    }
}

fn write_request(writer: &mut RequestBuffer, mode: u8, child: &ChildLimits) -> io::Result<()> {
    writer.write_all(&[mode])?;
    writer.write_all(&child.bytes.to_be_bytes())?;
    writer.write_all(&child.deadline.seconds.to_be_bytes())?;
    writer.write_all(&child.deadline.nanoseconds.to_be_bytes())
}

fn deadline_at(seconds: &[u8], nanoseconds: &[u8]) -> MonotonicDeadline {
    MonotonicDeadline {
        seconds: i64::from_be_bytes(seconds.try_into().unwrap()),
        nanoseconds: u32::from_be_bytes(nanoseconds.try_into().unwrap()),
    }
}

#[test]
#[trace("FR-1059-AC-8")]
fn child_enforces_its_received_byte_cap_and_deadline() {
    let mut byte_capped = [0_u8; 21];
    byte_capped[0] = RAW_REPORT;
    byte_capped[1..9].copy_from_slice(&16_u64.to_be_bytes());
    byte_capped[9..17].copy_from_slice(&i64::MAX.to_be_bytes());
    let output = run_fixture(&byte_capped);
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());

    let mut expired = [0_u8; 21];
    expired[0] = RAW_REPORT;
    expired[1..9].copy_from_slice(&32_u64.to_be_bytes());
    let output = run_fixture(&expired);
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
}

fn run_fixture(request: &[u8; 21]) -> std::process::Output {
    let mut child = Command::new(child())
        .env_clear()
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("fixture child starts");
    child
        .stdin
        .take()
        .expect("fixture stdin exists")
        .write_all(request)
        .expect("fixture request writes");
    child.wait_with_output().expect("fixture child exits")
}

#[test]
#[trace("FR-1059-AC-8")]
fn parent_process_child_observes_the_funded_cap_and_absolute_deadline() {
    let storage = StorageBudget::new(StorageClass::Workspace, OWNER_BYTES);
    let now = clock_gettime(ClockId::Monotonic);
    let mut assigned = None;
    let reply = run_parent(
        child(),
        REQUEST_ID,
        &storage,
        &Cancel::new(),
        limits(REPLY_BYTES),
        |child, wire| {
            let expected =
                OWNER_BYTES - REQUEST_BYTES as u64 - REPLY_BYTES as u64 - ENCODE_WORKSPACE;
            assert_eq!(child.bytes, expected);
            assert_eq!(
                storage.live(),
                REQUEST_BYTES as u64 + REPLY_BYTES as u64 + expected
            );
            assert!(child.deadline.seconds >= now.tv_sec + RUN_TIME.as_secs() as i64);
            assigned = Some((child.bytes, child.deadline));
            write_request(wire, RAW_REPORT, &child)
        },
    )
    .unwrap()
    .unwrap();
    let data = reply.as_bytes();
    assert_eq!(data.len(), REPLY_BYTES);
    let (cap, deadline) = assigned.unwrap();
    assert_eq!(u64::from_be_bytes(data[..8].try_into().unwrap()), cap);
    assert_eq!(deadline_at(&data[8..16], &data[16..20]), deadline);
    assert!(deadline_at(&data[20..28], &data[28..32]) < deadline);
    assert_eq!(storage.live(), REPLY_BYTES as u64);
    drop(reply);
    assert_eq!(storage.live(), 0);
}

#[test]
#[trace("FR-1059-AC-4", "FR-1059-AC-8")]
fn parent_process_reply_overflow_releases_all_transport_reservations() {
    let storage = StorageBudget::new(StorageClass::Workspace, OWNER_BYTES);
    let result = run_parent(
        child(),
        REQUEST_ID,
        &storage,
        &Cancel::new(),
        limits(REPLY_BYTES - 1),
        |child, wire| write_request(wire, RAW_REPORT, &child),
    );
    assert!(matches!(result, Err(ParentError::ReplyLimit(31))));
    assert_eq!(storage.live(), 0);
}

#[test]
#[trace("FR-1059-AC-3", "FR-1059-AC-8")]
fn parent_process_cancellation_after_child_flushes_partial_reply_publishes_nothing() {
    let folder = ReadyDir::new();
    let ready = folder.0.join("ready");
    let storage = StorageBudget::new(StorageClass::Workspace, OWNER_BYTES);
    let cancel = Cancel::new();
    let (result, live_while_child_waited) = std::thread::scope(|scope| {
        let canceller = scope.spawn(|| {
            let start = Instant::now();
            while !ready.is_file() && start.elapsed() < Duration::from_secs(8) {
                std::thread::sleep(Duration::from_millis(5));
            }
            let ready = ready.is_file();
            let live = storage.live();
            cancel.cancel(CancelCause::Requested);
            ready.then_some(live)
        });
        let result = run_parent(
            child(),
            REQUEST_ID,
            &storage,
            &cancel,
            limits(REPLY_BYTES),
            |child, wire| {
                write_request(wire, RAW_PARTIAL, &child)?;
                let path = ready.as_os_str().as_bytes();
                let length = u16::try_from(path.len())
                    .map_err(|error| io::Error::new(io::ErrorKind::InvalidInput, error))?;
                wire.write_all(&length.to_be_bytes())?;
                wire.write_all(path)
            },
        );
        (result, canceller.join().unwrap())
    });
    assert_eq!(
        live_while_child_waited,
        Some(OWNER_BYTES - ENCODE_WORKSPACE)
    );
    assert!(matches!(
        result,
        Err(ParentError::Cancelled(CancelCause::Requested))
    ));
    assert_eq!(storage.live(), 0);
}

#[test]
#[trace("FR-1059-AC-3", "FR-1059-AC-6", "FR-1059-AC-8")]
fn parent_process_retains_the_real_childs_typed_input_refusal() {
    let cancel = Cancel::new();
    let bounds = bounds(cancel.clone());
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 20);
    let wire = WireLimits::new(&bounds, &storage);
    let types = filament_semantic_value::declaration::TypeEnvironment::default();
    let owners = make_owners(&bounds, &storage, &types);
    let codec = NativeCallCodec::new(&owners, wire);
    let binding = native_binding(&wire);
    let baseline = storage.live();
    let reply_capacity = 8192;
    let limits = ParentLimits {
        request_bytes: 8192,
        reply_bytes: reply_capacity,
        encode_workspace_bytes: 32 * 1024,
        child_bytes: NATIVE_CHILD_BYTES / 2,
        ..limits(reply_capacity)
    };
    let mut budget = exchange_budget();
    let reply = run_parent(
        child(),
        REQUEST_ID,
        &storage,
        &cancel,
        limits,
        |assigned, request| {
            assert_eq!(assigned.bytes, NATIVE_CHILD_BYTES / 2);
            write_request(request, 0, &assigned)?;
            write_native_request(
                request,
                &mut budget,
                REQUEST_ID,
                Kind::Call,
                &binding,
                &wire,
                |writer| writer.string(FUNCTION),
                |writer| writer.integer(i128::from(assigned.bytes)),
                |writer| writer.bool(false),
            )?
            .map_err(framing::FrameError::from)
        },
    )
    .unwrap()
    .unwrap();

    // Success from run_parent means the child has been reaped. Only the
    // funded reply is live before decoding the response from its pipe.
    assert_eq!(storage.live(), baseline + reply_capacity as u64);
    assert_eq!(owners.leaves().reads.get(), 0);
    let result = codec
        .receive(&mut reply.as_bytes(), &mut budget, REQUEST_ID, &binding)
        .unwrap();
    drop(reply);
    assert!(matches!(
        result.as_result(),
        Err(CallFailure::Input(InputRefusal::UnknownFunction(name))) if name == FUNCTION
    ));
    assert_eq!(owners.leaves().reads.get(), 1);
    assert_eq!(storage.live(), baseline + FUNCTION.len() as u64);
    drop(result);
    assert_eq!(storage.live(), baseline);
}

#[test]
#[trace("FR-1059-AC-3")]
fn parent_process_cancel_frame_uses_the_existing_typed_reader() {
    let mut bytes = [0; 256];
    let mut cursor = io::Cursor::new(&mut bytes[..]);
    framing::write_cancel(
        &mut cursor,
        &mut framing::FrameBudget::new(256, 256),
        REQUEST_ID,
        CancelCause::Deadline,
    )
    .unwrap();
    let size = cursor.position() as usize;
    let cause = framing::read_cancel(
        &mut &bytes[..size],
        &mut framing::FrameBudget::new(256, 256),
        REQUEST_ID,
    )
    .unwrap();
    assert_eq!(cause, CancelCause::Deadline);
}

struct ReadyDir(PathBuf);

impl ReadyDir {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path =
                std::env::temp_dir().join(format!("qsl-1956-parent-{}-{id}", std::process::id()));
            match std::fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("create fixture directory: {error}"),
            }
        }
    }
}

impl Drop for ReadyDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(self.0.join("ready"));
        let _ = std::fs::remove_dir(&self.0);
    }
}
