// SPDX-License-Identifier: AGPL-3.0-or-later
//! Child fixture for the raw parent transport and typed PL-3 gateway.

#[cfg(target_os = "linux")]
#[path = "../../src/native_pl3_qualification/framing.rs"]
#[allow(dead_code)]
mod framing;
#[cfg(target_os = "linux")]
#[path = "../../src/native_pl3_qualification/gateway_fixture.rs"]
#[allow(dead_code)]
mod gateway_fixture;
#[cfg(target_os = "linux")]
#[path = "../../src/native_pl3_qualification/native_call.rs"]
#[allow(dead_code)]
mod native_call;
#[cfg(target_os = "linux")]
#[path = "../../src/native_pl3_qualification/process_fixture.rs"]
mod process_fixture;

#[cfg(target_os = "linux")]
use framing::{Binding, FrameBudget};
#[cfg(target_os = "linux")]
use process_fixture::ContentDigest;

#[cfg(target_os = "linux")]
fn main() -> std::io::Result<()> {
    use std::ffi::OsString;
    use std::io::{self, Read, Write};
    use std::os::unix::ffi::OsStringExt;

    use process_fixture::{RAW_PARTIAL, RAW_REPORT};
    use rustix::time::{clock_gettime, ClockId};
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    let mut request = [0_u8; 21];
    input.read_exact(&mut request)?;
    let child_bytes = u64::from_be_bytes(request[1..9].try_into().unwrap());
    let seconds = i64::from_be_bytes(request[9..17].try_into().unwrap());
    let nanos = u32::from_be_bytes(request[17..21].try_into().unwrap());
    let deadline = (seconds, nanos);
    check_deadline(deadline)?;
    match request[0] {
        0 => {
            let mut first_header = [0_u8; 1];
            input.read_exact(&mut first_header)?;
            return serve_native(
                first_header[0],
                child_bytes,
                deadline,
                &mut input,
                &mut output,
            );
        }
        RAW_REPORT | RAW_PARTIAL => {}
        _ => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "unknown fixture mode",
            ))
        }
    }
    // Raw fixture record: mode, child cap, monotonic seconds and nanoseconds.
    // Native PL-3 with the fixture frame cap starts with a zero header byte.
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, child_bytes);
    match request[0] {
        RAW_REPORT => {
            let report = storage
                .reserve(32)
                .map_err(|_| io::Error::other("child fixture byte cap exceeded"))?;
            output.write_all(&request[1..])?;
            drop(report);
            let now = clock_gettime(ClockId::Monotonic);
            let observed_nanos = u32::try_from(now.tv_nsec)
                .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
            output.write_all(&now.tv_sec.to_be_bytes())?;
            output.write_all(&observed_nanos.to_be_bytes())?;
            output.flush()
        }
        RAW_PARTIAL => {
            let mut length = [0; 2];
            input.read_exact(&mut length)?;
            let mut path = [0; 1024];
            let length = usize::from(u16::from_be_bytes(length));
            let path = path
                .get_mut(..length)
                .ok_or_else(|| io::Error::other("fixture path too long"))?;
            input.read_exact(path)?;
            output.write_all(b"partial reply")?;
            output.flush()?;
            std::fs::write(
                std::path::PathBuf::from(OsString::from_vec(path.to_vec())),
                b"ready",
            )?;
            // Stay alive with stdout open until cancellation or pipe closure.
            io::copy(&mut input, &mut io::sink())?;
            Ok(())
        }
        _ => Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "unknown fixture mode",
        )),
    }
}

#[cfg(target_os = "linux")]
fn serve_native(
    first_header_byte: u8,
    child_bytes: u64,
    deadline: (i64, u32),
    input: &mut impl std::io::Read,
    output: &mut impl std::io::Write,
) -> std::io::Result<()> {
    use std::io::{self, Read};

    use filament_canonical::Node;
    use filament_eval::CallFailure;
    use filament_exact::{Cancel, StorageBudget, StorageClass};
    use filament_semantic_value::call::InputRefusal;
    use fsl_foundation::identity_text::WireLimits;

    use framing::FrameError;
    use gateway_fixture::{bounds, exchange_budget, Owners, FUNCTION};
    use native_call::NativeCallCodec;
    use process_fixture::native_binding;

    check_deadline(deadline)?;
    let storage = StorageBudget::new(StorageClass::Workspace, child_bytes);
    let bounds = bounds(Cancel::new());
    let wire = WireLimits::new(&bounds, &storage);
    let owners = Owners::default();
    let codec = NativeCallCodec::new(&owners, wire);
    let binding = native_binding(&wire);
    let mut reader = io::Cursor::new([first_header_byte]).chain(input);
    codec
        .serve(
            &mut reader,
            output,
            &mut exchange_budget(),
            &binding,
            |kind, inputs, limits, state| {
                if kind != framing::Kind::Call {
                    return Err(FrameError::Identity);
                }
                if !matches!(inputs.node(), Node::String(FUNCTION))
                    || !matches!(limits.node(), Node::Number(n) if n.text().parse::<u64>() == Ok(storage.bound()))
                    || !matches!(state.node(), Node::Bool(false))
                {
                    return Err(FrameError::Identity);
                }
                let refusal = CallFailure::Input(InputRefusal::UnknownFunction(FUNCTION.into()));
                Ok((Err(refusal), false))
            },
        )
        .map_err(|error| io::Error::other(error.to_string()))?;
    check_deadline(deadline)?;
    assert_eq!(storage.live(), 0);
    output.flush()
}

#[cfg(target_os = "linux")]
fn check_deadline(deadline: (i64, u32)) -> std::io::Result<()> {
    use rustix::time::{clock_gettime, ClockId};
    let now = clock_gettime(ClockId::Monotonic);
    let observed_nanos = u32::try_from(now.tv_nsec)
        .map_err(|error| std::io::Error::new(std::io::ErrorKind::InvalidData, error))?;
    if deadline.1 >= 1_000_000_000 || deadline <= (now.tv_sec, observed_nanos) {
        return Err(std::io::Error::new(
            std::io::ErrorKind::TimedOut,
            "expired or invalid child deadline",
        ));
    }
    Ok(())
}

#[cfg(not(target_os = "linux"))]
fn main() {}
