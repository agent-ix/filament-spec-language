// SPDX-License-Identifier: AGPL-3.0-or-later
//! Child fixture for the raw Unix parent transport qualification.

#[cfg(target_os = "linux")]
fn main() -> std::io::Result<()> {
    use std::ffi::OsString;
    use std::io::{self, Read, Write};
    use std::os::unix::ffi::OsStringExt;

    use rustix::time::{clock_gettime, ClockId};

    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    // Mode, child cap, and absolute monotonic seconds/nanoseconds. This is a
    // fixture record for raw transport, independent of the semantic codec.
    let mut request = [0_u8; 21];
    input.read_exact(&mut request)?;
    let seconds = i64::from_be_bytes(request[9..17].try_into().unwrap());
    let nanos = u32::from_be_bytes(request[17..21].try_into().unwrap());
    let now = clock_gettime(ClockId::Monotonic);
    let observed_nanos = u32::try_from(now.tv_nsec)
        .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
    if nanos >= 1_000_000_000 || (seconds, nanos) <= (now.tv_sec, observed_nanos) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "expired or invalid child deadline",
        ));
    }
    match request[0] {
        0 => {
            output.write_all(&request[1..])?;
            output.write_all(&now.tv_sec.to_be_bytes())?;
            output.write_all(&observed_nanos.to_be_bytes())?;
            output.flush()
        }
        1 => {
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

#[cfg(not(target_os = "linux"))]
fn main() {}
