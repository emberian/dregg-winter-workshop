//! A single encrypted DPW connection for the lifetime of one funded lease.
//! The host provides blocking stream I/O from a dedicated Web Worker. No
//! control messages, prompt bytes, model weights or sketch data use this ABI.
use std::{
    cell::Cell,
    io::{self, Read, Write},
    net::Shutdown,
    time::Duration,
};

#[link(wasm_import_module = "dpw")]
extern "C" {
    fn open() -> i32;
    fn read(ptr: *mut u8, len: usize, timeout_ms: i32) -> i32;
    fn write(ptr: *const u8, len: usize, timeout_ms: i32) -> i32;
    fn close() -> i32;
}

pub struct Stream {
    open: bool,
    read_ms: Cell<i32>,
    write_ms: Cell<i32>,
}

fn timeout_ms(duration: Option<Duration>) -> io::Result<i32> {
    let Some(duration) = duration.filter(|d| !d.is_zero()) else {
        return Err(io::Error::other("DPW requires a finite timeout"));
    };
    Ok(duration
        .as_nanos()
        .div_ceil(1_000_000)
        .min(i32::MAX as u128) as i32)
}

fn count(n: i32, len: usize) -> io::Result<usize> {
    if n < 0 || n as usize > len {
        return Err(io::Error::other("DPW transport failed"));
    }
    Ok(n as usize)
}

impl Stream {
    pub fn connect() -> io::Result<Self> {
        // SAFETY: no arguments. The host allows only one live connection.
        if unsafe { open() } != 0 {
            return Err(io::Error::other("could not open DPW transport"));
        }
        Ok(Self {
            open: true,
            read_ms: Cell::new(15_000),
            write_ms: Cell::new(15_000),
        })
    }

    pub fn set_read_timeout(&self, timeout: Option<Duration>) -> io::Result<()> {
        self.read_ms.set(timeout_ms(timeout)?);
        Ok(())
    }

    pub fn set_write_timeout(&self, timeout: Option<Duration>) -> io::Result<()> {
        self.write_ms.set(timeout_ms(timeout)?);
        Ok(())
    }

    pub fn shutdown(&mut self, _: Shutdown) -> io::Result<()> {
        // SAFETY: close the host connection at most once, including Drop.
        if std::mem::take(&mut self.open) && unsafe { close() } != 0 {
            return Err(io::Error::other("DPW close failed"));
        }
        Ok(())
    }
}

impl Drop for Stream {
    fn drop(&mut self) {
        let _ = self.shutdown(Shutdown::Both);
    }
}

impl Read for Stream {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        // SAFETY: synchronous host call with exclusive access to the slice.
        let n = unsafe { read(buf.as_mut_ptr(), buf.len(), self.read_ms.get()) };
        count(n, buf.len())
    }
}

impl Write for Stream {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        // SAFETY: the host copies the borrowed slice before returning.
        let n = unsafe { write(buf.as_ptr(), buf.len(), self.write_ms.get()) };
        count(n, buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn host_counts_and_deadlines_stay_bounded() {
        assert_eq!(count(0, 1).unwrap(), 0);
        assert_eq!(count(2, 3).unwrap(), 2);
        assert!(count(4, 3).is_err());
        assert!(count(-1, 3).is_err());
        assert_eq!(timeout_ms(Some(Duration::from_nanos(1))).unwrap(), 1);
        assert_eq!(timeout_ms(Some(Duration::from_secs(30))).unwrap(), 30_000);
        assert!(timeout_ms(Some(Duration::ZERO)).is_err());
        assert!(timeout_ms(None).is_err());
    }
}
