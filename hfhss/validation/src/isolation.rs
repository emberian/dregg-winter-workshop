use crate::invalid;
use std::{io, os::unix::net::UnixStream, path::Path};

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
mod linux {
    use super::*;
    use crate::ensure;
    use std::{
        fs::File,
        os::{
            fd::{AsRawFd, FromRawFd, OwnedFd},
            raw::{c_int, c_long},
        },
    };
    unsafe extern "C" {
        fn syscall(number: c_long, ...) -> c_long;
        fn prctl(option: c_int, ...) -> c_int;
        fn getsockopt(
            fd: c_int,
            level: c_int,
            opt: c_int,
            value: *mut [u32; 3],
            length: *mut u32,
        ) -> c_int;
    }
    fn checked(v: c_long) -> io::Result<c_long> {
        if v < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(v)
        }
    }
    pub fn peer(sock: &UnixStream) -> io::Result<u32> {
        let mut creds = [0; 3];
        let mut len = 12;
        // Linux SO_PEERCRED returns struct ucred { pid_t, uid_t, gid_t }.
        checked(unsafe { getsockopt(sock.as_raw_fd(), 1, 17, &mut creds, &mut len) } as c_long)?;
        ensure(len == 12, "short peer credentials")?;
        Ok(creds[0])
    }
    pub fn restrict(dir: &Path) -> io::Result<()> {
        // Landlock ABI 3, filesystem access bits through TRUNCATE. Omit
        // REFER to disallow cross-directory renames even within our domain.
        const CREATE: c_long = 444;
        const ADD: c_long = 445;
        const RESTRICT: c_long = 446;
        const READ: u64 = 1 << 2;
        let handled = (1u64 << 15) - 1;
        let rights = READ | (1 << 1) | (1 << 3) | (1 << 5) | (1 << 8) | (1 << 9) | (1 << 14);
        #[repr(C, packed)]
        struct PathRule {
            access: u64,
            parent: i32,
        }
        // Each pointer refers to the exact UAPI struct for the duration of the syscall.
        let fd = checked(unsafe { syscall(CREATE, &handled as *const u64, 8usize, 0u32) })?;
        let rules = unsafe { OwnedFd::from_raw_fd(fd as i32) };
        for (path, access) in [(dir, rights), (Path::new("/dev/urandom"), READ)] {
            let file = File::open(path)?;
            let rule = PathRule {
                access,
                parent: file.as_raw_fd(),
            };
            checked(unsafe {
                syscall(ADD, rules.as_raw_fd(), 1u32, &rule as *const PathRule, 0u32)
            })?;
        }
        checked(unsafe { prctl(38, 1usize, 0usize, 0usize, 0usize) } as c_long)?;
        checked(unsafe { syscall(RESTRICT, rules.as_raw_fd(), 0u32) })?;
        // Assert that a worker cannot enumerate its siblings' custody directories.
        match std::fs::read_dir(
            dir.parent()
                .ok_or_else(|| invalid("missing custody root"))?,
        ) {
            Err(e) if e.kind() == io::ErrorKind::PermissionDenied => Ok(()),
            _ => Err(invalid("filesystem isolation failed")),
        }
    }
}
#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
pub use linux::{peer, restrict};
#[cfg(not(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
)))]
pub fn restrict(_: &Path) -> io::Result<()> {
    Err(invalid("worker requires Linux Landlock"))
}
#[cfg(not(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
)))]
pub fn peer(_: &UnixStream) -> io::Result<u32> {
    Err(invalid("worker requires Linux SO_PEERCRED"))
}
