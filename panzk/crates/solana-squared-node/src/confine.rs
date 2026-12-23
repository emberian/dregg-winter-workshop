// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a process that strangers talk to gives up when it has read what it needs: Linux's Landlock takes from it, for good, every file and every TCP
//! connection but those to some ports. The keys of a network's nodes are files of the same user on the same machine, and those nodes take each other's word on
//! ports beside it. A process in such a domain cannot trace one outside of it either.

/// From here on this thread and those it starts open no file, and connect to `ports` alone. Call it before there are others.
#[cfg(target_os = "linux")]
pub fn confine(ports: &[u16]) -> Result<(), String> {
    /// `linux/landlock.h`: `struct landlock_ruleset_attr` as version 4 has it, and `struct landlock_net_port_attr`.
    #[repr(C)]
    struct Ruleset {
        files: u64,
        net: u64,
    }
    #[repr(C)]
    struct Port {
        allowed: u64,
        port: u64,
    }
    const VERSION: libc::c_ulong = 1;
    const NET_PORT: libc::c_int = 2;
    const CONNECT: u64 = 1 << 1;
    /// Every access to a file that version 4 knows: to run, write, read, list, remove, make, link and cut one.
    const FILES: u64 = (1 << 15) - 1;

    let failed = |what: &str| format!("{what}: {}", std::io::Error::last_os_error());
    let none = std::ptr::null::<Ruleset>();
    // SAFETY: with no attributes, of no size, the call only says which version there is.
    let version = unsafe { libc::syscall(libc::SYS_landlock_create_ruleset, none, 0usize, VERSION) };
    if version < 4 {
        return Err("this kernel cannot confine a process (Landlock 4, Linux 6.7)".into());
    }
    let all = Ruleset { files: FILES, net: CONNECT };
    // SAFETY: the attributes are the kernel's struct and outlive the call.
    let rules = unsafe { libc::syscall(libc::SYS_landlock_create_ruleset, &raw const all, size_of::<Ruleset>(), 0 as libc::c_ulong) };
    let rules = libc::c_int::try_from(rules).ok().filter(|fd| *fd >= 0).ok_or_else(|| failed("landlock_create_ruleset"))?;
    for port in ports {
        let rule = Port { allowed: CONNECT, port: u64::from(*port) };
        // SAFETY: as above; `rules` is the descriptor just made.
        if unsafe { libc::syscall(libc::SYS_landlock_add_rule, rules, NET_PORT, &raw const rule, 0 as libc::c_ulong) } != 0 {
            return Err(failed("landlock_add_rule"));
        }
    }
    // SAFETY: these take numbers alone. The descriptor is closed once, after its last use.
    unsafe {
        if libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1 as libc::c_ulong, 0 as libc::c_ulong, 0 as libc::c_ulong, 0 as libc::c_ulong) != 0 {
            return Err(failed("no_new_privs"));
        }
        if libc::syscall(libc::SYS_landlock_restrict_self, rules, 0 as libc::c_ulong) != 0 {
            return Err(failed("landlock_restrict_self"));
        }
        libc::close(rules);
    }
    Ok(())
}

/// Only Linux has a way for it that needs no rights.
#[cfg(not(target_os = "linux"))]
pub fn confine(_: &[u16]) -> Result<(), String> {
    eprintln!("not confined: this system is not Linux");
    Ok(())
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use std::net::{TcpListener, TcpStream};

    #[test]
    fn a_confined_thread_reads_no_file_and_reaches_the_named_ports_alone() {
        let (one, other) = (TcpListener::bind("127.0.0.1:0").unwrap(), TcpListener::bind("127.0.0.1:0").unwrap());
        let (one, other) = (one.local_addr().unwrap(), other.local_addr().unwrap());
        std::thread::spawn(move || {
            assert!(std::fs::read("/etc/hostname").is_ok() && TcpStream::connect(other).is_ok());
            super::confine(&[one.port()]).unwrap();
            for r in [std::fs::read("/etc/hostname").map(drop), std::fs::read_dir("/").map(drop), std::fs::write("/tmp/confined", "x"), TcpStream::connect(other).map(drop)] {
                assert_eq!(r.unwrap_err().kind(), std::io::ErrorKind::PermissionDenied);
            }
        })
        .join()
        .unwrap();
    }
}
