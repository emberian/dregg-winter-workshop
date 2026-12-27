// SPDX-License-Identifier: AGPL-3.0-or-later
#[path = "confinement.rs"]
mod platform;
pub(crate) use platform::*;
#[cfg(test)]
mod tests {
    #[test]
    fn strangers_are_served_by_a_confined_process_alone() {
        let [here, here6, all, net] = ["127.0.0.1", "::1", "0.0.0.0", "10.0.0.7"].map(|a| a.parse().unwrap());
        assert!([here, here6].into_iter().all(|a| super::may_listen(a, &[], false).is_ok()));
        assert!([all, net].into_iter().all(|a| super::may_listen(a, &[], false).is_err() && super::may_listen(a, &[], true).is_ok()));
        // A proxy on this machine brings strangers.
        assert!(super::may_listen(here, &[here], false).is_err() && super::may_listen(here, &[here], true).is_ok());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_confined_thread_reads_no_file_and_reaches_the_named_ports_alone() {
        let bind = || std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let (one, other) = (bind(), bind());
        let (one, other) = (one.local_addr().unwrap(), other.local_addr().unwrap());
        std::thread::spawn(move || {
            use std::net::TcpStream;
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
