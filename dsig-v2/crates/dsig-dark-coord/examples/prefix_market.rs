//! Local mandate exercise. Shared with the native prefix_mandates test.
#[cfg(unix)]
#[path = "prefix_market/lab.rs"]
mod lab;

#[cfg(unix)]
fn main() {
    lab::run()
}

#[cfg(not(unix))]
fn main() {
    eprintln!("prefix_market uses Unix sockets");
}
