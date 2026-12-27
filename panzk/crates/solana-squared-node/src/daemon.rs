// SPDX-License-Identifier: AGPL-3.0-or-later
/// Start a node. It serves when this returns.
pub async fn spawn_daemon_with_shutdown(cfg: RoleConfig, manifest: NetworkManifest) -> Result<Daemon, String> {
    spawn_daemon_with_release_seat(cfg, manifest, None).await
}

/// An operator can supply a provisioned or restored, exclusively held WAL
/// seat. Do not keep unpunctured master seeds in the role configuration.
pub async fn spawn_daemon_with_release_seat(
    cfg: RoleConfig, manifest: NetworkManifest,
    seat: Option<oblivious_naming::silent_preonboard::SilentPreOnboardSeat>,
) -> Result<Daemon, String> {
    start_daemon(crate::till::open_payments, cfg, manifest, seat).await
}

/// Run a node until interrupt or termination.
pub async fn run_daemon(role_cfg: RoleConfig, manifest: NetworkManifest) -> Result<(), String> {
    run_with_payments(crate::till::open_payments, role_cfg, manifest).await
}
