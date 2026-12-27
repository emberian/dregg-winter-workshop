// SPDX-License-Identifier: AGPL-3.0-or-later
//! Browser traffic uses the same pinned node for all seats, including
//! over the onion gateway. An operator-supplied table maps seat numbers
//! to fixed origins. A caller can never name a URL or a private seat RPC.
use super::*;
use oblivious_naming::toprf::{RateIssuer, ToprfPublicParams, MAX_ISSUE_BYTES, MAX_SHARE_BYTES};
use std::fs;

pub(crate) const PARAMS: &str = "/names/v2/params";
pub(crate) const PROFILE: &str = "/names/v2/profile-proof";
pub(crate) const TICKET: &str = "/names/v2/ticket";
pub(crate) const EVAL: &str = "/names/v2/blind-eval";
pub(crate) const TICKET_BYTES: usize = 52 + dreggference_wire::mldsa44::MLDSA44_PK_LEN;
pub(crate) const EVAL_BYTES: usize = 52 + MAX_ISSUE_BYTES;
/// The largest answer a gateway passes on from a seat: a share with its proof. The other answer,
/// a seat's receipt for an issuance, is shorter.
pub(crate) const REPLY_BYTES: usize = MAX_SHARE_BYTES;

pub(crate) fn limit(path: &str) -> Option<usize> {
    match path {
        PROFILE => Some(1024),
        TICKET => Some(TICKET_BYTES),
        EVAL => Some(EVAL_BYTES),
        _ => None,
    }
}

pub(super) struct Gateway {
    profile: Option<String>,
    params: ToprfPublicParams,
    routes: Vec<String>,
    issuer: RateIssuer,
    http: reqwest::Client,
    seats: Vec<Arc<Semaphore>>,
    tickets: Arc<Semaphore>,
    profiles: Arc<Semaphore>,
}

impl Gateway {
    pub(super) fn load_dir(dir: &std::path::Path) -> Result<Option<Self>, String> {
        let cfg = dir.join("seats.json");
        let err = |e: std::io::Error| e.to_string();
        if !cfg.try_exists().map_err(err)? {
            return Ok(None);
        }
        let routes: Vec<String> = serde_json::from_slice(&fs::read(cfg).map_err(err)?).map_err(|e| e.to_string())?;
        let pin = fs::read(dir.join("committee.pin"))
            .map_err(err)?
            .try_into()
            .map_err(|_| "invalid directory pin")?;
        let params = ToprfPublicParams::from_pinned_bytes(&fs::read(dir.join("params.bin")).map_err(err)?, &pin)
            .ok_or("invalid directory committee")?;
        if !params.certifies() || routes.len() != usize::from(params.total_seats()) {
            return Err("invalid directory seat count".into());
        }
        let prover = dir.join("profile-prover.url");
        let profile = if prover.try_exists().map_err(err)? {
            Some(fs::read_to_string(prover).map_err(err)?.trim().to_owned())
        } else {
            None
        };
        for route in routes.iter().chain(profile.iter()) {
            let u = reqwest::Url::parse(route).map_err(|e| e.to_string())?;
            if !(u.scheme() == "https" || (u.scheme() == "http" && matches!(u.host_str(), Some("127.0.0.1" | "[::1]"))))
                || !u.username().is_empty()
                || u.password().is_some()
                || u.query().is_some()
                || u.fragment().is_some()
                || route.ends_with('/')
            {
                return Err("invalid directory seat origin".into());
            }
        }
        let http = reqwest::Client::builder()
            .redirect(reqwest::redirect::Policy::none())
            .timeout(ANSWER_TIMEOUT)
            .build()
            .map_err(|e| e.to_string())?;
        let seats = routes.iter().map(|_| Arc::new(Semaphore::new(4))).collect();
        Ok(Some(Self {
            profile,
            params,
            routes,
            issuer: RateIssuer::new(crate::config::load_secret_32(dir.join("rate.key"))?),
            http,
            seats,
            tickets: Arc::new(Semaphore::new(4)),
            profiles: Arc::new(Semaphore::new(2)),
        }))
    }
}

impl Server {
    pub(super) async fn blind_names(&self, path: &str, body: Vec<u8>) -> Result<Reply, Reply> {
        let bad = || refuse(StatusCode::BAD_REQUEST, "invalid directory request");
        let busy = || refuse(StatusCode::TOO_MANY_REQUESTS, "directory seat busy");
        let missing = || refuse(StatusCode::NOT_FOUND, "no such directory service");
        let view = self.directory(false).await?.0;
        let pin = crate::names::v2::bytes::<50>(view["v2"]["toprfKeyCommit"].as_str().ok_or_else(missing)?)
            .map_err(|_| missing())?;
        if path != PARAMS
            && path != PROFILE
            && (body.len() < 52 || !body.starts_with(&pin) || body.len() > limit(path).ok_or_else(bad)?)
        {
            return Err(bad());
        }
        // Hop 1 is terminal. Even a cyclic routing configuration stops here.
        if path == EVAL && body[51] == 1 {
            let local = self.local_names.clone().ok_or_else(missing)?;
            let permit = local.evaluation.clone().try_acquire_owned().map_err(|_| busy())?;
            local.check_view(&view).map_err(|_| bad())?;
            return aside(move || {
                let _permit = permit;
                local.public_blind(u16::from(body[50]), &pin, &body[52..])
            })
            .await?
            .map(octets)
            .map_err(|_| bad());
        }
        let g = self
            .blind_gateway
            .clone()
            .filter(|g| g.params.key_commit() == &pin)
            .ok_or_else(missing)?;
        if path == PROFILE {
            let _permit = g.profiles.try_acquire().map_err(|_| busy())?;
            // Only a *public* profile challenge goes to this separate,
            // operator-configured HTTPS prover. Its opaque receipt is still
            // verified by WebProof::verify against the signed policy.
            use base64::{engine::general_purpose::STANDARD, Engine as _};
            #[derive(Deserialize)]
            #[serde(deny_unknown_fields)]
            struct Challenge {
                origin: String,
                handle: String,
                challenge: String,
            }
            let url = g.profile.as_ref().ok_or_else(missing)?;
            let c: Challenge = serde_json::from_slice(&body).map_err(|_| bad())?;
            crate::names::v2::bytes::<32>(&c.challenge).map_err(|_| bad())?;
            let loc = oblivious_naming::living::NameLocator::WebAttested {
                origin: c.origin,
                handle: c.handle,
            };
            loc.validate().map_err(|_| bad())?;
            let mut r = g
                .http
                .post(url)
                .header(header::CONTENT_TYPE, "application/json")
                .body(body)
                .send()
                .await
                .map_err(|_| missing())?;
            if !r.status().is_success() {
                return Err(refuse(
                    StatusCode::BAD_REQUEST,
                    "the profile challenge has not been verified",
                ));
            }
            let mut raw = Vec::new();
            while let Some(part) = r.chunk().await.map_err(|_| missing())? {
                if raw.len() + part.len() > 740_000 {
                    return Err(bad());
                }
                raw.extend_from_slice(&part);
            }
            if raw.is_empty() {
                return Err(bad());
            }
            return Ok(success(STANDARD.encode(raw), true));
        }
        if path == PARAMS {
            let mut value = view;
            value["profileProver"] = json!(g.profile.is_some());
            value["params"] = json!(hex::encode(g.params.to_bytes()));
            value["seats"] = json!((0..g.params.total_seats())
                .map(|id| json!({"id":id,"path":EVAL}))
                .collect::<Vec<_>>());
            return Ok(success(value, true));
        }
        if path == TICKET {
            let permit = g.tickets.clone().try_acquire_owned().map_err(|_| busy())?;
            if body.len() != TICKET_BYTES {
                return Err(bad());
            }
            let mask = u16::from_le_bytes([body[50], body[51]]);
            let ids: Vec<_> = (0..g.params.total_seats()).filter(|i| mask & (1 << i) != 0).collect();
            if g.params.quorum(&ids).ok() != Some(mask) {
                return Err(bad());
            }
            return aside(move || {
                let _permit = permit;
                g.issuer
                    .lease(g.params.epoch(), &ids, &body[52..], crate::cli::fresh_secret().ok()?)
                    .ok()
            })
            .await?
            .map(octets)
            .ok_or_else(bad);
        }
        if body[51] != 0 {
            return Err(bad());
        }
        let url = g.routes.get(usize::from(body[50])).ok_or_else(bad)?;
        let _permit = g.seats[usize::from(body[50])].try_acquire().map_err(|_| busy())?;
        let mut body = body;
        body[51] = 1;
        let mut r = g
            .http
            .post(format!("{url}{EVAL}"))
            .body(body)
            .send()
            .await
            .map_err(|_| missing())?;
        if !r.status().is_success() {
            return Err(bad());
        }
        let mut reply = Vec::new();
        while let Some(part) = r.chunk().await.map_err(|_| missing())? {
            if reply.len() + part.len() > REPLY_BYTES {
                return Err(bad());
            }
            reply.extend_from_slice(&part);
        }
        Ok(octets(reply))
    }
}
