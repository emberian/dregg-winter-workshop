// SPDX-License-Identifier: AGPL-3.0-or-later
fn who(peer: IpAddr, headers: &HeaderMap, behind: &[IpAddr]) -> IpAddr {
    let said = || headers.get_all("x-forwarded-for").iter().next_back()?.to_str().ok()?.rsplit(',').next()?.trim().parse().ok();
    known_as(if behind.contains(&peer.to_canonical()) { said().unwrap_or(peer) } else { peer })
}

// --- The web app ---

struct File {
    mime: &'static str,
    body: Bytes,
    /// The same bytes under Brotli, where the web build left `<name>.br` beside the file. Our modules are a third smaller so than under the gzip that a proxy makes on the way.
    br: Option<Bytes>,
}

/// Whether a browser takes Brotli: it names it, and not with a weight of zero.
fn takes_brotli(headers: &HeaderMap) -> bool {
    let said = headers.get_all(header::ACCEPT_ENCODING).iter().filter_map(|v| v.to_str().ok()).flat_map(|v| v.split(','));
    said.map(|e| e.split_once(';').unwrap_or((e, ""))).any(|(name, q)| {
        let q = q.trim().trim_start_matches("q=").parse::<f32>().unwrap_or(1.0);
        name.trim().eq_ignore_ascii_case("br") && q > 0.0
    })
}

fn mime(p: &Path) -> &'static str {
    match p.extension().and_then(|e| e.to_str()).unwrap_or("") {
        "html" => "text/html; charset=utf-8",
        "js" => "text/javascript",
        "css" => "text/css",
        "wasm" => "application/wasm",
        "svg" => "image/svg+xml",
        "png" => "image/png",
        "json" => "application/json",
        "txt" => "text/plain; charset=utf-8",
        _ => "application/octet-stream",
    }
}

/// Every file under `root`, by its path from there. A path that is not among them is not there, whatever is on the disk.
fn site(root: &Path) -> Result<HashMap<String, File>, String> {
    let (mut files, mut dirs) = (HashMap::new(), vec![root.to_path_buf()]);
    while let Some(dir) = dirs.pop() {
        for e in std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            let e = e.map_err(|e| e.to_string())?;
            let (path, kind) = (e.path(), e.file_type().map_err(|e| e.to_string())?);
            if kind.is_dir() {
                dirs.push(path);
            } else if kind.is_file() {
                let name = path.strip_prefix(root).ok().and_then(|p| p.to_str()).ok_or("a file whose name is no text")?;
                let body = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?.into();
                files.insert(format!("/{name}"), File { mime: mime(&path), body, br: None });
            }
        }
    }
    let packed: Vec<String> = files.keys().filter(|n| n.strip_suffix(".br").is_some_and(|n| files.contains_key(n))).cloned().collect();
    for name in packed {
        let br = files.remove(&name).map(|f| f.body);
        files.get_mut(name.trim_end_matches(".br")).expect("the file beside it").br = br;
    }
    if !files.contains_key("/index.html") {
        return Err(format!("{} has no index.html", root.display()));
    }
    Ok(files)
}

// --- The server ---

type Kept = Arc<tokio::sync::Mutex<Option<(Instant, StatusCode, Bytes)>>>;

/// The files of a web app, by their paths in it.
type App = Arc<HashMap<String, File>>;

/// The networks by their places, of which the first one's is empty, and the web app at each place.
struct Site {
    apps: Vec<(String, App)>,
    networks: Vec<(String, Arc<Front>)>,
    /// [`FrontConfig::public_origin`].
    origin: Option<String>,
}

/// One network.
struct Front {
    node: String,
    /// It, and the others.
    nodes: Arc<Nodes>,
    faucet: Option<String>,
    solana: Option<String>,
    explorer: Option<String>,
    follower: Option<String>,
    sequencer: Option<String>,
    behind: Vec<IpAddr>,
    limits: Limits,
    http: reqwest::Client,
    /// Client with redirects disabled for `/exit.ssq` so a follower cannot redirect to internal ports.
    exit_http: reqwest::Client,
    known: Mutex<Known>,
    kept: Mutex<HashMap<String, (Instant, Kept)>>,
    studio_pngs: Mutex<HashMap<String, Bytes>>,
    improving: Arc<Semaphore>,
    exit_fetches: Arc<Semaphore>,
    events: broadcast::Sender<WsEvent>,
    stop: watch::Receiver<bool>,
}

/// What a node answers `req` with this body.
async fn answered(req: reqwest::RequestBuilder, body: Bytes) -> (StatusCode, Bytes) {
    let failed = |why: &str| (StatusCode::BAD_GATEWAY, Bytes::from(serde_json::json!({ "error": why }).to_string()));
    let mut r = match req.header(header::CONTENT_TYPE, "application/json").body(body).send().await {
        Ok(r) => r,
        Err(e) if e.is_connect() => return failed(NOBODY),
        Err(_) => return failed("the node does not answer"),
    };
    let (status, mut out) = (r.status(), Vec::new());
    loop {
        match r.chunk().await {
            Ok(Some(c)) if out.len() + c.len() <= MOST_ANSWER => out.extend_from_slice(&c),
            Ok(None) => return (status, out.into()),
            _ => return failed("the node's answer broke off"),
        }
    }
}

/// One of an address's sockets, until it is dropped.
struct Seat {
    front: Arc<Front>,
    who: (IpAddr, bool),
}

impl Drop for Seat {
    fn drop(&mut self) {
        let mut k = self.front.known.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(n) = k.sockets.get_mut(&self.who) {
            *n -= 1;
            if *n == 0 {
                k.sockets.remove(&self.who);
            }
        }
    }
}

impl Front {
    fn new(a: &Also, behind: &[IpAddr], http: reqwest::Client, stop: watch::Receiver<bool>) -> Self {
        Front {
            node: a.node.clone(),
            nodes: Nodes::new(std::iter::once(&a.node).chain(&a.others).cloned().collect(), http.clone(), MOST_ANSWER),
            faucet: a.faucet.clone(),
            solana: a.solana.clone(),
            explorer: a.explorer.clone(),
            follower: a.follower.clone(),
            sequencer: a.sequencer.clone(),
            behind: behind.to_vec(),
            limits: a.limits,
            http,
            exit_http: reqwest::Client::builder()
                .connect_timeout(Duration::from_secs(2))
                .no_proxy()
                .redirect(reqwest::redirect::Policy::none())
                .build()
                .expect("exit http client"),
            known: Mutex::default(),
            kept: Mutex::default(),
            studio_pngs: Mutex::default(),
            improving: Arc::new(Semaphore::new(IMPROVEMENTS)),
            exit_fetches: Arc::new(Semaphore::new(EXIT_FETCHES)),
            events: broadcast::channel(256).0,
            stop,
        }
    }

    fn known(&self) -> std::sync::MutexGuard<'_, Known> {
        self.known.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn admit(&self, who: IpAddr, what: What) -> Result<(), Reply> {
        self.known().admit(&self.limits, who, what, Instant::now()).map_err(busy)
    }

    /// Who has what is under `path`, where that is another process than a node.
    fn beside(&self, path: &str) -> Option<&String> {
        match path {
            "/faucet" | "/faucet/stake" => self.faucet.as_ref(),
            p if p.starts_with("/pay/") => self.faucet.as_ref(),
            "/solana" => self.solana.as_ref().or(self.faucet.as_ref()),
            p if p.starts_with("/explore") => self.explorer.as_ref(),
            _ => None,
        }
    }

    async fn ask(&self, method: Method, path: &str, body: Bytes, wait: Duration) -> (StatusCode, Bytes) {
        if let Some(at) = self.beside(path) {
            return answered(self.http.request(method, format!("{at}{path}")).timeout(wait), body).await;
        }
        if method == Method::GET {
            return self.nodes.look(path, wait).await;
        }
        if path == crate::net::swap::STATUS {
            return self.nodes.swap_status(body).await;
        }
        if matches!(path, "/swap" | "/swap/keeper") {
            let pinned = !elsewhere(path, &body);
            return self.nodes.submit_swap(path, body, pinned).await;
        }
        if !elsewhere(path, &body) {
            return self.nodes.only(method, path, body, wait).await;
        }
        let same = body.clone();
        self.nodes.act(path, body, wait, || runs_once(path, &same)).await
    }

    /// Forward the live recovery file (`SSQEND01`, `application/octet-stream`) directly from the configured follower without JSON wrapping or stale caching.
    async fn exit_file(&self) -> Reply {
        let Some(at) = &self.follower else {
            return refuse(StatusCode::NOT_FOUND, "no follower is configured here");
        };
        let Ok(Ok(_permit)) = tokio::time::timeout(LOOK, self.exit_fetches.acquire()).await else {
            return refuse(StatusCode::SERVICE_UNAVAILABLE, "too many recovery downloads at once");
        };
        let mut r = match self.exit_http.get(format!("{at}/exit.ssq")).timeout(LOOK).send().await {
            Ok(r) => r,
            Err(e) if e.is_connect() => return refuse(StatusCode::BAD_GATEWAY, NOBODY),
            Err(_) => return refuse(StatusCode::BAD_GATEWAY, "the follower does not answer"),
        };
        let status = r.status();
        let octet = r.headers().get(header::CONTENT_TYPE).and_then(|v| v.to_str().ok()).is_some_and(|ct| {
            ct.split(';').next().unwrap_or("").trim().eq_ignore_ascii_case("application/octet-stream")
        });
        if status == StatusCode::OK && octet {
            if r.content_length().is_some_and(|n| n > MOST_ANSWER as u64) {
                return refuse(StatusCode::BAD_GATEWAY, "the follower's exit file is too large");
            }
            let mut out = Vec::with_capacity(r.content_length().map_or(0, |n| (n as usize).min(1 << 20)));
            loop {
                match r.chunk().await {
                    Ok(Some(c)) if c.len() <= MOST_ANSWER.saturating_sub(out.len()) => out.extend_from_slice(&c),
                    Ok(Some(_)) => return refuse(StatusCode::BAD_GATEWAY, "the follower's exit file is too large"),
                    Ok(None) => break,
                    Err(_) => return refuse(StatusCode::BAD_GATEWAY, "the follower's answer broke off"),
                }
            }
            if !out.starts_with(EXIT_MAGIC) {
                let mut res = refuse(StatusCode::BAD_GATEWAY, "the follower sent an unexpected answer");
                res.headers_mut().insert(header::X_CONTENT_TYPE_OPTIONS, HeaderValue::from_static("nosniff"));
                return res;
            }
            let mut res = reply(StatusCode::OK, out, true);
            res.headers_mut().insert(header::CONTENT_TYPE, HeaderValue::from_static("application/octet-stream"));
            res.headers_mut().insert(header::X_CONTENT_TYPE_OPTIONS, HeaderValue::from_static("nosniff"));
            res.headers_mut().insert(header::CONTENT_SECURITY_POLICY, HeaderValue::from_static("sandbox"));
            return res;
        }
        if status == StatusCode::SERVICE_UNAVAILABLE {
            let mut err_buf = Vec::new();
            while let Ok(Some(c)) = r.chunk().await {
                if c.len() > 8_192usize.saturating_sub(err_buf.len()) {
                    break;
                }
                err_buf.extend_from_slice(&c);
            }
            let why = serde_json::from_slice::<serde_json::Value>(&err_buf)
                .ok()
                .and_then(|v| v.get("error").and_then(|e| e.as_str()).map(str::to_owned))
                .filter(|s| !s.is_empty() && s.len() <= 512);
            let mut res = refuse(StatusCode::SERVICE_UNAVAILABLE, why.as_deref().unwrap_or("the follower is catching up"));
            res.headers_mut().insert(header::X_CONTENT_TYPE_OPTIONS, HeaderValue::from_static("nosniff"));
            return res;
        }
        let mut res = refuse(StatusCode::BAD_GATEWAY, "the follower sent an unexpected answer");
        res.headers_mut().insert(header::X_CONTENT_TYPE_OPTIONS, HeaderValue::from_static("nosniff"));
        res
    }

    /// A look, asked of the node once for all who want it within [`FRESH`].
    async fn look(&self, path: &str) -> Reply {
        // The slot an action goes into has to be the one there is now, and a ticket is given to nobody else.
        if path == "/next" || path.split('?').next() == Some(TICKET) {
            let (status, b) = self.ask(Method::GET, path, Bytes::new(), LOOK).await;
            return passed(status, b);
        }
        let slot = {
            let (mut kept, now) = (self.kept.lock().unwrap_or_else(|e| e.into_inner()), Instant::now());
            if kept.len() >= KEPT {
                kept.retain(|_, k| now.duration_since(k.0) < FRESH || Arc::strong_count(&k.1) > 1);
            }
            let k = kept.entry(path.into()).or_insert_with(|| (now, Kept::default()));
            k.0 = now;
            k.1.clone()
        };
        let mut at = slot.lock().await;
        if let Some((when, status, b)) = at.as_ref()
            && when.elapsed() < FRESH
        {
            return passed(*status, b.clone());
        }
        // The tables of names take seconds to make after each change.
        let (status, b) = self.ask(Method::GET, path, Bytes::new(), LOOK).await;
        *at = Some((Instant::now(), status, b.clone()));
        passed(status, b)
    }

    async fn look_bytes(&self, path: &str) -> Option<Bytes> {
        let r = self.look(path).await;
        if r.status() != StatusCode::OK {
            return None;
        }
        r.into_body().collect().await.ok().map(|c| c.to_bytes())
    }

    /// The studio piece that `id` names: a shown one from the node's archive, and otherwise, shown or not, from the book. What the node answers
    /// with is held to the id: its name is computed from its bytes, and a piece that the id does not name, or that is not shown, is not taken.
    async fn studio_piece(&self, id: &str) -> Option<crate::studio_desk::StoredPiece> {
        if let Some(b) = self.look_bytes(&format!("/studio/piece/{id}")).await
            && let Some(piece) = crate::studio_desk::StoredPiece::from_bytes(&b).filter(|p| p.record.shown && crate::studio_desk::names(p, id))
        {
            return Some(piece);
        }
        let whole = self.look_bytes("/studio/whole").await?;
        let book = panzk_zkvm::solana_squared::collection::Book::from_bytes(&whole)?;
        crate::studio_desk::resolve_in_book(&book, id)
    }

    /// The picture of a shown piece as a PNG, kept under the piece's name: a piece of another canvas has another name.
    fn studio_png(&self, piece: &crate::studio_desk::StoredPiece) -> Option<Bytes> {
        if !piece.record.shown {
            return None;
        }
        if let Some(cached) = self.studio_pngs.lock().unwrap_or_else(|e| e.into_inner()).get(&piece.content_id).cloned() {
            return Some(cached);
        }
        let png = Bytes::from(crate::studio_desk::render_piece_png(piece, crate::studio_desk::PNG_SCALE)?);
        let mut cache = self.studio_pngs.lock().unwrap_or_else(|e| e.into_inner());
        if cache.len() >= KEPT {
            cache.clear();
        }
        cache.insert(piece.content_id.clone(), png.clone());
        Some(png)
    }

    fn seat(self: &Arc<Self>, who: IpAddr, proves: bool) -> Result<Seat, Reply> {
        let (mut k, who) = (self.known(), (who, proves));
        let (all, mine) = (k.sockets.iter().filter(|(w, _)| w.1 == proves).map(|(_, n)| n).sum::<usize>(), k.sockets.get(&who).copied().unwrap_or(0));
        if mine >= self.limits.sockets || all >= self.limits.all_sockets {
            return Err(refuse(StatusCode::TOO_MANY_REQUESTS, if proves { "too many provers wait here" } else { "too many sockets" }));
        }
        k.sockets.insert(who, mine + 1);
        Ok(Seat { front: self.clone(), who })
    }

    fn listen(self: &Arc<Self>, who: IpAddr, req: &mut Request<Incoming>) -> Reply {
        match self.seat(who, false) {
            Ok(seat) => websocket(req, self.events.subscribe(), self.stop.clone(), seat),
            Err(r) => r,
        }
    }

    /// What a prover outside asks of the sequencer, as it signed it. The sequencer judges the signature before it reads the body, and so does nobody here.
    async fn prover(self: &Arc<Self>, to: &str, path: &str, who: IpAddr, req: Request<Incoming>) -> Reply {
        let submits = *req.method() == Method::POST;
        let _seat = match self.admit(who, if submits { What::Proof } else { What::Look }).and_then(|()| if submits { Ok(None) } else { self.seat(who, true).map(Some) }) {
            Ok(s) => s,
            Err(r) => return r,
        };
        // The signed target starts after the matched mount. Keep the query exactly as sent.
        let url = match req.uri().query() {
            Some(q) => format!("{to}{path}?{q}"),
            None => format!("{to}{path}"),
        };
        let wait = if submits { ACT } else { prove::MOST_WAIT + LOOK };
        self.signed(url, who, req, MOST_PROOF, wait).await
    }

    /// Pass on what whoever sent it signed. The node at `url` judges the signature before it reads the body, and nobody here does.
    async fn signed(self: &Arc<Self>, url: String, who: IpAddr, req: Request<Incoming>, most: usize, wait: Duration) -> Reply {
        let Some(said) = req.headers().get(header::AUTHORIZATION).cloned() else { return refuse(StatusCode::UNAUTHORIZED, "this takes signed requests alone") };
        let (method, says) = (req.method().clone(), req.headers().get(header::CONTENT_LENGTH).map(|v| v.to_str().ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(usize::MAX)));
        let bytes = says.unwrap_or(if method == Method::POST { most } else { 0 });
        if bytes > most {
            return refuse(StatusCode::PAYLOAD_TOO_LARGE, "a body that is too large");
        }
        let _body = match Body::reserve(&self.known, who, bytes) {
            Ok(body) => body,
            Err(why) => return busy(why),
        };
        let body = match tokio::time::timeout(PATIENCE, Limited::new(req.into_body(), most).collect()).await {
            Ok(Ok(b)) => b.to_bytes(),
            Ok(Err(_)) => return refuse(StatusCode::PAYLOAD_TOO_LARGE, "a body that broke off, or is too large"),
            Err(_) => return refuse(StatusCode::REQUEST_TIMEOUT, "the body did not come"),
        };
        let (status, b) = answered(self.http.request(method, url).timeout(wait).header(header::AUTHORIZATION, said), body).await;
        passed(status, b)
    }

    /// A message of a member who is not the operator.
    async fn peer(self: &Arc<Self>, to: &str, who: IpAddr, req: Request<Incoming>) -> Reply {
        // The operator's own processes have a token, and do not come this way.
        if !req.headers().get(header::AUTHORIZATION).and_then(|v| v.to_str().ok()).is_some_and(|a| a.starts_with(peers::SCHEME)) {
            return refuse(StatusCode::NOT_FOUND, "no such thing here");
        }
        match self.admit(who, What::Peer) {
            Ok(()) => self.signed(format!("{to}/peer"), who, req, MOST, ACT).await,
            Err(r) => r,
        }
    }

    /// `<place>/node<path>`.
    async fn serve(self: Arc<Self>, path: &str, peer: IpAddr, mut req: Request<Incoming>) -> Reply {
        let who = who(peer, req.headers(), &self.behind);
        if let Some(to) = self.sequencer.as_ref().filter(|_| proves(req.method(), path)) {
            return self.prover(to, path, who, req).await;
        }
        if let Some(to) = self.sequencer.as_ref().and_then(|s| peered(req.method(), path, s, &self.node)) {
            return self.peer(to, who, req).await;
        }
        match *req.method() {
            Method::OPTIONS => reply(StatusCode::NO_CONTENT, Vec::new(), true),
            Method::GET if path == "/ws" => match self.admit(who, What::Look) {
                Ok(()) => self.listen(who, &mut req),
                Err(r) => r,
            },
            Method::GET if path == "/exit.ssq" => match self.admit(who, What::Look) {
                Ok(()) => self.exit_file().await,
                Err(r) => r,
            },
            Method::GET if looks(path) => match self.admit(who, if path == TICKET { What::Ticket } else { What::Look }) {
                Ok(()) => match asked_for(path, req.uri().query()) {
                    Some(of) => {
                        let mut r = self.look(&of).await;
                        if path == "/status" && self.follower.is_some() {
                            r.headers_mut().insert(HeaderName::from_static(EXIT_HEADER), HeaderValue::from_static("1"));
                            r.headers_mut().insert(header::ACCESS_CONTROL_EXPOSE_HEADERS, HeaderValue::from_static("X-Solana2-Exit"));
                        }
                        r
                    }
                    None if path == TICKET => refuse(StatusCode::BAD_REQUEST, "owner=<32 bytes in hex>: a ticket is given to a key that its sender made for it alone"),
                    None => refuse(StatusCode::BAD_REQUEST, "from=<epoch>&to=<epoch>"),
                },
                Err(r) => r,
            },
            Method::POST if shows(path) || takes(path) => {
                let most = post_limit(path);
                // What a sender says of the length holds: hyper reads no more than that. Without it the body may be the longest.
                let says = req.headers().get(header::CONTENT_LENGTH).map(|v| v.to_str().ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(usize::MAX));
                let bytes = says.unwrap_or(most);
                if bytes > most {
                    return refuse(StatusCode::PAYLOAD_TOO_LARGE, "a body that is too large");
                }
                let _body = match Body::reserve(&self.known, who, bytes) {
                    Ok(body) => body,
                    Err(why) => return post_busy(path, why),
                };
                let body = match tokio::time::timeout(PATIENCE, Limited::new(req.into_body(), most).collect()).await {
                    Ok(Ok(b)) => b.to_bytes(),
                    Ok(Err(_)) => return refuse(StatusCode::PAYLOAD_TOO_LARGE, "a body that broke off, or is too large"),
                    Err(_) => return refuse(StatusCode::REQUEST_TIMEOUT, "the body did not come"),
                };
                let (what, _seat) = match checked_post(path, &body, &self.improving) {
                    Ok(p) => p,
                    Err(r) => return r,
                };
                if let Err(why) = self.known().admit(&self.limits, who, what, Instant::now()) {
                    return post_busy(path, why);
                }
                let (status, b) = self.ask(Method::POST, path, body, if matches!(what, What::Look | What::Solana) { LOOK } else { ACT }).await;
                if what == What::Faucet && nobody_paid(&b) {
                    self.known().unpaid(who);
                }
                post_answer(path, status, b)
            }
            _ => refuse(StatusCode::NOT_FOUND, "no such thing here"),
        }
    }
}

impl Site {
    /// The app that has `path`, its place, and the path in it. The first one's place is empty and has what no other has.
    fn app<'a>(&self, path: &'a str) -> Option<(&str, &App, &'a str)> {
        self.apps.iter().filter_map(|(at, app)| Some((at.as_str(), app, path.strip_prefix(at.as_str()).filter(|p| p.is_empty() || p.starts_with('/'))?))).max_by_key(|(at, ..)| at.len())
    }

    fn file(&self, path: &str, asked: &HeaderMap) -> Reply {
        let Some((at, app, path)) = self.app(path) else { return refuse(StatusCode::NOT_FOUND, "no such thing here") };
        let Some(f) = app.get(if path == "/" { "/index.html" } else { path }) else {
            // The app is one page, whose parts are behind its `#`: whoever asks for a part by its path is sent there, and the app says if it has none. A file that is not here is only that.
            let part = path.trim_start_matches('/');
            let to = (part.rsplit('/').next().is_some_and(|last| !last.contains('.')) && part.bytes().all(|b| b.is_ascii_alphanumeric() || b"-_/".contains(&b)))
                .then(|| if part.is_empty() { format!("{at}/") } else { format!("{at}/#/{part}") });
            let mut r = Response::new(Full::new(if to.is_some() { Bytes::new() } else { Bytes::from_static(b"Not found.\n") }));
            *r.status_mut() = if to.is_some() { StatusCode::TEMPORARY_REDIRECT } else { StatusCode::NOT_FOUND };
            r.headers_mut().insert(header::CONTENT_TYPE, HeaderValue::from_static("text/plain; charset=utf-8"));
            r.headers_mut().insert(header::CACHE_CONTROL, HeaderValue::from_static("no-cache"));
            if let Some(to) = to.and_then(|t| HeaderValue::from_str(&t).ok()) {
                r.headers_mut().insert(header::LOCATION, to);
            }
            return guarded(r);
        };
        let packed = f.br.as_ref().filter(|_| takes_brotli(asked));
        let mut r = Response::new(Full::new(packed.unwrap_or(&f.body).clone()));
        r.headers_mut().insert(header::CONTENT_TYPE, HeaderValue::from_static(f.mime));
        if packed.is_some() {
            r.headers_mut().insert(header::CONTENT_ENCODING, HeaderValue::from_static("br"));
        }
        if f.br.is_some() {
            r.headers_mut().insert(header::VARY, HeaderValue::from_static("accept-encoding"));
        }
        // The bundler puts a digest of its bytes into the name of each file there.
        let cache = if path.starts_with("/assets/") { "public, max-age=31536000, immutable" } else { "no-cache" };
        r.headers_mut().insert(header::CACHE_CONTROL, HeaderValue::from_static(cache));
        guarded(r)
    }

    /// The network that has `path`, and the path there.
    fn network<'a>(&self, path: &'a str) -> Option<(&Arc<Front>, &'a str)> {
        self.networks.iter().find_map(|(at, f)| Some((f, under(at, path)?)))
    }

    /// `GET /networks`: where each is, and what its node says of it at `/network`, which is null while it does not answer.
    async fn all(&self) -> Reply {
        let one = |(at, f): &(String, Arc<Front>)| {
            let (at, f) = (format!("{at}/node"), f.clone());
            async move {
                let b = f.look("/network").await.into_body().collect().await.map(|b| b.to_bytes()).unwrap_or_default();
                let v: serde_json::Value = serde_json::from_slice(&b).unwrap_or_default();
                serde_json::json!({ "at": at, "network": v["ok"] })
            }
        };
        let all = futures_util::future::join_all(self.networks.iter().map(one)).await;
        passed(StatusCode::OK, serde_json::json!({ "ok": all }).to_string().into())
    }

    async fn studio_ssr(&self, peer: IpAddr, headers: &HeaderMap, full_path: &str) -> Option<Reply> {
        let (at, app, inner) = self.app(full_path)?;
        let tail = inner.strip_prefix("/studio/")?;
        let (id, want_png) = match tail.strip_suffix(".png") {
            Some(id) => (id, true),
            None => (tail, false),
        };
        if !crate::studio_desk::is_studio_id(id) {
            return None;
        }
        let front = self.networks.iter().find(|(a, _)| a == at).map(|(_, f)| f);
        if let Some(f) = front {
            let caller = who(peer, headers, &f.behind);
            if let Err(r) = f.admit(caller, What::Look) {
                return Some(guarded(r));
            }
        }
        let piece = match front {
            Some(f) => f.studio_piece(id).await,
            None => None,
        };
        if want_png {
            let Some(p) = piece.filter(|p| p.record.shown) else {
                return Some(guarded(refuse(StatusCode::NOT_FOUND, "no public studio piece of that id")));
            };
            let png = match front {
                Some(f) => f.studio_png(&p),
                None => crate::studio_desk::render_piece_png(&p, crate::studio_desk::PNG_SCALE).map(Bytes::from),
            };
            let Some(png) = png else {
                return Some(guarded(refuse(StatusCode::NOT_FOUND, "no public studio piece of that id")));
            };
            let mut r = Response::new(Full::new(png));
            r.headers_mut().insert(header::CONTENT_TYPE, HeaderValue::from_static("image/png"));
            // Under the piece's own name the picture never changes. Under its number, or part of a digest, it is another once the piece moves.
            let cache = if id == p.content_id { "public, max-age=86400, immutable" } else { "no-cache" };
            r.headers_mut().insert(header::CACHE_CONTROL, HeaderValue::from_static(cache));
            return Some(guarded(r));
        }
        let index_html = std::str::from_utf8(&app.get("/index.html")?.body).ok()?;
        let html = crate::studio_desk::render_studio_ssr_html(index_html, at, id, piece.as_ref(), self.origin.as_deref());
        let mut r = Response::new(Full::new(Bytes::from(html)));
        r.headers_mut().insert(header::CONTENT_TYPE, HeaderValue::from_static("text/html; charset=utf-8"));
        r.headers_mut().insert(header::CACHE_CONTROL, HeaderValue::from_static("no-cache"));
        Some(guarded(r))
    }

    async fn serve(self: Arc<Self>, peer: IpAddr, req: Request<Incoming>) -> Reply {
        let path = req.uri().path().to_string();
        if let Some((front, path)) = self.network(&path) {
            return front.clone().serve(path, peer, req).await;
        }
        if !matches!(*req.method(), Method::GET | Method::HEAD) {
            return guarded(refuse(StatusCode::METHOD_NOT_ALLOWED, "GET"));
        }
        if path == "/networks" {
            self.all().await
        } else if let Some(r) = self.studio_ssr(peer, req.headers(), &path).await {
            r
        } else {
            self.file(&path, req.headers())
        }
    }
}

/// Mark a renewal only on the two local admission paths, before
/// dispatch. A proxy may retain the body but omit Retry-After.
pub(crate) fn post_busy(path: &str, why: &str) -> Reply {
    let mut r = busy(why);
    if path == "/renew"
        && let Some(seconds) = r.headers().get(header::RETRY_AFTER)
            .and_then(|v| v.to_str().ok()).and_then(|s| s.parse::<u64>().ok())
    {
        let body = serde_json::json!({"error":why, "renewal":"notForwarded", "retryAfter":seconds});
        *r.body_mut() = Full::new(Bytes::from(body.to_string()));
    }
    r
}

/// Once sent upstream, even an identical refusal body cannot speak
/// for admission at this front.
pub(crate) fn post_answer(path: &str, status: StatusCode, body: Bytes) -> Reply {
    if path == "/renew" && status == StatusCode::TOO_MANY_REQUESTS {
        return refuse(status, "it may have run: the renewal was forwarded before a node reported a limit");
    }
    passed(status, body)
}

fn passed(status: StatusCode, b: Bytes) -> Reply {
    let mut r = reply(status, Vec::new(), true);
    *r.body_mut() = Full::new(b);
    r
}

/// What a browser is told of a page of ours. The page's own policy is in its HTML.
fn guarded(mut r: Reply) -> Reply {
    const SAYS: [(HeaderName, &str); 5] = [
        (header::X_CONTENT_TYPE_OPTIONS, "nosniff"),
        (header::REFERRER_POLICY, "no-referrer"),
        (header::CONTENT_SECURITY_POLICY, "frame-ancestors 'none'"),
        (HeaderName::from_static("cross-origin-opener-policy"), "same-origin"),
        // With the one above, a worker may wait for the GPU (`dreggference/web/webgpu-prover`).
        (HeaderName::from_static("cross-origin-embedder-policy"), "require-corp"),
    ];
    for (k, v) in SAYS {
        r.headers_mut().insert(k, HeaderValue::from_static(v));
    }
    r
}

/// Pass the node's events on to everybody who listens, from one socket. What was looked at before an event may be otherwise after it, so nothing of that is kept.
async fn relay(f: Arc<Front>) {
    loop {
        let host = f.nodes.first().trim_start_matches("http://").to_string();
        if let Ok(tcp) = TcpStream::connect(&host).await
            && let Ok((mut ws, _)) = tokio_tungstenite::client_async(format!("ws://{host}/ws"), tcp).await
        {
            // The node pings every twenty seconds.
            while let Ok(Some(Ok(m))) = tokio::time::timeout(Duration::from_secs(60), ws.next()).await {
                if let Some(e) = m.to_text().ok().and_then(|t| serde_json::from_str(t).ok()) {
                    f.kept.lock().unwrap_or_else(|e| e.into_inner()).clear();
                    let _ = f.events.send(e);
                }
            }
        }
        tokio::time::sleep(Duration::from_secs(2)).await;
    }
}

/// Serve until the process ends. It reads the web app, takes its address, gives up everything else ([`crate::confine`]), and only then listens to anybody.
pub fn run(c: FrontConfig) -> Result<(), String> {
    let plain = |u: &str| {
        let u = u.trim_end_matches('/').to_string();
        if u.starts_with("http://") { Ok(u) } else { Err(format!("{u}: a node on this machine or its private network, as http://<host>:<port>")) }
    };
    let mut also = vec![Also { at: String::new(), web_root: None, node: c.node, others: c.others, faucet: c.faucet, solana: c.solana, explorer: c.explorer, follower: c.follower, sequencer: c.sequencer, limits: c.limits }];
    also.extend(c.also);
    for (n, a) in also.iter_mut().enumerate() {
        a.node = plain(&a.node)?;
        for u in a.others.iter_mut().chain(&mut a.faucet).chain(&mut a.solana).chain(&mut a.explorer).chain(&mut a.follower).chain(&mut a.sequencer) {
            *u = plain(u)?;
        }
        let name = a.at.strip_prefix('/').unwrap_or("");
        if n > 0 && (name.is_empty() || matches!(name, "node" | "networks" | "assets") || !name.bytes().all(|b| b.is_ascii_lowercase() || b == b'-')) {
            return Err(format!("{:?} is no place for a network: a / and a word of small letters", a.at));
        }
    }
    if also.iter().enumerate().any(|(n, a)| also[..n].iter().any(|b| b.at == a.at)) {
        return Err("two networks at one place".into());
    }
    let ports = landlock_ports(&also)?;
    let confines = crate::confine::confines();
    // It stays up for as long as this runs.
    let (_running, stop) = watch::channel(false);
    for_strangers(&c.bind_addr, cfg!(debug_assertions))?;
    if let Some(o) = &c.public_origin
        && crate::studio_desk::origin_of(Some(o.as_str())).is_none()
    {
        return Err(format!("{o:?} is no origin: https://<host>, and a port if it has one"));
    }
    let first = Arc::new(site(&c.web_root)?);
    let apps = also.iter().map(|a| Ok((a.at.clone(), match &a.web_root { Some(root) => Arc::new(site(root)?), None => first.clone() }))).collect::<Result<Vec<_>, String>>()?;
    let listener = std::net::TcpListener::bind(&c.bind_addr).and_then(|l| l.set_nonblocking(true).map(|()| l)).map_err(|e| format!("{}: {e}", c.bind_addr))?;
    crate::confine::may_listen(listener.local_addr().map_err(|e| e.to_string())?.ip(), &c.behind, confines)?;
    if confines {
        crate::confine::confine(&ports)?;
    } else {
        eprintln!("not confined, for this system has no Landlock 4 (Linux 6.7): it serves this machine alone");
    }
    eprintln!("serving {} files and {} at http://{}", apps.iter().map(|(_, a)| a.len()).sum::<usize>(), also.iter().map(|a| a.node.as_str()).collect::<Vec<_>>().join(" and "), c.bind_addr);
    let http = reqwest::Client::builder().connect_timeout(Duration::from_secs(2)).no_proxy().redirect(reqwest::redirect::Policy::none()).build().map_err(|e| e.to_string())?;
    let sockets: usize = also.iter().map(|a| 2 * a.limits.all_sockets).sum();
    let networks = also.into_iter().map(|a| {
        let front = Front::new(&a, &c.behind, http.clone(), stop.clone());
        (a.at, Arc::new(front))
    });
    let site = Arc::new(Site { apps, networks: networks.collect(), origin: c.public_origin.clone() });
    tokio::runtime::Builder::new_multi_thread().enable_all().build().map_err(|e| format!("tokio: {e}"))?.block_on(async {
        let listener = TcpListener::from_std(listener).map_err(|e| e.to_string())?;
        for (_, f) in &site.networks {
            f.nodes.watch();
            tokio::spawn(relay(f.clone()));
        }
        // Everybody's connections come from a proxy of ours, if there is one, and the address that asks is known with the request.
        let behind = c.behind.clone();
        let each = move |who| if behind.iter().any(|b| known_as(*b) == who) { usize::MAX } else { CONNECTIONS };
        listen_to_each(listener, ROOM + sockets, each, move |from, req| site.clone().serve(from, req)).await;
        Ok(())
    })
}

/// Every TCP port that the confined front may connect to.
fn landlock_ports(also: &[Also]) -> Result<Vec<u16>, String> {
    also.iter()
        .flat_map(|a| std::iter::once(&a.node).chain(&a.others).chain(&a.faucet).chain(&a.solana).chain(&a.explorer).chain(&a.follower).chain(&a.sequencer))
        .map(|u| at(u).map(|a| a.port()))
        .collect()
}

/// The address in a URL of the configuration: numbers, since a confined process can look up no name.
fn at(url: &str) -> Result<SocketAddr, String> {
    url.trim_start_matches("http://").parse().map_err(|_| format!("{url}: http://<IP address>:<port>"))
}

/// Whether a build may stand before strangers at `bind`. One with debug assertions, as `cargo test`, `cargo build` and the test profile make it, stops at checks that are for its
/// authors, and it is slow; such a build serves this machine alone. The nodes behind are of the same build.
fn for_strangers(bind: &str, debug: bool) -> Result<(), String> {
    let here = bind.parse::<std::net::SocketAddr>().map_or(bind.starts_with("localhost:"), |a| a.ip().is_loopback());
    if debug && !here {
        return Err(format!("{bind}: this is a test build, with debug assertions. Build what others use with `cargo build --release --locked -p solana-squared-node`, or serve this machine alone, at 127.0.0.1"));
    }
    Ok(())
}
