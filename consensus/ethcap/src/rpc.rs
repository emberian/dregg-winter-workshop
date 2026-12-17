//! JSON-RPC over HTTPS to a public Ethereum endpoint. Requests carry a generic user agent and
//! nothing else about who sends them. Batches are sent as JSON arrays and their answers matched
//! by id.

use serde_json::{json, Value};

pub struct Rpc {
    url: String,
    pub requests: usize,
}

const BODY_LIMIT: u64 = 1 << 30;

impl Rpc {
    pub fn new(url: &str) -> Rpc {
        Rpc { url: url.to_string(), requests: 0 }
    }

    fn post(&mut self, body: String) -> Result<Value, String> {
        let mut last = String::new();
        for attempt in 0..4 {
            if attempt > 0 {
                std::thread::sleep(std::time::Duration::from_millis(500 << attempt));
            }
            self.requests += 1;
            let sent = ureq::post(&self.url)
                .header("Content-Type", "application/json")
                .header("User-Agent", "ethcap/0.1")
                .config()
                .http_status_as_error(false)
                .timeout_global(Some(std::time::Duration::from_secs(90)))
                .build()
                .send(body.as_bytes());
            let mut resp = match sent {
                Ok(r) => r,
                Err(e) => {
                    last = format!("transport: {e}");
                    continue;
                }
            };
            let status = resp.status().as_u16();
            let bytes = match resp.body_mut().with_config().limit(BODY_LIMIT).read_to_vec() {
                Ok(b) => b,
                Err(e) => {
                    last = format!("reading body: {e}");
                    continue;
                }
            };
            if status == 429 || status >= 500 {
                last = format!("HTTP {status}");
                continue;
            }
            if status != 200 {
                return Err(format!("HTTP {status}: {}", String::from_utf8_lossy(&bytes[..bytes.len().min(300)])));
            }
            return serde_json::from_slice(&bytes).map_err(|e| format!("response is not JSON: {e}"));
        }
        Err(format!("{} after 4 attempts: {last}", self.url))
    }

    pub fn call(&mut self, method: &str, params: Value) -> Result<Value, String> {
        let v = self.post(json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).to_string())?;
        answer(method, v)
    }

    /// Send the calls as batches of at most `chunk`; answers come back in call order.
    pub fn batch(&mut self, calls: &[(String, Value)], chunk: usize) -> Result<Vec<Value>, String> {
        let mut out = Vec::with_capacity(calls.len());
        for (ci, part) in calls.chunks(chunk).enumerate() {
            eprintln!("  batch {} of {} ({} calls, {})", ci + 1, calls.len().div_ceil(chunk), part.len(), part[0].0);
            out.extend(self.send(part)?);
        }
        Ok(out)
    }

    /// One JSON-RPC batch; its answers in call order.
    fn send(&mut self, part: &[(String, Value)]) -> Result<Vec<Value>, String> {
        let reqs: Vec<Value> = part
            .iter()
            .enumerate()
            .map(|(i, (m, p))| json!({"jsonrpc": "2.0", "id": i, "method": m, "params": p}))
            .collect();
        let v = self.post(Value::Array(reqs).to_string())?;
        let Value::Array(answers) = v else {
            return Err(format!("answer is not an array: {}", short(&v)));
        };
        let mut slots: Vec<Option<Value>> = vec![None; part.len()];
        for a in answers {
            let id = a.get("id").and_then(Value::as_u64).ok_or("batch answer without id")? as usize;
            if id >= part.len() {
                return Err("batch answer with an unknown id".into());
            }
            slots[id] = Some(answer(&part[id].0, a)?);
        }
        slots
            .into_iter()
            .enumerate()
            .map(|(i, s)| s.ok_or_else(|| format!("no answer for {} #{i}", part[i].0)))
            .collect()
    }
}

/// Send the calls in batches of at most `chunk` across several endpoints at once, one thread
/// per endpoint, each taking the next unanswered batch. A batch an endpoint fails is left for
/// the others, and that endpoint stops. Answers come back in call order. What the answers say
/// is checked by the caller (every proof against a header's state root), so which endpoint
/// answered a batch does not matter.
pub fn fan_out(endpoints: &[String], calls: &[(String, Value)], chunk: usize) -> Result<Vec<Value>, String> {
    use std::sync::Mutex;
    let parts: Vec<&[(String, Value)]> = calls.chunks(chunk).collect();
    let answers: Mutex<Vec<Option<Vec<Value>>>> = Mutex::new(vec![None; parts.len()]);
    let pending: Mutex<Vec<usize>> = Mutex::new((0..parts.len()).rev().collect());
    let failures: Mutex<Vec<String>> = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for url in endpoints {
            let (parts, answers, pending, failures) = (&parts, &answers, &pending, &failures);
            s.spawn(move || {
                let mut rpc = Rpc::new(url);
                loop {
                    let Some(i) = pending.lock().unwrap().pop() else { return };
                    match rpc.send(parts[i]) {
                        Ok(v) => {
                            let mut a = answers.lock().unwrap();
                            a[i] = Some(v);
                            let done = a.iter().filter(|x| x.is_some()).count();
                            if done % 20 == 0 {
                                eprintln!("  {done} of {} batches ({})", parts.len(), parts[0][0].0);
                            }
                        }
                        Err(e) => {
                            pending.lock().unwrap().push(i);
                            failures.lock().unwrap().push(format!("{url}: {e}"));
                            return;
                        }
                    }
                }
            });
        }
    });
    let answers = answers.into_inner().unwrap();
    if answers.iter().any(Option::is_none) {
        return Err(format!("every endpoint stopped: {}", failures.into_inner().unwrap().join("; ")));
    }
    for f in failures.into_inner().unwrap() {
        eprintln!("  an endpoint stopped: {f}");
    }
    Ok(answers.into_iter().flatten().flatten().collect())
}

fn answer(method: &str, mut v: Value) -> Result<Value, String> {
    if let Some(err) = v.get("error") {
        return Err(format!("{method}: node error {}", short(err)));
    }
    v.get_mut("result").map(Value::take).ok_or_else(|| format!("{method}: neither result nor error: {}", short(&v)))
}

fn short(v: &Value) -> String {
    let s = v.to_string();
    s.chars().take(300).collect()
}
