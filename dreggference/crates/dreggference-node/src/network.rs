/*
 * SPDX-License-Identifier: Apache-2.0 OR MIT
 */
//! One network description for every role of a stack, schema
//! `dreggfi-network/1` (`dreggference/web/ops/network/*.json`).
//!
//! `fi-stack` starts the processes of the `stack` section and gives each
//! child `DREGG_NETWORK` (the absolute path of the description) and `FI_RUN`
//! (the run directory). A role reads the sections that concern it through
//! [`Description::from_env`]. Without `DREGG_NETWORK` a role behaves as it
//! did before descriptions existed.
//!
//! String values may contain `${RUN}` (the run directory), `${BIN}` (the
//! directory of the running executable) and `${NAME}` (an environment
//! variable). A section is resolved when it is read, and a variable with no
//! value is an error there. [`Description::resolved`] reads every section
//! but `deploy`, whose variables (a source tree, a toolchain, keys) exist
//! only on the host that deploys.
//!
//! This module owns the reader, the variables, `stack`, `deploy` and
//! `market.model`.
//! The other keys of `market` (ledger, scope, asset, clock, schedule,
//! roster) are read by the market code from [`Description::section`].
use serde::Deserialize;
use serde_json::Value;
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

pub const SCHEMA: &str = "dreggfi-network/1";
/// Environment variable naming the description for a role.
pub const ENV: &str = "DREGG_NETWORK";
/// Environment variable naming the run directory for a role.
pub const RUN_ENV: &str = "FI_RUN";
/// The registered model every description may name.
pub const BONSAI_2B: &str = "ternary-bonsai-2-2b";

pub struct Description {
    path: PathBuf,
    root: Value,
    run: Option<PathBuf>,
    bin: PathBuf,
}

/// `market.model`: which weights the market's roles serve and replay.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Model {
    /// A model with a pinned file, commitment and plan. The MODEL argument
    /// of a role is the path of that file.
    Registered(String),
    /// The generated four-layer model. The MODEL argument of a role is `-`.
    /// Only builds with the `litesvm-harness` feature contain it.
    Synthetic(Synthetic),
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Synthetic {
    pub seed: u64,
    /// Optional pin of the plan digest computed from the generated weights,
    /// as 64 hexadecimal digits. A role whose weights give another plan
    /// stops before serving or buying.
    #[serde(default)]
    pub plan: Option<String>,
}

/// One entry of `stack.processes`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Process {
    pub name: String,
    pub exe: PathBuf,
    #[serde(default)]
    pub args: Vec<String>,
    #[serde(default)]
    pub env: BTreeMap<String, String>,
    /// Names of processes whose `ready_file` must exist before this starts.
    #[serde(default)]
    pub after: Vec<String>,
    /// A file the process writes once it serves. Without one the process
    /// counts as ready as soon as it has started.
    #[serde(default)]
    pub ready_file: Option<PathBuf>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Stack {
    processes: Vec<Process>,
}

/// One entry of `deploy.steps`: a command run once, to completion, by
/// `fi-stack deploy`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Step {
    pub name: String,
    /// The invocation of `fi-stack deploy` that runs this step (`deploy`
    /// unless named): a deployment that waits for an outside action, such
    /// as an owner signing transactions, continues in a later phase.
    #[serde(default = "default_phase")]
    pub phase: String,
    pub exe: PathBuf,
    #[serde(default)]
    pub args: Vec<String>,
    #[serde(default)]
    pub env: BTreeMap<String, String>,
    /// A file the step must leave non-empty when it exits 0.
    #[serde(default)]
    pub creates: Option<PathBuf>,
}

fn default_phase() -> String {
    "deploy".into()
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Deploy {
    steps: Vec<Step>,
}

impl Description {
    /// Read `path`. `run` gives `${RUN}`. Nothing is resolved yet.
    pub fn read(path: &Path, run: Option<&Path>) -> Result<Self, String> {
        let path = std::fs::canonicalize(path)
            .map_err(|e| format!("network description {}: {e}", path.display()))?;
        let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let root: Value =
            serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))?;
        if root.get("schema").and_then(Value::as_str) != Some(SCHEMA) {
            return Err(format!("{}: expected schema {SCHEMA}", path.display()));
        }
        if root.get("network").and_then(Value::as_str).is_none() {
            return Err(format!("{}: missing network name", path.display()));
        }
        let exe = std::env::current_exe().map_err(|e| e.to_string())?;
        let bin = exe
            .parent()
            .ok_or("executable has no directory")?
            .to_owned();
        Ok(Self {
            path,
            root,
            run: run.map(Path::to_owned),
            bin,
        })
    }

    /// The description named by `DREGG_NETWORK`, with `${RUN}` from `FI_RUN`.
    pub fn from_env() -> Result<Option<Self>, String> {
        let Some(path) = std::env::var_os(ENV) else {
            return Ok(None);
        };
        let run = std::env::var_os(RUN_ENV).map(PathBuf::from);
        Self::read(Path::new(&path), run.as_deref()).map(Some)
    }

    /// Absolute path of the file, as given to children in `DREGG_NETWORK`.
    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn name(&self) -> &str {
        self.root["network"].as_str().unwrap_or_default()
    }

    fn variable(&self, name: &str) -> Result<String, String> {
        let text = |p: &Path| {
            p.to_str()
                .map(str::to_owned)
                .ok_or_else(|| format!("${{{name}}} is not UTF-8"))
        };
        match name {
            "RUN" => text(
                self.run
                    .as_deref()
                    .ok_or("${RUN} has no value: no run directory was given")?,
            ),
            "BIN" => text(&self.bin),
            _ => std::env::var(name).map_err(|_| format!("${{{name}}} has no value")),
        }
    }

    fn resolve_text(&self, text: &str) -> Result<String, String> {
        let mut out = String::with_capacity(text.len());
        let mut rest = text;
        while let Some(start) = rest.find("${") {
            out.push_str(&rest[..start]);
            let after = &rest[start + 2..];
            let end = after
                .find('}')
                .ok_or_else(|| format!("unterminated variable in {text:?}"))?;
            let name = &after[..end];
            if name.is_empty()
                || !name
                    .bytes()
                    .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
            {
                return Err(format!("invalid variable name in {text:?}"));
            }
            out.push_str(&self.variable(name)?);
            rest = &after[end + 1..];
        }
        out.push_str(rest);
        Ok(out)
    }

    fn resolve(&self, value: &Value, at: &str) -> Result<Value, String> {
        Ok(match value {
            Value::String(text) => {
                Value::String(self.resolve_text(text).map_err(|e| format!("{at}: {e}"))?)
            }
            Value::Array(items) => Value::Array(
                items
                    .iter()
                    .enumerate()
                    .map(|(i, item)| self.resolve(item, &format!("{at}[{i}]")))
                    .collect::<Result<_, _>>()?,
            ),
            Value::Object(fields) => Value::Object(
                fields
                    .iter()
                    .map(|(key, item)| {
                        Ok((key.clone(), self.resolve(item, &format!("{at}.{key}"))?))
                    })
                    .collect::<Result<_, String>>()?,
            ),
            other => other.clone(),
        })
    }

    /// One top-level section with its variables replaced, if present.
    pub fn section(&self, name: &str) -> Result<Option<Value>, String> {
        self.root
            .get(name)
            .map(|value| self.resolve(value, name))
            .transpose()
    }

    /// The whole description with every variable replaced, `deploy` as written.
    pub fn resolved(&self) -> Result<Value, String> {
        let mut root = self.root.clone();
        let deploy = root.as_object_mut().and_then(|o| o.remove("deploy"));
        let mut out = self
            .resolve(&root, "")
            .map_err(|e| e.trim_start_matches('.').to_owned())?;
        if let (Some(deploy), Some(o)) = (deploy, out.as_object_mut()) {
            o.insert("deploy".into(), deploy);
        }
        Ok(out)
    }

    /// The `deploy.steps` of `phase`, in the order written, resolved.
    pub fn deploy(&self, phase: &str) -> Result<Vec<Step>, String> {
        let Some(deploy) = self.section("deploy")? else {
            return Ok(Vec::new());
        };
        let deploy: Deploy = serde_json::from_value(deploy).map_err(|e| format!("deploy: {e}"))?;
        for (i, s) in deploy.steps.iter().enumerate() {
            if s.name.is_empty()
                || !s.name.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
            {
                return Err(format!("deploy: invalid step name {:?}", s.name));
            }
            if deploy.steps[..i].iter().any(|t| t.name == s.name) {
                return Err(format!("deploy: duplicate step {}", s.name));
            }
            if !s.exe.is_absolute() || s.creates.as_ref().is_some_and(|f| !f.is_absolute()) {
                return Err(format!("deploy: {} needs absolute exe and creates paths", s.name));
            }
        }
        Ok(deploy.steps.into_iter().filter(|s| s.phase == phase).collect())
    }

    /// `stack.processes` in an order that starts each process after the
    /// ones it names in `after`. A description without `stack` has none.
    pub fn stack(&self) -> Result<Vec<Process>, String> {
        let Some(stack) = self.section("stack")? else {
            return Ok(Vec::new());
        };
        let stack: Stack = serde_json::from_value(stack).map_err(|e| format!("stack: {e}"))?;
        let mut pending = stack.processes;
        for (i, p) in pending.iter().enumerate() {
            if p.name.is_empty()
                || !p
                    .name
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
            {
                return Err(format!("stack: invalid process name {:?}", p.name));
            }
            if pending[..i].iter().any(|q| q.name == p.name) {
                return Err(format!("stack: duplicate process {}", p.name));
            }
            if !p.exe.is_absolute() || p.ready_file.as_ref().is_some_and(|f| !f.is_absolute()) {
                return Err(format!(
                    "stack: {} needs absolute exe and ready_file paths",
                    p.name
                ));
            }
            for name in &p.after {
                let Some(dependency) = pending.iter().find(|q| &q.name == name) else {
                    return Err(format!("stack: {} starts after unknown {name}", p.name));
                };
                if dependency.ready_file.is_none() {
                    return Err(format!(
                        "stack: {} starts after {name}, which has no ready_file",
                        p.name
                    ));
                }
            }
        }
        let mut ordered: Vec<Process> = Vec::with_capacity(pending.len());
        while !pending.is_empty() {
            let Some(next) = pending
                .iter()
                .position(|p| p.after.iter().all(|a| ordered.iter().any(|o| &o.name == a)))
            else {
                return Err(format!(
                    "stack: {} is part of a dependency cycle",
                    pending[0].name
                ));
            };
            ordered.push(pending.remove(next));
        }
        Ok(ordered)
    }

    /// `market.model`. A description without one sells the registered 2B.
    pub fn model(&self) -> Result<Model, String> {
        match self.root.get("market").and_then(|m| m.get("model")) {
            None => Ok(Model::default()),
            Some(model) => serde_json::from_value(self.resolve(model, "market.model")?)
                .map_err(|e| format!("market.model: {e}")),
        }
    }
}

impl Default for Model {
    fn default() -> Self {
        Self::Registered(BONSAI_2B.into())
    }
}

impl Model {
    /// The selection for this process: `market.model` of the description in
    /// `DREGG_NETWORK`, or the registered 2B when no description is named.
    pub fn from_env() -> Result<Self, String> {
        match Description::from_env()? {
            Some(description) => description.model(),
            None => Ok(Self::default()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn write(dir: &Path, body: &str) -> PathBuf {
        let path = dir.join("net.json");
        std::fs::write(&path, body).unwrap();
        path
    }

    #[test]
    fn sections_resolve_separately_and_missing_variables_are_named() {
        let dir = tempfile::tempdir().unwrap();
        let path = write(
            dir.path(),
            r#"{"schema":"dreggfi-network/1","network":"t",
                "gateway":{"root":"${FI_NETWORK_TEST_UNSET_VARIABLE}"},
                "market":{"model":{"synthetic":{"seed":7}}},
                "stack":{"processes":[
                  {"name":"b","exe":"${BIN}/x","args":["${RUN}/b"],"after":["a"]},
                  {"name":"a","exe":"/bin/x","ready_file":"${RUN}/a/ready"}]}}"#,
        );
        let run = dir.path().join("run");
        let d = Description::read(&path, Some(&run)).unwrap();
        let stack = d.stack().unwrap();
        assert_eq!(
            stack.iter().map(|p| p.name.as_str()).collect::<Vec<_>>(),
            ["a", "b"]
        );
        assert_eq!(stack[1].args, [format!("{}/b", run.display())]);
        assert_eq!(stack[0].ready_file, Some(run.join("a/ready")));
        assert_eq!(
            d.model().unwrap(),
            Model::Synthetic(Synthetic {
                seed: 7,
                plan: None
            })
        );
        let err = d.resolved().unwrap_err();
        assert_eq!(
            err,
            "gateway.root: ${FI_NETWORK_TEST_UNSET_VARIABLE} has no value"
        );
        // The same file without a run directory cannot place its stack.
        let err = Description::read(&path, None).unwrap().stack().unwrap_err();
        assert!(err.contains("${RUN} has no value"), "{err}");
    }

    #[test]
    fn stack_shape_errors_are_reported_before_anything_starts() {
        let dir = tempfile::tempdir().unwrap();
        let check = |processes: &str| {
            let path = write(
                dir.path(),
                &format!(
                    r#"{{"schema":"dreggfi-network/1","network":"t","stack":{{"processes":[{processes}]}}}}"#
                ),
            );
            Description::read(&path, Some(dir.path()))
                .unwrap()
                .stack()
                .unwrap_err()
        };
        assert!(check(r#"{"name":"a","exe":"/x","after":["b"]}"#).contains("unknown b"));
        assert!(
            check(r#"{"name":"a","exe":"/x"},{"name":"b","exe":"/x","after":["a"]}"#)
                .contains("no ready_file")
        );
        assert!(check(
            r#"{"name":"a","exe":"/x","ready_file":"/a","after":["b"]},
               {"name":"b","exe":"/x","ready_file":"/b","after":["a"]}"#
        )
        .contains("cycle"));
        assert!(check(r#"{"name":"a","exe":"x"}"#).contains("absolute"));
        assert!(check(r#"{"name":"a","exe":"/x"},{"name":"a","exe":"/x"}"#).contains("duplicate"));
        assert!(check(r#"{"name":"a","exe":"/x","shell":"sh -c"}"#).contains("unknown field"));
        let path = write(dir.path(), r#"{"schema":"other/1","network":"t"}"#);
        assert!(Description::read(&path, None).is_err());
    }

    #[test]
    fn deploy_steps_resolve_only_when_deploying_and_split_by_phase() {
        let dir = tempfile::tempdir().unwrap();
        let path = write(
            dir.path(),
            r#"{"schema":"dreggfi-network/1","network":"t","deploy":{"steps":[
                {"name":"a","exe":"${FI_TEST_DEPLOY_TREE_UNSET}/x","creates":"${RUN}/a"},
                {"name":"b","phase":"verify","exe":"/bin/true"}]}}"#,
        );
        let d = Description::read(&path, Some(dir.path())).unwrap();
        assert!(d.resolved().is_ok(), "deploy variables are not needed to read the rest");
        assert!(d.deploy("deploy").unwrap_err().contains("FI_TEST_DEPLOY_TREE_UNSET"));
        let verify = d.deploy("verify").unwrap_err();
        assert!(verify.contains("FI_TEST_DEPLOY_TREE_UNSET"), "the whole section resolves");
        let path = write(
            dir.path(),
            r#"{"schema":"dreggfi-network/1","network":"t","deploy":{"steps":[
                {"name":"a","exe":"/x","creates":"${RUN}/a"},{"name":"b","phase":"verify","exe":"/y"}]}}"#,
        );
        let d = Description::read(&path, Some(dir.path())).unwrap();
        let steps = d.deploy("deploy").unwrap();
        assert_eq!(steps.len(), 1);
        assert_eq!(steps[0].creates.as_deref(), Some(dir.path().join("a").as_path()));
        assert_eq!(d.deploy("verify").unwrap()[0].exe, PathBuf::from("/y"));
        let dup = write(
            dir.path(),
            r#"{"schema":"dreggfi-network/1","network":"t","deploy":{"steps":[
                {"name":"a","exe":"/x"},{"name":"a","exe":"/x","phase":"verify"}]}}"#,
        );
        assert!(Description::read(&dup, None).unwrap().deploy("deploy").unwrap_err().contains("duplicate"));
    }
}
