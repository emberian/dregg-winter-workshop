// One recorded operation. Each variant is a separate run, never an inferred branch.
export type Fact = [label: string, value: string];
export interface Step {
  from: number; // zero-based participant indices
  to: number; // equal to from for work within a single participant
  label: string; // short, <= 30 chars
  body: string; // what happened here in plain language, one or two sentences
  facts: Fact[]; // 2-4 label/value pairs, prefer short values
}
export interface Run {
  id: string;
  name: string; // short scenario name for chooser
  outcome: string; // plain language result, <= 110 chars
  metrics: [Fact, Fact, Fact]; // end-of-run, short labels and short values
  steps: Step[]; // 4-7
  retained: string; // what a returning participant needs, one or two sentences
  limit: string; // exact scope, one or two sentences
}
export interface Flow {
  id: string;
  title: string;
  platform: string; // short environment label for comparison
  method: string;
  chapter: [number: number, destination: string];
  links: [label: string, route: string][];
  environment: string; // exact test environment
  actors: string[]; // 3 or 4 short role names
  runs: Run[];
  sources: [title: string, repoPath: string][]; // path relative to repo root
}
