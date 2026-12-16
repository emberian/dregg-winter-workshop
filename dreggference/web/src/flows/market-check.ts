type Pair = [bigint, bigint];
type Result = [matches: boolean, headline: string, equation: string];

interface Check {
  question: string;
  terms: string;
  fields: [string, string];
  recorded: Pair;
  example: [label: string, ...Pair];
  compare: (first: bigint, second: bigint) => Result;
}

// tests/support/auction.rs fixes the price grid and the committee's clearing tick.
// Dark FBA's FundedBatch::settle uses the price, not the buyer's limit, for payment.
const price = (tick: bigint) => 100n + tick * 5n;
const reserve = 2n * price(5n);
const sale = price(2n);
const change = reserve - sale;
const expiry = 8n;

// tests/funded_pool5.rs, auction_change_funds_meter_and_worker_collects_after_client_departure
const unit = 2n;
const cap = 5n * unit;
const untouched = change - 2n * cap;
const earnedA = 2n * unit;
const earnedB = 4n * unit;

const checks: Record<string, Check> = {
  fill: {
    question: "Does the split pay the right price?",
    terms: `The buyer reserved 2 × 125 = ${reserve} quote. One lot of 10 goods sold for ${sale}.`,
    fields: ["Seller payout", "Buyer change"],
    recorded: [sale, change],
    example: ["Try 125 each", 125n, 125n],
    compare(seller, buyer) {
      const total = seller + buyer;
      const sum = `${seller} + ${buyer} = ${total} quote`;
      if (total > reserve) return [false, `Over budget by ${total - reserve} quote`, sum];
      if (total < reserve) return [false, `${reserve - total} quote unaccounted for`, sum];
      const match = seller === sale;
      return [
        match,
        match ? "Both payouts match" : "The total balances, but the price is wrong",
        `${sum}. Buyer change must be ${reserve} − ${sale} = ${change}.`,
      ];
    },
  },
  expiry: {
    question: "Can the buyer reclaim the bid?",
    terms: `Both deposits locked at slot 6 and expire at slot ${expiry}. Assume there has been no sale or prior refund.`,
    fields: ["Request slot", "Refund in quote"],
    recorded: [expiry, reserve],
    example: ["Try slot 7", 7n, reserve],
    compare(slot, refund) {
      if (slot < 6n) return [false, "Before the auction", "The pool first locked the deposits at slot 6."];
      if (slot < expiry)
        return [
          false,
          "Too early to recover either deposit",
          `Slot ${slot} < ${expiry}. All ${reserve} quote and 10 goods remain locked.`,
        ];
      const match = refund === reserve;
      return [
        match,
        match ? "The full refund is due" : "Only the full bid can be returned",
        `Slot ${slot} ≥ ${expiry}. The buyer can recover 2 × 125 = ${reserve} quote. The seller can recover 10 goods independently.`,
      ];
    },
  },
  workers: {
    question: "Does each worker get what they earned?",
    terms: `At 2 quote per token, A earned 2 × 2 = ${earnedA} and B earned 4 × 2 = ${earnedB}. Each has a separate ${cap}-quote budget.`,
    fields: ["A payout", "B payout"],
    recorded: [earnedA, earnedB],
    example: ["Try 6 each", 6n, 6n],
    compare(a, b) {
      if (a > cap || b > cap)
        return [
          false,
          "A worker exceeds its budget",
          `Neither worker can draw more than ${cap} quote, even if the other has funds left.`,
        ];
      const split = `Proposed pay is ${a} + ${b} = ${a + b} quote. Change plus refunds would be ${untouched} + ${cap - a} + ${cap - b} = ${change - a - b}.`;
      if (a % unit || b % unit) return [false, "Payments must be whole multiples of 2 quote", split];
      const match = a === earnedA && b === earnedB;
      return [
        match,
        match ? "Both payouts match the final vouchers" : "The split differs from the final vouchers",
        split,
      ];
    },
  },
};

// Read the decimal text directly. valueAsNumber would round large u64 values.
function amount(input: HTMLInputElement): bigint | undefined {
  if (!/^[0-9]{1,20}$/.test(input.value)) return;
  const value = BigInt(input.value);
  return value < 1n << 64n ? value : undefined;
}

export function mountMarketCheck(container: HTMLElement, run: string): void {
  container.replaceChildren();
  if (!Object.hasOwn(checks, run)) return;
  const check = checks[run]!;
  const form = document.createElement("form");
  form.addEventListener("submit", (event) => event.preventDefault());
  const title = document.createElement("h3");
  title.textContent = check.question;
  const terms = document.createElement("p");
  terms.textContent = check.terms;
  form.append(title, terms);
  const field = (text: string) => {
    const label = document.createElement("label");
    const input = document.createElement("input");
    input.type = "number";
    input.inputMode = "numeric";
    input.min = "0";
    input.step = "1";
    input.required = true;
    label.append(text, input);
    form.append(label);
    return input;
  };
  const first = field(check.fields[0]);
  const second = field(check.fields[1]);
  const output = document.createElement("output");
  output.setAttribute("aria-live", "polite");
  const update = () => {
    const a = amount(first);
    const b = amount(second);
    const [matches, headline, equation]: Result =
      a === undefined || b === undefined
        ? [false, "Enter two whole numbers", "Use digits only, from 0 to 18,446,744,073,709,551,615."]
        : check.compare(a, b);
    const status = document.createElement("strong");
    status.textContent = headline;
    output.dataset.match = String(matches);
    output.replaceChildren(status, document.createElement("br"), equation);
  };
  const load = (a: bigint, b: bigint) => {
    first.value = String(a);
    second.value = String(b);
    update();
  };
  const button = (text: string, a: bigint, b: bigint) => {
    const control = document.createElement("button");
    control.type = "button";
    control.textContent = text;
    control.addEventListener("click", () => load(a, b));
    form.append(control);
  };
  button(...check.example);
  button("Reset", ...check.recorded);
  const scope = document.createElement("small");
  scope.textContent = "This calculator compares amounts with the test terms. No proofs run or funds move.";
  form.append(output, scope);
  form.addEventListener("input", update);
  load(...check.recorded);
  container.append(form);
}
