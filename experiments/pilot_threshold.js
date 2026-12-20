"use strict";
// Run with node experiments/pilot_threshold.js > results/pilot_threshold.csv
// Expected excess gates for a learner with a uniform prior on TWO word laws.
// One pilot gives a first symbol, including stop. No Monte Carlo.
// The conditional letter law is shared, so the continuation count suffices.

const price = 0.5;
const q0 = 7 / 18;
const letters = [1/4, 1/9, 1/36];
const maxLength = 130;
function check(test) {
  if (!test) throw new Error("pilot audit failed");
}
function choose(n, k) {
  let z = 1;
  for (let i = 1; i <= k; i++) z = z * (n + 1 - i) / i;
  return z;
}
function plus(total, x) {
  const y = x - total.error;
  const next = total.value + y;
  total.error = (next - total.value) - y;
  total.value = next;
}
const empty = () => ({value: 0, error: 0});

// Normalize at the mode. Build both tails directly to avoid subtracting
// two nearly equal probabilities. left[i] = P(K<i), right[i] = P(K>=i).
function binomial(n, q) {
  const p = new Float64Array(n+1);
  const mode = Math.floor((n+1)*q);
  p[mode] = 1;
  for (let i = mode; i > 0; --i)
    p[i-1] = p[i] * i / (n-i+1) * (1-q) / q;
  for (let i = mode; i < n; ++i)
    p[i+1] = p[i] * (n-i) / (i+1) * q / (1-q);
  const total = p.reduce((a,b) => a+b, 0);
  const left = new Float64Array(n+2), right = new Float64Array(n+2);
  for (let i = 0; i <= n; ++i) left[i+1] = left[i] + p[i]/total;
  for (let i = n; i >= 0; --i) right[i] = right[i+1] + p[i]/total;
  check(Math.abs(right[0]-1) < 1e-11);
  return {left, right};
}

// The likelihood ratio P0/P1 increases with the number of continuations.
// For conflicting early choices the two possible regrets are a and b.
// The cost of the Bayes action, summed over pilot outcomes, is
// sum_k min(a P0(k), b P1(k)). The factor 1/2 is applied in the caller.
function overlap(n, q1) {
  const A = binomial(n,q0), B = binomial(n,q1);
  const intercept = n * Math.log((1-q0)/(1-q1));
  const slope = Math.log(q0/q1) - Math.log((1-q0)/(1-q1));
  return (a,b) => {
    const cut = Math.ceil((Math.log(b/a)-intercept)/slope);
    const i = Math.max(0,Math.min(n+1,cut));
    return a*A.left[i] + b*B.right[i];
  };
}

function auditOverlap() {
  for (const q of [0.21,0.36]) for (const n of [0,1,10,30]) {
    const f = overlap(n,q);
    for (const a of [0.01,0.5,1]) for (const b of [0.03,0.5,1.5]) {
      let exact = 0;
      for (let k = 0; k <= n; k++)
        exact += choose(n,k) * Math.min(a*q0**k*(1-q0)**(n-k),
                                        b*q**k*(1-q)**(n-k));
      check(Math.abs(f(a,b)-exact) < 1e-12);
    }
  }
}

function study(m) {
  const t = Math.log(m);
  const q1 = q0*Math.exp(-2/t);
  const budgets = [0,Math.ceil(t*t),Math.ceil(t*t*t)];
  const risks = budgets.map(n => overlap(n,q1));
  const regret = budgets.map(empty);
  const d0 = empty(), d1 = empty(), mass = empty(), altMass = empty();
  // Group complete pairs by letter counts over their concatenation.
  // (n+1) choices of split include the empty words.
  for (let n = 0; n <= maxLength; ++n) {
    const factor = ((1-q1)/(1-q0))**2 * Math.exp(-2*n/t);
    for (let i = 0; i <= n; ++i) for (let j = 0; j <= n-i; ++j) {
      const count = (n+1)*choose(n,i)*choose(n-i,j);
      const p = (1-q0)**2 * letters[0]**i * letters[1]**j * letters[2]**(n-i-j);
      plus(mass,count*p);
      plus(altMass,count*p*factor);
      const a = -Math.expm1(m*Math.log1p(-p));
      const b = -Math.expm1(m*Math.log1p(-p*factor));
      plus(d0,count*Math.min(price,a));
      plus(d1,count*Math.min(price,b));
      if ((a-price)*(b-price) < 0) {
        risks.forEach((f,r) => plus(regret[r],
          count*f(Math.abs(a-price),Math.abs(b-price))/2));
      }
    }
  }
  check(Math.abs(mass.value-1) < 1e-12 && Math.abs(altMass.value-1) < 1e-12);
  const L = maxLength+1;
  // Bound m times the omitted mass of either law.
  check(m*q0**L*((L+1)*(1-q0)+q0) < 1e-26);
  const oracle = (d0.value+d1.value)/2;
  check(regret[2].value <= regret[1].value && regret[1].value <= regret[0].value);
  return budgets.map((N,i) => [
    m.toExponential(0), q1.toFixed(9), N,
    oracle.toPrecision(12), regret[i].value.toPrecision(12),
    (regret[i].value/oracle).toPrecision(9),
    ((regret[i].value+price*N)/oracle).toPrecision(9)
  ].join(","));
}

auditOverlap();
console.log("m,q1,pilot_count,mean_oracle_gates,mean_excess_gates,relative_excess,relative_excess_with_pilots");
for (const e of [3,6,9,12,18,24])
  for (const row of study(10**e)) console.log(row);
