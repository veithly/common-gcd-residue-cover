# common-gcd-residue-cover

Dependency-free CommonJS for exact maximum coverage by congruence classes in a uniform complete period. Works for three or more distinct moduli with a common gcd and pairwise coprime normalized moduli; also accepts two under the same interface. The solver returns a compact constructive witness and does not scan the full period. This is a library, not a CLI; it performs no file, network, or subprocess operations.

```js
const { maxCommonGcdCoverage, expandWitness } = require('common-gcd-residue-cover');
const result = maxCommonGcdCoverage([4, 6, 10], [1, 2, 3]);
// result.covered === 44n out of result.M === 60n.
const phases = expandWitness(result);
// One optimum is 0 mod 4, 1 and 3 mod 6, and 0, 2, 4 mod 10.
```

## Inputs and witness

`maxCommonGcdCoverage(moduli, budgets, options?)` takes matching nonempty arrays, with at least two distinct positive moduli and nonnegative budgets. Inputs are BigInt or safe integer Number. If the moduli are `a_i = g*A_i`, with `g` their gcd, the `A_i` must be pairwise coprime; one may be 1. Equal moduli should be merged before solving. `period` may be a positive multiple of the least period `M = g*product(A_i)`; the default is `M`. Counts returned in `covered` and `coveredInLeastPeriod` are BigInt.

`mode: 'atMost'` (default) limits each phase count to its budget. `mode: 'exact'` returns a witness with every requested count. `distinct: true` (default) requires distinct phases at each individual modulus; an infeasible exact distinct quota throws. Set `distinct: false` to allow repetitions for exact quotas. Repetition does not add coverage; across different moduli, overlapping classes are allowed.

Each `compact` record gives a modulus, the number of levels in each gcd class, a cyclic start and count for whole gcd classes, and an optional partial class with its number of selected phases. A gcd class `j` and selected count `n` stand for residues `j + g*p` with `0 <= p < n`. `expandWitness(result, maxOutput?)` returns the actual `[modulus, residue]` BigInt pairs and rejects expansion beyond 100,000 pairs by default. It can expand exact repeated quotas. Use the compact result for much larger cases.

## Formula for three moduli

Put `P=A*B*C`. Split each effective distinct count into a full gcd-class quota and a remainder `r`, `s`, or `t`; let `F` be the sum of the full quotas. If `F >= g`, the maximum in the least period is `g*P`. Otherwise put `m=g-F`:

| Free gcd classes | Maximum in one least period |
|---|---|
| `m=1` | `F*P + P - (A-r)*(B-s)*(C-t)` |
| `m=2` | `F*P + r*B*C + s*A*C + t*A*B - min(r*s*C, r*t*B, s*t*A)` |
| `m>=3` | `F*P + r*B*C + s*A*C + t*A*B` |

Each gcd class is a full Cartesian grid of the normalized capacities by the Chinese remainder theorem. Holding the other axes fixed, the objective is linear in one axis: its levels can be packed into full classes and one partial without losing optimality. Full classes can be assigned disjointly until coverage is complete. For the partials, put each in its own free class if possible; with three positive remainders and only two free classes, pair the two smallest normalized fractions. This formula is for a **uniform complete period**, not for weighted or truncated residual sets.

## More than three

If positive partials cannot all be separated, the general case uses exact set-partition dynamic programming on the positive remainders. Assigning subset `S` to one free class leaves the product of its remaining axis capacities uncovered. Distinct groups have additive uncovered counts. Let `p` be the number of positive remainders and `h` the lesser of `p` and the number of free classes. In the nontrivial partition case the time bound is O(h*3^p) candidate splits, with O(h*2^p) stored values, apart from BigInt operation sizes. Direct cases do not enter the dynamic program. `maxPartitionWork` defaults to 5,000,000 and bounds `h*3^p`; the implementation also limits bit-mask width. An exceeded limit throws `RangeError`, never an approximate optimum.

The included `node:test` suite checks explicit witnesses, pure literal subset unions, unrestricted class allocations, exact quotas, resource guards, the general partition recurrence, and very large BigInt periods. It requires only standard Node facilities.

MIT licensed.
