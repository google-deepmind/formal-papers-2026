# Unconditional Subexponential Polynomial-Space `#BTN` Contraction and Integer Factoring in Lean 4.36.0

This Lean 4.36.0 package provides a complete, kernel-checked, zero-placeholder proof of OpenAI [378] Theorem D.1 (`p = 2, r = 64`) and unconditional deterministic `2^(O(d / sqrt(log_2 d)))`-time, polynomial-space integer factoring, with an explicit **galactic asymptotic activation threshold** `s0 = 2^(2^22)` and explicit formal constants `cD1 = 50000`, `C_sp = 64`, `k_sp = 6`, `d0Fact = 1024`, `cFact = 350010`, `cSpFact = 16777216`, and `kSpFact = 6`. This formalization is strictly an asymptotic theoretical complexity theorem (not a practical factoring implementation); tightened analytic constants derived on paper (such as the companion manuscript's `Z_(2)` `delta_0 = 1/4` constant `440.35 d / sqrt(log_2 d)` and the `Z_(2)` / `F_8[u]` `116.04` / `70.33` constants) remain paper-side refinements, while Lean formally verifies the unconditional `p = 2, r = 64` theorem with explicit, concrete constants.

The standalone companion Lean 4 repository is publicly maintained at:
[https://github.com/jonashertner/unconditional-subexp-factoring-lean](https://github.com/jonashertner/unconditional-subexp-factoring-lean)

This `formal-papers-2026` work package contains `20,133` lines across `19` Lean `v4.36.0` modules (`3,346` declarations, every file `<= 1,470` lines and max column `<= 100`), all opting into the Lean 4.36.0 module system and compiling under `warningAsError = true`, `weak.linter.flexible = true`, `weak.linter.mathlibStandardSet = true`, `weak.linter.sorryStatement = true`, `weak.linter.structurePropField = true`, and `weak.linter.style.longFile = 1500`.

## Headline Theorems

All headline theorems depend strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, contain zero `sorry`, zero `admit`, zero `native_decide`, zero `set_option`, and zero `PaperLib` megatheorems, and perform zero oracle access (`G.Z`, `Nat.minFac`, `Nat.primeFactors`, or classical divisor witnesses are never invoked by the algorithms):

1. **`Papers.unconditional_subexp_factoring.ThmD1Main.thmD1_contractBTN_exact`** (`ThmD1Main.lean`)
   For every bipartite Boolean Tensor Network `G : BTN` (including arbitrary bipartite multigraphs with parallel edges) and proper 2-coloring `hBip : G.IsProperTwoColoring`:
   `(contractBTN G hBip).val = G.Z`.

2. **`Papers.unconditional_subexp_factoring.ThmD1Main.thmD1_contractBTN_time_space`** (`ThmD1Main.lean`)
   For every bipartite `G : BTN` with `2 <= G.edgeCount`, `G.maxDeg ^ 10 <= G.edgeCount ^ 9`, and `Fintype.card G.V <= (G.edgeCount + 1) ^ 2`:
   - `((contractBTN G hBip).bitOps : Real) <= 2 ^ (cD1 * G.edgeCount / sqrt (Real.logb 2 G.edgeCount))` (`cD1 = 50000`)
   - `(contractBTN G hBip).peakBits <= 64 * (G.edgeCount + 1) ^ 6`

3. **`Papers.unconditional_subexp_factoring.UnconditionalFactoring.unconditional_deterministic_factor_correct`** (`UnconditionalFactoring.lean`)
   For every `d >= 2` and every `d`-bit integer `N` (`2 ^ (d - 1) <= N < 2 ^ d`):
   - If `N` is composite (`∃ p, 1 < p ∧ p < N ∧ p ∣ N`), then `(deterministicFactor d N).val = some p` with `1 < p`, `p < N`, and `p ∣ N`.
   - If `N` is prime (`Nat.Prime N`), then `(deterministicFactor d N).val = none`.

4. **`Papers.unconditional_subexp_factoring.UnconditionalFactoring.unconditional_deterministic_factor_subexp_poly_space`** (`UnconditionalFactoring.lean`)
   For every `d >= 2` and every `d`-bit integer `N` (`2 ^ (d - 1) <= N < 2 ^ d`):
   - `((deterministicFactor d N).bitOps : Real) <= 2 ^ (cFact * d / sqrt (Real.logb 2 d))` (`cFact = 350010`)
   - `(deterministicFactor d N).peakBits <= cSpFact * d ^ kSpFact` (`cSpFact = 16777216`, `kSpFact = 6`)

Additional standalone structural theorems verified in the same package:
- `FourierCarryBTN.fourierCarryFactor_parsimonious` and `FourierCarryBTN.fcOptimal_bounds`: exact parsimonious 2-layer `3 * L * w` (`6.00 d + 4 d^(2/3)`) Fourier-Carry factoring BTN.
- `ChildFactorization.exact_child_factorization_d16`: exact child-network factorization (OpenAI [378] Eq. (D.16)) over `O / (2^(p_t))`.
- `TaperedHermite.taperedHermite_precision_d5`: OpenAI [378] Lemma D.5 tapered Hermite modular precision control.
- `TaperedHermite.residueDropping_lp_lower_bound`: residue-dropping M-matrix breakdown theorem (`B >= (p - 1 - k) / (k * (p - 1))`).
- `PadicOptimum.B_p_finite_lp_lower_bound` and `PadicOptimum.c_padic_unique_global_min`: finite-depth `p`-adic M-matrix LP lower bound and unique global optimality of `p = 5` in the asymptotic `p`-adic Hermite constant.
- `MergedBailey.fixedN_edgeCount_lt_22d`: `< 22 * d` merged-transpose Bailey-FFT factoring BTN edge count bound.

## Cost Model (`MeteredResult`) and Formalization Notes

The algorithms return `MeteredResult alpha := { val : alpha, bitOps : Nat, peakBits : Nat }`, a cost-instrumented functional specification in Lean 4 (not a mechanized Lean-to-Turing-machine compiler). Every computational and memory trust boundary is stated transparently below:

- **Recursive `#BTN` contraction (`contractWeightedBTN` / `contractBTN`, `HermiteRecovery.lean` and `ThmD1Main.lean`):**
  - **DFS stack accounting:** Every active recursive node adds its full live frame `frameBits s = 16 * (s + 1)^5` on top of the maximum child peak (`frameBits s + childPeak`), telescoping across recursion depth `O(log log s)` to `<= 64 * (s + 1)^6`. Parent stack frames are never dropped.
  - **Active-node local and per-mode work:** `localOps = (G1.M + 1)^4 * ringOpBits D.dExt (s^2)` and per-`(t, v, beta)` overhead `64 * ringOpBits D.dExt (s^2)` are coarse-grained upper bounds using `P1 << s^2` headroom to dominate `stripIsolated`, deterministic `CollisionPacking.buildPacketPacking` (method of conditional expectations), unit-only Lagrange interpolation (`lagrangeInterpUnit`), tapered Hermite recovery (`hermiteRecoverQuot`), streaming mode-tuple enumeration, and child network construction.
  - **Leaf enumeration:** Brute-force enumeration over `Fin G.M -> Bool` occurs ONLY when `G.M <= hParam s = s / Nat.sqrt (Nat.log 2 s)` (in the active regime `s >= s0`) or in the constant-size regime `s < s0`. `contractWeightedBTN_time_large` proves that all other 6 invariants of `recGuard` hold inductively at every node for `s >= s0`, preventing any silent fallback to brute force at large `M`.
  - **Extension-ring setup (`chooseUnramData`):** Uses a single `Classical.choose` on `exists_monic_int_irreducible_mod_p 2 he` to fix a degree-`e` defining polynomial `f in Z[X]` irreducible modulo `2`, depending solely on `e = 4 * (lam s + 1)` (never on `G` or `N`). `contractBTN` explicitly charges full deterministic brute-force irreducibility-search time `setupBitOps e = 2^e * 2^(e/2 + 1) * (e + 1)^3` and working space `setupPeakBits e = (e + 1)^2`.
  - **Algebraic representation equivalence:** `hermiteRecoverQuot` is stated via `D.UnramDVR` (`clearedHermiteTerm`, `EShiftedZLoc`, `truncQuot`) and projected via `D.dvrToQuot (P + Kcom)` and `D.divP`; by `truncQuot_map` (`TaperedHermitePoly.lean`) and `dvrToQuot_canonLiftToDVR`, its value is algebraically identical to modular arithmetic modulo `2^(P + Kcom)` with truncation modulo `X^(q t)`. Similarly, `validModeTuples` (`Finset`) is proved equinumerous to the computable streaming DFS enumerator `enumWeightedTuples` (`ModeExpansion.lean`).
  - **Vertex-predicate model:** In `thmD1_contractBTN_time_space`, `G.vertexPred` is an arbitrary Lean predicate on `deg(v)` bits (matching OpenAI [378] Theorem D.1's standard tensor-oracle / local-circuit model). In `UnconditionalFactoring.lean`, `fourierCarryFactorBTN` instantiates `vertexPred` with explicit `O(d^2)`-bit-op arithmetic circuits (`predFCFwd1`, `predFCMerged`) that fit inside the metered per-vertex budget.

- **Deterministic factoring outer loops (`UnconditionalFactoring.lean`):**
  - **Small constant-size regime (`2 <= d < 1024`):** Runs honest sequential trial division `trialDivide` testing `k = 2, ..., N - 1`, charging `(d + 1)^2` bitOps per divisibility test and `4 * (d + 1)` bits of space.
  - **Large regime (`d >= 1024`):** `findSliceLoop` scans bit-length slices `j = 1, ..., d - 2` calling `contractBTN` on `fourierCarryFactorBTN (fcOptimalParams ...) N 0 0`; `binaryPrefixLoop` then executes a `d`-step binary prefix search calling `contractBTN` on `(prefLen = k + 1, prefVal = 2 * acc)`. Every outer-loop iteration explicitly charges `+ (d + 1)^2` bitOps (for parameter setup, positivity comparison, and `2 * acc + 1` update) and holds a live `+ 4 * (d + 1)`-bit caller frame (`res.peakBits + 4 * (d + 1)`) during each `contractBTN` call.

- **Standard axioms only:** Every declaration across all 19 modules depends strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`, verified by `Axioms.lean`, `runLinter.lean`, and `KernelCheck.lean --forbid-new-axioms`.

## Module Architecture (`Papers/unconditional_subexp_factoring/`, 19 Modules, 20,133 LOC)

| File | LOC | Role |
|---|---:|---|
| `BaileyFFT.lean` | 1,065 | Composite-ring `2^nu`-point DFT algebra and cyclic convolution over `Z / (2^m + 1)` |
| `MergedBaileyGraph.lean` | 753 | Bipartite Boolean Tensor Network (`BTN`) abstraction, `BTN.Z`, `edgeCount`, `maxDeg`, `IsProperTwoColoring` |
| `MergedBaileyBTN.lean` | 1,470 | Merged-transpose Bailey-FFT factoring BTN and `< 22 d` / `< 24 d` edge-count bounds |
| `PadicPrimeOptimum.lean` | 1,412 | `p`-adic Hermite M-matrix LP lower bounds (`mPFinite`, `bPFinite`) and unique `p = 5` asymptotic optimality |
| `UnramifiedRing.lean` | 1,416 | Unramified `p`-adic ring stack `Z_(p)`, `O / (p^P)`, `O = Z_(p)[U]/(f)`, `K = Q[U]/(f)`, canonical lifts `canonLift`, unit criteria, and `residueLifts` |
| `CauchyKernel.lean` | 888 | OpenAI [378] Eq. (D.10) Cauchy kernel `WShiftedZLoc`, off-diagonal divisibility, and unit-only Lagrange interpolation over non-domains `O / (p^P)` |
| `TaperedHermitePoly.lean` | 420 | Truncated polynomial inversion mod `X^q` (`truncPoly`, `truncInv`, `truncQuot`) and exact characteristic-0 Hermite CRT identity (`hermite_crt_identity`) |
| `TaperedHermite.lean` | 1,195 | OpenAI [378] Lemma D.5 tapered Hermite precision control (`taperedHermite_precision_d5`), bridge to `PadicOptimum.mPFinite`, and residue-dropping M-matrix breakdown |
| `PacketSeparationCodes.lean` | 657 | Packet separation codes (`m_pkt = 2`, `m_pkt = 4`, asymmetric `p = 3` slot bijectivity, odd-prime chromatic obstruction) |
| `FourierCarryGraph.lean` | 1,371 | Fourier-Carry parameter bundle, 2-stage Bailey DFT, exact linear convolution and carry sequence, and pure 2-layer complete bipartite graph (`FCVertex`, `FCEdge`) |
| `FourierCarryBTN.lean` | 1,326 | Strictly local Fourier-Carry vertex predicates (`predFCFwd1`, `predFCMerged`), exact parsimonious bijection (`fourierCarryFactor_parsimonious`), and unconditional schedules (`fcOptimalParams`, `fcLowDegParams`) |
| `CollisionPacking.lean` | 1,271 | OpenAI [378] Lemma D.3 computable deterministic low-collision packet packing via method of conditional expectations (multigraph-safe) |
| `ModeExpansion.lean` | 1,234 | OpenAI [378] Eqs. (D.12)-(D.16) ultrametric mode expansion, exact truncation mod `2^(p_t)`, computable `enumWeightedTuples`, and Laplace mode-count bound |
| `ChildFactorizationCore.lean` | 1,117 | `WeightedBTN`, `ofBTN`, `stripIsolated`, Cauchy-deformed polynomials (`FPolyField`, `FShiftedDVR`, `FShiftedEvalQuot`), and combinatorial product-mode extraction (`extractCoeff`) |
| `ChildFactorization.lean` | 1,159 | Child network constructor (`buildChildBTN`), size/degree contraction bounds, and exact child factorization theorem (`exact_child_factorization_d16`) |
| `ParamSchedule.lean` | 1,004 | Concrete `p = 2, r = 64` parameter schedule (`lam0 = 2^22`, `@[irreducible] s0 = 2^lam0`, `cD1 = 50000`, `ActiveParamOk`, telescoping exponent bounds) |
| `HermiteRecovery.lean` | 471 | `MeteredResult`, deterministic extension-ring setup (`chooseUnramData`, `interpSet`), and zero-oracle modular tapered Hermite recovery (`hermiteRecoverQuot`) |
| `ThmD1Main.lean` | 1,054 | Recursive metered contraction (`contractWeightedBTN`, `contractBTN`), `thmD1_contractBTN_exact`, and `thmD1_contractBTN_time_space` |
| `UnconditionalFactoring.lean` | 850 | `trialDivide`, `findSliceLoop`, `binaryPrefixLoop`, `prefixSearchFactor`, `deterministicFactor`, `unconditional_deterministic_factor_correct`, and `unconditional_deterministic_factor_subexp_poly_space` |

## Reproducing the Build and Verification

Requires Lean `v4.36.0` (pinned in `lean-toolchain`):

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build
```

Verify exact theorem types and axioms directly in the Lean 4.36.0 kernel:

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean --stdin <<'EOF'
import Papers.unconditional_subexp_factoring.ThmD1Main
import Papers.unconditional_subexp_factoring.UnconditionalFactoring

#check @Papers.unconditional_subexp_factoring.ThmD1Main.thmD1_contractBTN_exact
#check @Papers.unconditional_subexp_factoring.ThmD1Main.thmD1_contractBTN_time_space
#check @Papers.unconditional_subexp_factoring.UnconditionalFactoring.unconditional_deterministic_factor_correct
#check @Papers.unconditional_subexp_factoring.UnconditionalFactoring.unconditional_deterministic_factor_subexp_poly_space

#print axioms Papers.unconditional_subexp_factoring.ThmD1Main.thmD1_contractBTN_exact
#print axioms Papers.unconditional_subexp_factoring.ThmD1Main.thmD1_contractBTN_time_space
#print axioms Papers.unconditional_subexp_factoring.UnconditionalFactoring.unconditional_deterministic_factor_correct
#print axioms Papers.unconditional_subexp_factoring.UnconditionalFactoring.unconditional_deterministic_factor_subexp_poly_space
EOF
```

Expected `#print axioms` output for all four headline theorems:
`[propext, Classical.choice, Quot.sound]`.
