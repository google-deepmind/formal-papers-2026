/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Cusick's Sum-of-Digits
   Inequality Characterizes Base Two", arXiv:2612.12249 (v1), https://arxiv.org/abs/2612.12249.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Sum-of-digits measures: definitions

Definitions from Sections 1, 2 and 4 of arXiv:2612.12249v1 (D. Tarłowski, *Cusick's
Sum-of-Digits Inequality Characterizes Base Two*).

* `digitSum b n`: the base-`b` sum of digits `s_b(n)` (Section 1).
* `Delta b t n`: the increment `Δ_t^{(b)}(n) = s_b(n + t) - s_b(n)` (Section 1).
* `HasDensity`, `dens`: asymptotic density of a set of natural numbers (Section 1).
* `mu b t d`: the mass `μ_t^{(b)}(d) = dens {n : Δ_t^{(b)}(n) = d}` (Eq. (1.1)), and
  `muSet b t S = ∑_{d ∈ S} μ_t^{(b)}(d)`, the measure `μ_t^{(b)}` evaluated on `S ⊆ ℤ`.
* `dirac k`: the mass function of the Dirac measure `δ_k` on `ℤ` (Section 2).
* `IsMedian`, `Med`: medians of a measure on `ℤ` (Section 1).
* `H b t x = μ_t([x, ∞))` and `c b t = H b t 0 = μ_t(ℕ)` (Section 2).
* `TLe b`, `TLt b`: the least shifts `T_≤(b)`, `T_<(b)` (Section 4), valued in `ℕ∞`.
* `MemZInvB b q`: `q ∈ ℤ[1/b] = {a / b ^ j : a ∈ ℤ, j ∈ ℕ}` (proof of Observation 4.2).
* `CusickInequality`, `BaseTwoMedianInequalities`: the base-two inputs Eq. (1.2) and
  Eq. (1.3), which the paper cites from unrefereed preprints; they are used only as explicit
  hypotheses.
-/

public section

namespace Papers.arxiv_2612_12249

/-- Section 1: the base-`b` sum of digits `s_b(n) = ∑ⱼ nⱼ`, where `n = ∑ⱼ nⱼ bʲ` is the
base-`b` expansion of `n`. -/
@[expose] def digitSum (b n : ℕ) : ℕ := (Nat.digits b n).sum

/-- Section 1: the increment `Δ_t^{(b)}(n) = s_b(n + t) - s_b(n)`, as an integer. -/
@[expose] def Delta (b t n : ℕ) : ℤ := (digitSum b (n + t) : ℤ) - digitSum b n

open scoped Classical in
/-- The counting function `|A ∩ {0, …, N - 1}|` of a set `A ⊆ ℕ`. -/
@[expose] noncomputable def countBelow (A : Set ℕ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (· ∈ A)).card

/-- Section 1: the set `A ⊆ ℕ` has asymptotic density `α`, i.e.
`|A ∩ {0, …, N - 1}| / N → α` as `N → ∞`. -/
@[expose] def HasDensity (A : Set ℕ) (α : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ => (countBelow A N : ℝ) / N) Filter.atTop (nhds α)

/-- Section 1: the asymptotic density `dens A = lim_{N → ∞} |A ∩ {0, …, N - 1}| / N`.
This is a junk value when the limit does not exist; every density used below is shown to
exist (`HasDensity`). -/
@[expose] noncomputable def dens (A : Set ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun N : ℕ => (countBelow A N : ℝ) / N)

/-- Eq. (1.1): the mass `μ_t^{(b)}(d) = dens {n ∈ ℕ : Δ_t^{(b)}(n) = d}` of the measure
`μ_t^{(b)}` at `d ∈ ℤ`. -/
@[expose] noncomputable def mu (b t : ℕ) (d : ℤ) : ℝ := dens {n | Delta b t n = d}

/-- The measure `μ_t^{(b)}` of a set `S ⊆ ℤ`, i.e. `μ_t^{(b)}(S) = ∑_{d ∈ S} μ_t^{(b)}(d)`.
The family `μ_t^{(b)}` is summable (`summable_mu`), so the `tsum` is a genuine sum. -/
@[expose] noncomputable def muSet (b t : ℕ) (S : Set ℤ) : ℝ := ∑' d, S.indicator (mu b t) d

/-- Section 2: the mass function of the Dirac measure `δ_k` (unit mass at `k ∈ ℤ`). -/
@[expose] def dirac (k : ℤ) (d : ℤ) : ℝ := if d = k then 1 else 0

/-- Section 1: `m ∈ ℝ` is a median of the measure `μ` on `ℤ` (given by its values on subsets
of `ℤ`) iff `μ((-∞, m]) ≥ 1/2` and `μ([m, ∞)) ≥ 1/2`. -/
@[expose] def IsMedian (μ : Set ℤ → ℝ) (m : ℝ) : Prop :=
  1 / 2 ≤ μ {d | (d : ℝ) ≤ m} ∧ 1 / 2 ≤ μ {d | m ≤ (d : ℝ)}

/-- Section 1: the set `Med(μ)` of medians of a measure `μ` on `ℤ`. -/
@[expose] def Med (μ : Set ℤ → ℝ) : Set ℝ := {m | IsMedian μ m}

/-- Section 2: the tail `H_t(x) = μ_t([x, ∞))` of `μ_t = μ_t^{(b)}`. -/
@[expose] noncomputable def H (b t : ℕ) (x : ℤ) : ℝ := muSet b t (Set.Ici x)

/-- Section 2: `c_t^{(b)} = H_t(0) = μ_t^{(b)}(ℕ)`. -/
@[expose] noncomputable def c (b t : ℕ) : ℝ := H b t 0

/-- Section 4: `T_≤(b) = min {t ≥ 1 : c_t^{(b)} ≤ 1/2}`, with `min ∅ = ∞` (here `⊤ : ℕ∞`). -/
@[expose] noncomputable def TLe (b : ℕ) : ℕ∞ :=
  sInf ((fun t : ℕ => (t : ℕ∞)) '' {t | 1 ≤ t ∧ c b t ≤ 1 / 2})

/-- Section 4: `T_<(b) = min {t ≥ 1 : c_t^{(b)} < 1/2}`, with `min ∅ = ∞` (here `⊤ : ℕ∞`). -/
@[expose] noncomputable def TLt (b : ℕ) : ℕ∞ :=
  sInf ((fun t : ℕ => (t : ℕ∞)) '' {t | 1 ≤ t ∧ c b t < 1 / 2})

/-- Proof of Observation 4.2: `q ∈ ℤ[1/b] = {a / b ^ j : a ∈ ℤ, j ∈ ℕ}`. -/
@[expose] def MemZInvB (b : ℕ) (q : ℝ) : Prop := ∃ a : ℤ, ∃ j : ℕ, q = a / (b : ℝ) ^ j

/-- Eq. (1.2), Cusick's inequality: `μ_t^{(2)}(ℕ) > 1/2` for every `t ∈ ℕ⁺` (here
`ℕ = {d ∈ ℤ : 0 ≤ d}`). The paper cites its proof from the arXiv preprints of Cheng and
Tarłowski, so it is used only as an explicit hypothesis. -/
@[expose] def CusickInequality : Prop :=
  ∀ t : ℕ, 1 ≤ t → 1 / 2 < muSet 2 t {d | 0 ≤ d}

/-- Eq. (1.3): `μ_t^{(2)}(ℕ) > 1/2` and `μ_t^{(2)}(-ℕ) ≥ 1/2` for every `t ∈ ℕ⁺` (here
`-ℕ = {d ∈ ℤ : d ≤ 0}`). The paper cites it from arXiv preprints, so it is used only as an
explicit hypothesis. -/
@[expose] def BaseTwoMedianInequalities : Prop :=
  ∀ t : ℕ, 1 ≤ t → 1 / 2 < muSet 2 t {d | 0 ≤ d} ∧ 1 / 2 ≤ muSet 2 t {d | d ≤ 0}

end Papers.arxiv_2612_12249
