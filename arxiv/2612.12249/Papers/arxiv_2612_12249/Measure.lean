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
public import Papers.arxiv_2612_12249.Recurrence
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
import Papers.arxiv_2612_12249.Digits
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The measures `μ_t` and their tails `H_t`

Section 1 and Section 2 of arXiv:2612.12249v1.

* `summable_mu`, `tsum_mu`: each `μ_t^{(b)}` is a probability measure on `ℤ` (Section 1).
* `rec_induction`, `eq_of_rec`: induction along the recursion `t ↦ tb + r₀` of Eq. (2.2).
* `hasDensity_H`: `H_t(x) = dens {n : Δ_t(n) ≥ x}` (Section 2).
* `H_rec`: Eq. (2.3); `H_zero`: `H_0(x) = 𝟙_{x ≤ 0}`.
* `muSet_mono`, `muSet_add_compl`: monotonicity and complements for `μ_t(S)`.
-/

public section

namespace Papers.arxiv_2612_12249

open Finset

variable {b : ℕ}

/-! ### Summability and total mass -/

/-- The level sets `{n : Δ_t(n) = d}` are pairwise disjoint. -/
theorem pairwiseDisjoint_levelSet (s : Finset ℤ) (t : ℕ) :
    (s : Set ℤ).PairwiseDisjoint fun d => {n | Delta b t n = d} := by
  intro i _ j _ hij
  exact Set.disjoint_left.mpr fun n hi hj => hij ((Eq.symm hi).trans hj)

/-- Finite partial sums of `μ_t` are at most `1`. -/
theorem sum_mu_le_one (hb : 2 ≤ b) (t : ℕ) (s : Finset ℤ) : ∑ d ∈ s, mu b t d ≤ 1 :=
  (hasDensity_biUnion s (fun d => {n | Delta b t n = d}) (mu b t)
    (pairwiseDisjoint_levelSet s t) fun d _ => hasDensity_mu hb t d).le_one

/-- The masses `μ_t(d)`, `d ∈ ℤ`, are summable. -/
theorem summable_mu (hb : 2 ≤ b) (t : ℕ) : Summable (mu b t) :=
  summable_of_sum_le (fun d => mu_nonneg hb t d) (sum_mu_le_one hb t)

/-- Shifting the index preserves summability. -/
theorem summable_comp_add {f : ℤ → ℝ} (hf : Summable f) (k : ℤ) :
    Summable fun d => f (d + k) :=
  (Equiv.addRight k).summable_iff.mpr hf

/-- Shifting the index preserves the sum. -/
theorem tsum_comp_add (f : ℤ → ℝ) (k : ℤ) : ∑' d, f (d + k) = ∑' d, f d :=
  (Equiv.addRight k).tsum_eq f

/-- Eq. (2.2), written with the shifts `d + (-r₀)` and `d + (b - r₀)`. -/
theorem mu_rec_add (hb : 2 ≤ b) (t : ℕ) {r : ℕ} (hr : r < b) (d : ℤ) :
    mu b (t * b + r) d =
      ((b : ℝ) - r) / b * mu b t (d + -r) + r / b * mu b (t + 1) (d + (b - r)) := by
  rw [mu_rec hb t hr d, ← sub_eq_add_neg, ← add_sub_assoc]

/-- Summing Eq. (2.2) over `d ∈ ℤ`. -/
theorem tsum_mu_rec (hb : 2 ≤ b) (t : ℕ) {r : ℕ} (hr : r < b) :
    ∑' d, mu b (t * b + r) d =
      ((b : ℝ) - r) / b * ∑' d, mu b t d + r / b * ∑' d, mu b (t + 1) d := by
  have h₁ := (summable_comp_add (summable_mu hb t) (-r)).mul_left (((b : ℝ) - r) / b)
  have h₂ := (summable_comp_add (summable_mu hb (t + 1)) ((b : ℤ) - r)).mul_left
    ((r : ℝ) / b)
  rw [tsum_congr (mu_rec_add hb t hr), h₁.tsum_add h₂, tsum_mul_left, tsum_mul_left,
    tsum_comp_add, tsum_comp_add]

/-- Induction along the recursion of Eq. (2.2): a property of `t ∈ ℕ` that holds for
`t = 0, 1`, passes from `t` to `tb`, and from `t, t + 1` to `tb + r₀` (`0 < r₀ < b`), holds
for every `t`. -/
theorem rec_induction (hb : 2 ≤ b) {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (hz : ∀ t, P t → P (t * b))
    (hs : ∀ t r, 0 < r → r < b → P t → P (t + 1) → P (t * b + r)) (t : ℕ) : P t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  rcases Nat.lt_or_ge t 2 with ht | ht
  · rcases t with _ | _ | t
    · exact h0
    · exact h1
    · omega
  have hq : t / b < t := Nat.div_lt_self (by omega) (by omega)
  have e := (Nat.div_add_mod' t b).symm
  rw [e]
  by_cases hr : t % b = 0
  · rw [hr, Nat.add_zero]
    exact hz _ (ih _ hq)
  · exact hs _ _ (Nat.pos_of_ne_zero hr) (Nat.mod_lt _ (by omega)) (ih _ hq)
      (ih _ (div_add_one_lt hb ht hr))

/-- The fixed point of the step `F₁ = (b - 1)/b · v + 1/b · F₁` is `F₁ = v`. -/
theorem eq_of_eq_rec_one (hb : 2 ≤ b) {u v : ℝ}
    (h : u = ((b : ℝ) - 1) / b * v + 1 / b * u) : u = v := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have e : (u - v) * ((b : ℝ) - 1) = 0 := by
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.mp e with e | e
  · linarith
  · linarith

/-- A sequence obeying the linear recursion of Eq. (2.2) is constant once `F_0 = v`. -/
theorem eq_of_rec (hb : 2 ≤ b) {F : ℕ → ℝ} {v : ℝ} (h0 : F 0 = v)
    (hF : ∀ t r, r < b → F (t * b + r) = ((b : ℝ) - r) / b * F t + r / b * F (t + 1))
    (t : ℕ) : F t = v := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine rec_induction (P := fun t => F t = v) hb h0 ?_ (fun t ht => ?_)
    (fun t r _ hr h₁ h₂ => ?_) t
  · have h := hF 0 1 (by omega)
    rw [Nat.zero_mul, Nat.zero_add, h0, Nat.cast_one] at h
    exact eq_of_eq_rec_one hb h
  · have h := hF t 0 (by omega)
    rw [Nat.add_zero, Nat.cast_zero, sub_zero, div_self hb0, one_mul, zero_div, zero_mul,
      add_zero] at h
    rw [h, ht]
  · rw [hF t r hr, h₁, h₂, ← add_mul, ← add_div, sub_add_cancel, div_self hb0, one_mul]

/-- `μ_0 = δ_0` has total mass `1`. -/
theorem tsum_mu_zero (hb : 2 ≤ b) : ∑' d, mu b 0 d = 1 := by
  rw [mu_zero hb]
  exact tsum_ite_eq (0 : ℤ) (fun _ => (1 : ℝ))

/-- Section 1: `μ_t^{(b)}` is a probability measure on `ℤ`, i.e. `∑_{d ∈ ℤ} μ_t(d) = 1`. -/
theorem tsum_mu (hb : 2 ≤ b) (t : ℕ) : ∑' d, mu b t d = 1 :=
  eq_of_rec hb (F := fun t => ∑' d, mu b t d) (tsum_mu_zero hb)
    (fun t _ hr => tsum_mu_rec hb t hr) t

/-! ### Measures of sets -/

/-- `S ↦ μ_t(S)` is monotone. -/
theorem muSet_mono (hb : 2 ≤ b) (t : ℕ) {S T : Set ℤ} (h : S ⊆ T) :
    muSet b t S ≤ muSet b t T :=
  Summable.tsum_le_tsum
    (fun d => Set.indicator_le_indicator_apply_of_subset h (mu_nonneg hb t d))
    ((summable_mu hb t).indicator S) ((summable_mu hb t).indicator T)

/-- `μ_t(S) + μ_t(ℤ \ S) = 1`. -/
theorem muSet_add_compl (hb : 2 ≤ b) (t : ℕ) (S : Set ℤ) :
    muSet b t S + muSet b t Sᶜ = 1 := by
  rw [muSet, muSet, ← ((summable_mu hb t).indicator S).tsum_add
    ((summable_mu hb t).indicator Sᶜ), ← tsum_mu hb t]
  exact tsum_congr fun d => congrFun (Set.indicator_self_add_compl S (mu b t)) d

/-- `μ_t(S) = 0` if `S` lies above `s_b(t)`. -/
theorem muSet_eq_zero (hb : 2 ≤ b) (t : ℕ) {S : Set ℤ}
    (hS : ∀ d ∈ S, (digitSum b t : ℤ) < d) : muSet b t S = 0 := by
  rw [muSet]
  refine (tsum_congr fun d => ?_).trans tsum_zero
  rw [Set.indicator_apply_eq_zero]
  exact fun hd => mu_eq_zero_of_lt hb (hS d hd)

/-! ### The tails `H_t` -/

/-- `H_t(x) = ∑_{d = x}^{s_b(t)} μ_t(d)`, since `μ_t` vanishes above `s_b(t)`. -/
theorem H_eq_sum (hb : 2 ≤ b) (t : ℕ) (x : ℤ) :
    H b t x = ∑ d ∈ Icc x (digitSum b t : ℤ), mu b t d := by
  rw [H, muSet, tsum_eq_sum (s := Icc x (digitSum b t : ℤ))]
  · refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd₁, -⟩ := mem_Icc.mp hd
    exact Set.indicator_of_mem (Set.mem_Ici.mpr hd₁) _
  · intro d hd
    rw [mem_Icc, not_and_or, not_le, not_le] at hd
    rw [Set.indicator_apply_eq_zero]
    intro hx
    rcases hd with hd | hd
    · exact absurd (Set.mem_Ici.mp hx) (not_le.mpr hd)
    · exact mu_eq_zero_of_lt hb hd

/-- Section 2: `{n : Δ_t(n) ≥ x} = ⋃_{k = x}^{s_b(t)} {n : Δ_t(n) = k}`. -/
theorem setOf_le_Delta (hb : 2 ≤ b) (t : ℕ) (x : ℤ) :
    {n | x ≤ Delta b t n} = ⋃ d ∈ Icc x (digitSum b t : ℤ), {n | Delta b t n = d} := by
  ext n
  rw [Set.mem_iUnion₂]
  constructor
  · intro h
    exact ⟨Delta b t n, mem_Icc.mpr ⟨h, Delta_le_digitSum hb t n⟩, rfl⟩
  · rintro ⟨d, hd, hn⟩
    obtain ⟨hd₁, -⟩ := mem_Icc.mp hd
    exact le_of_le_of_eq hd₁ (Eq.symm hn)

/-- Section 2: `H_t(x) = dens {n ∈ ℕ : Δ_t(n) ≥ x}`. -/
theorem hasDensity_H (hb : 2 ≤ b) (t : ℕ) (x : ℤ) :
    HasDensity {n | x ≤ Delta b t n} (H b t x) := by
  rw [setOf_le_Delta hb, H_eq_sum hb]
  exact hasDensity_biUnion _ _ _ (pairwiseDisjoint_levelSet _ t)
    fun d _ => hasDensity_mu hb t d

/-- Eq. (2.3): for `t ∈ ℕ`, `0 ≤ r₀ < b` and `x ∈ ℤ`,
`H_{tb + r₀}(x) = (b - r₀)/b · H_t(x - r₀) + r₀/b · H_{t+1}(x + b - r₀)`. -/
theorem H_rec (hb : 2 ≤ b) (t : ℕ) {r : ℕ} (hr : r < b) (x : ℤ) :
    H b (t * b + r) x =
      ((b : ℝ) - r) / b * H b t (x - r) + r / b * H b (t + 1) (x + b - r) := by
  have h₁ : {u | x ≤ (r : ℤ) + Delta b t u} = {u | x - r ≤ Delta b t u} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    omega
  have h₂ : {u | x ≤ (r : ℤ) - b + Delta b (t + 1) u} =
      {u | x + b - r ≤ Delta b (t + 1) u} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    omega
  have h := hasDensity_rec hb hr (x ≤ ·) (h₁ ▸ hasDensity_H hb t (x - r))
    (h₂ ▸ hasDensity_H hb (t + 1) (x + b - r))
  exact (hasDensity_H hb (t * b + r) x).unique h

/-- Section 2: `H_0(x) = 𝟙_{x ≤ 0}`, by `μ_0 = δ_0`. -/
theorem H_zero (hb : 2 ≤ b) (x : ℤ) : H b 0 x = if x ≤ 0 then 1 else 0 := by
  have h := hasDensity_H hb 0 x
  split_ifs with hx
  · have e : {n | x ≤ Delta b 0 n} = Set.univ := by
      ext n
      simp [hx]
    rw [e] at h
    exact h.unique hasDensity_univ
  · have e : {n | x ≤ Delta b 0 n} = ∅ := by
      ext n
      simp [hx]
    rw [e] at h
    exact h.unique hasDensity_empty

/-- `H_t(x) = 0` for `x > s_b(t)`. -/
theorem H_eq_zero_of_lt (hb : 2 ≤ b) {t : ℕ} {x : ℤ} (hx : (digitSum b t : ℤ) < x) :
    H b t x = 0 :=
  muSet_eq_zero hb t fun _ hd => lt_of_lt_of_le hx (Set.mem_Ici.mp hd)

/-- `μ_{bt} = μ_t` for the tails: `H_{bt} = H_t`. -/
theorem H_mul_base (hb : 2 ≤ b) (t : ℕ) (x : ℤ) : H b (b * t) x = H b t x := by
  rw [H, H, muSet, muSet, mu_mul_base hb]

/-- `H_t(x) = μ_t(d) + H_t(x + 1)`, i.e. `μ_t(x) = H_t(x) - H_t(x + 1)`. -/
theorem mu_eq_H_sub (hb : 2 ≤ b) (t : ℕ) (x : ℤ) : mu b t x = H b t x - H b t (x + 1) := by
  have e : {n | x ≤ Delta b t n} = {n | Delta b t n = x} ∪ {n | x + 1 ≤ Delta b t n} := by
    ext n
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    omega
  have hd : Disjoint {n | Delta b t n = x} {n | x + 1 ≤ Delta b t n} :=
    Set.disjoint_left.mpr fun n h₁ h₂ => by
      simp only [Set.mem_ofPred_eq] at h₁ h₂
      omega
  have h := (hasDensity_mu hb t x).union hd (hasDensity_H hb t (x + 1))
  rw [← e] at h
  rw [(hasDensity_H hb t x).unique h]
  ring

end Papers.arxiv_2612_12249
