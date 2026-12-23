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
public import Papers.arxiv_2612_12249.Density
import Papers.arxiv_2612_12249.Digits
import Mathlib.Order.Interval.Finset.Nat

/-!
# The linear recursion for `μ_t`

Section 2 of arXiv:2612.12249v1. We show that every level set `{n : Δ_t(n) = d}` has an
asymptotic density (so that `μ_t(d)` is a genuine limit, as stated in Section 1), and prove

* `mu_zero`: `μ_0 = δ_0`;
* `mu_rec`: the recursion Eq. (2.2),
  `μ_{tb + r₀}(d) = (b - r₀)/b · μ_t(d - r₀) + r₀/b · μ_{t+1}(d + b - r₀)`;
* `mu_mul_base`: `μ_{bt} = μ_t` (Section 1, "taking `r₀ = 0`").

The key input is the digit decomposition `Delta_mul_add_of_lt`/`Delta_mul_add_of_le` together
with the residue-class lemma `hasDensity_resSet`. The recursion is stated at the level of
densities in `hasDensity_rec`, which is reused for the tails `H_t` in Eq. (2.3).
-/

public section

namespace Papers.arxiv_2612_12249

open Finset

variable {b : ℕ}

/-- `s_b(1) = 1`. -/
theorem digitSum_one (hb : 2 ≤ b) : digitSum b 1 = 1 := by
  rw [digitSum_eq_mod_add hb, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega),
    digitSum_zero]

/-- The digit decomposition behind Eq. (2.2), for an arbitrary property `P` of the
increment: `n = b u + i` with `i < b - r` gives `Δ_{tb+r}(n) = r + Δ_t(u)`, and
`b - r ≤ i < b` gives `Δ_{tb+r}(n) = r - b + Δ_{t+1}(u)`. -/
theorem setOf_Delta_eq (hb : 2 ≤ b) {r : ℕ} (hr : r < b) (t : ℕ) (P : ℤ → Prop) :
    {n | P (Delta b (t * b + r) n)} =
      resSet b (range (b - r)) {u | P ((r : ℤ) + Delta b t u)} ∪
      resSet b (Ico (b - r) b) {u | P ((r : ℤ) - b + Delta b (t + 1) u)} := by
  ext n
  have hn := Nat.div_add_mod n b
  have hlt := Nat.mod_lt n (by omega : 0 < b)
  simp only [Set.mem_ofPred_eq, Set.mem_union, mem_resSet, Finset.mem_range, Finset.mem_Ico]
  by_cases h : n % b + r < b
  · have e := Delta_mul_add_of_lt (t := t) (u := n / b) hb hlt h
    rw [hn] at e
    rw [e]
    constructor
    · intro hP
      exact Or.inl ⟨by omega, hP⟩
    · rintro (⟨_, hP⟩ | ⟨⟨h1, _⟩, _⟩)
      · exact hP
      · omega
  · have e := Delta_mul_add_of_le (t := t) (u := n / b) hb hlt hr (by omega)
    rw [hn] at e
    rw [e]
    constructor
    · intro hP
      exact Or.inr ⟨⟨by omega, hlt⟩, hP⟩
    · rintro (⟨h1, _⟩ | ⟨_, hP⟩)
      · omega
      · exact hP

/-- Eq. (2.2) at the level of densities, for an arbitrary property `P` of the increment. -/
theorem hasDensity_rec (hb : 2 ≤ b) {r : ℕ} (hr : r < b) {t : ℕ} (P : ℤ → Prop) {α β : ℝ}
    (h₁ : HasDensity {u | P ((r : ℤ) + Delta b t u)} α)
    (h₂ : HasDensity {u | P ((r : ℤ) - b + Delta b (t + 1) u)} β) :
    HasDensity {n | P (Delta b (t * b + r) n)} (((b : ℝ) - r) / b * α + r / b * β) := by
  have hb0 : 0 < b := by omega
  rw [setOf_Delta_eq hb hr t P]
  have hd : Disjoint (range (b - r)) (Ico (b - r) b) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_range] at h1
    rw [Finset.mem_Ico] at h2
    omega
  have hI₁ : range (b - r) ⊆ range b := Finset.range_subset_range.mpr (Nat.sub_le b r)
  have hI₂ : Ico (b - r) b ⊆ range b := fun x hx => by
    rw [Finset.mem_Ico] at hx
    rw [Finset.mem_range]
    omega
  have h := (hasDensity_resSet hb0 hI₁ h₁).union (disjoint_resSet _ _ hd)
    (hasDensity_resSet hb0 hI₂ h₂)
  rw [Finset.card_range, Nat.card_Ico, Nat.sub_sub_self hr.le, Nat.cast_sub hr.le] at h
  convert h using 1
  ring

/-- The case `r₀ = 0` of `hasDensity_rec`, which needs no information about `Δ_{t+1}`. -/
theorem hasDensity_rec_zero (hb : 2 ≤ b) {t : ℕ} (P : ℤ → Prop) {α : ℝ}
    (h : HasDensity {u | P (Delta b t u)} α) : HasDensity {n | P (Delta b (t * b) n)} α := by
  have hb0 : 0 < b := by omega
  have e := setOf_Delta_eq hb hb0 t P
  rw [Nat.sub_zero, Finset.Ico_self, resSet_empty, Set.union_empty, Nat.add_zero] at e
  have h' : {u | P (((0 : ℕ) : ℤ) + Delta b t u)} = {u | P (Delta b t u)} := by
    ext u
    simp
  rw [e, h']
  have h'' := hasDensity_resSet hb0 (subset_refl (range b)) h
  rw [Finset.card_range, mul_div_right_comm, div_self (by positivity), one_mul] at h''
  exact h''

/-- A level set above `s_b(t)` is empty, since `Δ_t(n) ≤ s_b(t)`. -/
theorem setOf_Delta_eq_empty (hb : 2 ≤ b) {t : ℕ} {d : ℤ} (hd : (digitSum b t : ℤ) < d) :
    {n | Delta b t n = d} = ∅ := by
  ext n
  have := Delta_le_digitSum hb t n
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  omega

/-- The level sets of `Δ_0 = 0` have densities. -/
theorem exists_hasDensity_zero (d : ℤ) : ∃ α, HasDensity {n | Delta b 0 n = d} α := by
  by_cases hd : d = 0
  · refine ⟨1, ?_⟩
    have e : {n | Delta b 0 n = d} = Set.univ := by
      ext n
      simp [hd]
    rw [e]
    exact hasDensity_univ
  · refine ⟨0, ?_⟩
    have e : {n | Delta b 0 n = d} = ∅ := by
      ext n
      simp [Ne.symm hd]
    rw [e]
    exact hasDensity_empty

/-- The level set `{Δ_1 = d}` has a density if `{Δ_1 = d + b - 1}` has one. -/
theorem exists_hasDensity_one_step (hb : 2 ≤ b) (d : ℤ)
    (h : ∃ α, HasDensity {n | Delta b 1 n = d + b - 1} α) :
    ∃ α, HasDensity {n | Delta b 1 n = d} α := by
  obtain ⟨β, hβ⟩ := h
  obtain ⟨α, hα⟩ := exists_hasDensity_zero (b := b) (d - 1)
  have h₁ : {u | ((1 : ℕ) : ℤ) + Delta b 0 u = d} = {u | Delta b 0 u = d - 1} := by
    ext u
    simp only [Set.mem_ofPred_eq, Nat.cast_one]
    omega
  have h₂ : {u | ((1 : ℕ) : ℤ) - b + Delta b (0 + 1) u = d} =
      {n | Delta b 1 n = d + b - 1} := by
    ext u
    simp only [Set.mem_ofPred_eq, Nat.cast_one, Nat.zero_add]
    omega
  have h := hasDensity_rec hb (r := 1) (t := 0) (by omega) (· = d) (h₁ ▸ hα) (h₂ ▸ hβ)
  rw [Nat.zero_mul, Nat.zero_add] at h
  exact ⟨_, h⟩

/-- Every level set `{Δ_1 = d}` has a density (induction on `1 - d`). -/
theorem exists_hasDensity_one (hb : 2 ≤ b) :
    ∀ k : ℕ, ∀ d : ℤ, 1 - d ≤ k → ∃ α, HasDensity {n | Delta b 1 n = d} α := by
  intro k
  induction k with
  | zero =>
    intro d _
    refine exists_hasDensity_one_step hb d ⟨0, ?_⟩
    rw [setOf_Delta_eq_empty hb (by rw [digitSum_one hb]; omega)]
    exact hasDensity_empty
  | succ k ih =>
    intro d hd
    refine exists_hasDensity_one_step hb d ?_
    by_cases h : 1 < d + b - 1
    · refine ⟨0, ?_⟩
      rw [setOf_Delta_eq_empty hb (by rw [digitSum_one hb]; omega)]
      exact hasDensity_empty
    · exact ih _ (by omega)

/-- The step `t = q b + r ↦ (q, q + 1)` of the recursion decreases `t` once `t ≥ 2`. -/
theorem div_add_one_lt (hb : 2 ≤ b) {t : ℕ} (ht : 2 ≤ t) (hr : t % b ≠ 0) : t / b + 1 < t := by
  have h1 := Nat.div_add_mod t b
  have h2 : t / b * 2 ≤ t / b * b := Nat.mul_le_mul_left _ hb
  have h3 : b * (t / b) = t / b * b := Nat.mul_comm _ _
  omega

/-- Section 1: every level set `{n : Δ_t(n) = d}` has an asymptotic density. -/
theorem exists_hasDensity (hb : 2 ≤ b) (t : ℕ) (d : ℤ) :
    ∃ α, HasDensity {n | Delta b t n = d} α := by
  induction t using Nat.strong_induction_on generalizing d with
  | _ t ih =>
  rcases Nat.lt_or_ge t 2 with ht | ht
  · rcases t with _ | _ | t
    · exact exists_hasDensity_zero d
    · exact exists_hasDensity_one hb (1 - d).toNat d (Int.self_le_toNat _)
    · omega
  have hq : t / b < t := Nat.div_lt_self (by omega) (by omega)
  have e := (Nat.div_add_mod' t b).symm
  rw [e]
  by_cases hr : t % b = 0
  · rw [hr, Nat.add_zero]
    obtain ⟨α, hα⟩ := ih (t / b) hq d
    exact ⟨α, hasDensity_rec_zero hb (· = d) hα⟩
  · obtain ⟨α, hα⟩ := ih (t / b) hq (d - (t % b : ℕ))
    obtain ⟨β, hβ⟩ := ih (t / b + 1) (div_add_one_lt hb ht hr) (d - (t % b : ℕ) + b)
    have h₁ : {u | ((t % b : ℕ) : ℤ) + Delta b (t / b) u = d} =
        {u | Delta b (t / b) u = d - (t % b : ℕ)} := by
      ext u
      simp only [Set.mem_ofPred_eq]
      omega
    have h₂ : {u | ((t % b : ℕ) : ℤ) - b + Delta b (t / b + 1) u = d} =
        {u | Delta b (t / b + 1) u = d - (t % b : ℕ) + b} := by
      ext u
      simp only [Set.mem_ofPred_eq]
      omega
    exact ⟨_, hasDensity_rec hb (Nat.mod_lt t (by omega)) (· = d) (h₁ ▸ hα) (h₂ ▸ hβ)⟩

/-- Eq. (1.1): `μ_t(d)` is the asymptotic density of `{n : Δ_t(n) = d}` (the limit exists). -/
theorem hasDensity_mu (hb : 2 ≤ b) (t : ℕ) (d : ℤ) :
    HasDensity {n | Delta b t n = d} (mu b t d) := by
  obtain ⟨α, hα⟩ := exists_hasDensity hb t d
  rw [mu]
  exact hα.hasDensity_dens

/-- `μ_t(d) ≥ 0`. -/
theorem mu_nonneg (hb : 2 ≤ b) (t : ℕ) (d : ℤ) : 0 ≤ mu b t d :=
  (hasDensity_mu hb t d).nonneg

/-- `μ_t(d) = 0` for `d > s_b(t)`, since `Δ_t ≤ s_b(t)`. -/
theorem mu_eq_zero_of_lt (hb : 2 ≤ b) {t : ℕ} {d : ℤ} (hd : (digitSum b t : ℤ) < d) :
    mu b t d = 0 := by
  have h := hasDensity_mu hb t d
  rw [setOf_Delta_eq_empty hb hd] at h
  exact h.unique hasDensity_empty

/-- Section 2: `μ_0 = δ_0`. -/
theorem mu_zero (hb : 2 ≤ b) : mu b 0 = dirac 0 := by
  funext d
  have h := hasDensity_mu hb 0 d
  rw [dirac]
  split_ifs with hd
  · have e : {n | Delta b 0 n = d} = Set.univ := by
      ext n
      simp [hd]
    rw [e] at h
    exact h.unique hasDensity_univ
  · have e : {n | Delta b 0 n = d} = ∅ := by
      ext n
      simp [Ne.symm hd]
    rw [e] at h
    exact h.unique hasDensity_empty

/-- Eq. (2.2): for `t ∈ ℕ`, `0 ≤ r₀ < b` and `d ∈ ℤ`,
`μ_{tb + r₀}(d) = (b - r₀)/b · μ_t(d - r₀) + r₀/b · μ_{t+1}(d + b - r₀)`. -/
theorem mu_rec (hb : 2 ≤ b) (t : ℕ) {r : ℕ} (hr : r < b) (d : ℤ) :
    mu b (t * b + r) d =
      ((b : ℝ) - r) / b * mu b t (d - r) + r / b * mu b (t + 1) (d + b - r) := by
  have h₁ : {u | (r : ℤ) + Delta b t u = d} = {u | Delta b t u = d - r} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    omega
  have h₂ : {u | (r : ℤ) - b + Delta b (t + 1) u = d} = {u | Delta b (t + 1) u = d + b - r} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    omega
  have h := hasDensity_rec hb hr (· = d) (h₁ ▸ hasDensity_mu hb t (d - r))
    (h₂ ▸ hasDensity_mu hb (t + 1) (d + b - r))
  exact (hasDensity_mu hb (t * b + r) d).unique h

/-- Section 1 ("taking `r₀ = 0` gives `μ_{bt} = μ_t`"): `μ_{bt} = μ_t`. -/
theorem mu_mul_base (hb : 2 ≤ b) (t : ℕ) : mu b (b * t) = mu b t := by
  funext d
  have h := mu_rec hb t (r := 0) (by omega) d
  rw [Nat.add_zero, Nat.mul_comm] at h
  rw [h]
  simp only [Nat.cast_zero, sub_zero, zero_div, zero_mul, add_zero]
  rw [div_self (by positivity), one_mul]

end Papers.arxiv_2612_12249
