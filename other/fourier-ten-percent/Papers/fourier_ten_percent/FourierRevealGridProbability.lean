/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierMatrixConcentrationHistory
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith

/-! Sparse revelation on both grids. All failure probabilities below are computed
under the permanent product law, even though the intermediate observations
reuse the same sites and tuples. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierRevealGridProbability
open Finset RandomColorOpenPath RandomColorVariance FourierMatrixConcentrationHistory
variable {I Ω Γ : Type*} [Fintype I] [Fintype Ω] [Fintype Γ]

open Classical in
/-- Real-valued indicator of a proposition. -/
@[expose] def flag (p : Prop) : ℝ := if p then 1 else 0

open Classical in
/-- Probability of an event under the independent product of the site laws. -/
@[expose] def prob (P : Law I Ω) (test : (I → Ω) → Prop) : ℝ :=
  ∑ σ,mass P σ * flag (test σ)

theorem prob_nonneg (P : Law I Ω) (test : (I → Ω) → Prop) : 0≤prob P test :=
  sum_nonneg fun σ _ => mul_nonneg (mass_nonneg P σ) (by by_cases h : test σ <;> simp [h,flag])

theorem prob_mono (P : Law I Ω) {p q : (I → Ω) → Prop} (h : ∀ σ, p σ → q σ) :
    prob P p ≤ prob P q := by
  apply sum_le_sum
  intro σ _
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg P σ)
  by_cases ha : p σ <;> by_cases hb : q σ <;> simp_all [flag]

theorem prob_union (P : Law I Ω) (p q : (I → Ω) → Prop) :
    prob P (fun σ => p σ ∨ q σ) ≤ prob P p + prob P q := by
  unfold prob
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro σ _
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg P σ)
  by_cases a : p σ <;> by_cases b : q σ <;> simp [flag,a,b]

theorem prob_exists {K : Type*} [Fintype K] (P : Law I Ω) (test : K → (I → Ω) → Prop) :
    prob P (fun σ => ∃ k,test k σ) ≤ ∑ k,prob P (test k) := by
  unfold prob
  rw [sum_comm]
  apply sum_le_sum
  intro σ _
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg P σ)
  have hn (k : K) : 0 ≤ flag (test k σ) := by by_cases h : test k σ <;> simp [flag,h]
  by_cases h : ∃ k,test k σ
  · rw [flag,ite_eq_left h]
    obtain ⟨k,hk⟩ := h
    exact (show 1=flag (test k σ) by simp [flag,hk]).trans_le
      (single_le_sum (fun j _ => hn j) (mem_univ k))
  · simp [flag,h]

/-- Probability of any event of an observed tuple, not just a single atom. -/
theorem prob_image (P : Law I Ω) (f : I → Ω → Γ) (test : (I → Γ) → Prop) :
    prob P (fun σ => test (fun i => f i (σ i))) = prob (imageLaw P f) test := by
  unfold prob
  simp_rw [←image_mass,preimageMass,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  simp

/-- Keep the fresh sample at a site exactly when the old record is empty. -/
@[expose] def gate {J : ℕ} (r : I → Option (Fin (J + 1) × Ω)) (i : I) (x : Option Ω) : Option Ω :=
  if (r i).isNone then x else none

omit [Fintype I] in
private theorem law_ext (P Q : Law I Ω) (h : ∀ i x, P.p i x = Q.p i x) : P = Q := by
  cases P; cases Q
  congr 1
  exact funext (fun i => funext (h i))

omit [Fintype I] in
/-- A draw at every site followed by zeroing ineligible sites produces the exact
conditional law of the fresh clock batch. -/
theorem gate_law (P : Law I Ω) {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1) {J : ℕ}
    (r : I → Option (Fin (J + 1) × Ω)) :
    imageLaw (maskedLaw P lo hi) (gate r) = nextLaw P lo hi r := by
  classical
  apply law_ext
  intro i x
  cases er : r i <;> cases x <;> simp [imageLaw,gate,er,nextLaw,Fintype.sum_option,
    maskedLaw,←mul_sum,P.total]

omit [Fintype I] in
theorem labels_law (P : Law I Ω) {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1) (J : ℕ) :
    imageLaw (clockLaw P lo hi J) (fun _ z => z.2) = P := by
  classical
  apply law_ext
  intro i x
  simp [imageLaw,clockLaw,Fintype.sum_prod_type,←sum_mul,clock_total]

theorem missing_bound (P : Law I Ω) {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1) (J : ℕ) :
    prob (clockLaw P lo hi J) (fun τ => ∃ i, J ≤ (τ i).1.val) ≤
      (Fintype.card I:ℝ)*(1-θ)^J := by
  classical
  have h := missing_site_bound P lo hi (J:=J) (j:=J) le_rfl
  calc
    _ = ∑ τ : I → Fin (J+1) × Ω, if ∃ i,observed J (τ i)=none
        then mass (clockLaw P lo hi J) τ else 0 := by
      apply sum_congr rfl
      intro τ _
      have eq : (∃ i,J ≤ (τ i).1.val) ↔ ∃ i,observed J (τ i)=none := by
        simp [observed]
      by_cases e : ∃ i,J ≤ (τ i).1.val <;> simp [flag,e,←eq]
    _ ≤ _ := h

/-- One bad-stage event on the common sample space. The local estimate is
needed only for good old records, and its conditional probability is supplied
under an ordinary fresh masked product law before erasing ineligible sites. -/
theorem stage_failure (P : Law I Ω) {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1) {J : ℕ} (j : Fin J)
    (oldBad : (I → Option (Fin (J + 1) × Ω)) → Prop)
    (freshBad : (I → Option (Fin (J + 1) × Ω)) → (I → Option Ω) → Prop)
    {δ η : ℝ} (hη : 0 ≤ η)
    (oldBound : prob (imageLaw (clockLaw P lo hi J) (fun _ => record j.val)) oldBad ≤ δ)
    (freshBound : ∀ r, ¬oldBad r → prob (maskedLaw P lo hi)
      (fun x => freshBad r (fun i => gate r i (x i))) ≤ η) :
    prob (clockLaw P lo hi J) (fun τ =>
      oldBad (fun i => record j.val (τ i)) ∨
      freshBad (fun i => record j.val (τ i)) (fun i => newTuple j.val (τ i))) ≤ δ+η := by
  classical
  let R := imageLaw (clockLaw P lo hi J) (fun _ => record j.val)
  have step (r : I → Option (Fin (J+1) × Ω)) :
      (∑ x,mass (nextLaw P lo hi r) x * flag (oldBad r ∨ freshBad r x)) ≤ flag (oldBad r)+η := by
    by_cases h : oldBad r
    · simpa [h,flag,mass_one] using (show 1 ≤ 1+η by linarith)
    · have bound := freshBound r h
      rw [prob_image (maskedLaw P lo hi) (gate r) (freshBad r),gate_law] at bound
      simpa only [prob,h,false_or,flag,ite_false,zero_add] using bound
  have one := integrate_transition P lo hi j.isLt
    (fun r x => flag (oldBad r ∨ freshBad r x)) (fun r => flag (oldBad r)+η) step
  refine one.trans ?_
  change (∑ r,mass R r*(flag (oldBad r)+η)) ≤ δ+η
  simp only [mul_add,sum_add_distrib,←sum_mul,mass_one,one_mul]
  exact add_le_add oldBound le_rfl

/-- Any deterministic conclusion valid after full exposure and successful
old/fresh tests on the two grids obeys a quantitative failure bound under the
original tuple law. -/
theorem grid_failure (P : Law I Ω) {θ : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ 1) (J : ℕ)
    (oldBad : Fin J × Bool → (I → Option (Fin (J + 1) × Ω)) → Prop)
    (freshBad : Fin J × Bool → (I → Option (Fin (J + 1) × Ω)) → (I → Option Ω) → Prop)
    (δ η : Fin J × Bool → ℝ) (hη : ∀ k, 0 ≤ η k)
    (oldBound : ∀ k,
      prob (imageLaw (clockLaw P lo hi J) (fun _ => record k.1.val)) (oldBad k) ≤ δ k)
    (freshBound : ∀ k r, ¬oldBad k r → prob (maskedLaw P lo hi)
      (fun x => freshBad k r (fun i => gate r i (x i))) ≤ η k)
    (result : (I → Ω) → Prop)
    (verify : ∀ τ : I → Fin (J+1) × Ω, (∀ i,(τ i).1.val < J) →
      (∀ k, ¬(oldBad k (fun i => record k.1.val (τ i)) ∨
        freshBad k (fun i => record k.1.val (τ i)) (fun i => newTuple k.1.val (τ i)))) →
      result (fun i => (τ i).2)) :
    prob P (fun σ => ¬result σ) ≤ (Fintype.card I:ℝ)*(1-θ)^J + ∑ k,(δ k+η k) := by
  classical
  let Q := clockLaw P lo hi J
  let missed (τ : I → Fin (J+1) × Ω) := ∃ i,J ≤ (τ i).1.val
  let bad (k : Fin J × Bool) (τ : I → Fin (J+1) × Ω) :=
    oldBad k (fun i => record k.1.val (τ i)) ∨
    freshBad k (fun i => record k.1.val (τ i)) (fun i => newTuple k.1.val (τ i))
  have subset (τ : I → Fin (J+1) × Ω) (hn : ¬result (fun i => (τ i).2)) :
      missed τ ∨ ∃ k,bad k τ := by
    by_contra h
    have h' := not_or.mp h
    exact hn (verify τ (fun i => lt_of_not_ge (fun e => h'.1 ⟨i,e⟩))
      (fun k hk => h'.2 ⟨k,hk⟩))
  rw [←labels_law P lo hi J,←prob_image]
  refine (prob_mono Q subset).trans ((prob_union Q missed _).trans (add_le_add
    (missing_bound P lo hi J) ((prob_exists Q bad).trans ?_)))
  exact sum_le_sum fun k _ => stage_failure P lo hi k.1 (oldBad k) (freshBad k)
    (hη k) (oldBound k) (freshBound k)

end FourierRevealGridProbability

end

end Papers.fourier_ten_percent
