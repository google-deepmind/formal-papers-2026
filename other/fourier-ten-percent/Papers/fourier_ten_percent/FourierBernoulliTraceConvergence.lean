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

public import Papers.fourier_ten_percent.FourierBernoulliTraceMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Mean absolute convergence of the traces of the binary centered generators and their
cyclic products, for a shared Bernoulli selector in every positive Fourier dimension. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierBernoulliTraceConvergence
open Finset Matrix Filter RandomColorOpenPath RandomJointOpenPath RandomDenseCompression
  FourierCyclicTraceMoment FourierBernoulliTraceMoment RandomFrameOpenPath
open scoped Matrix Topology

/-- The cyclic index set for the Fourier matrix of order `n + 1`. -/
abbrev Index (n : ℕ) := ZMod (n+1)
/-- A Boolean selector on the cyclic index set of order `n + 1`. -/
abbrev Sample (n : ℕ) := Index n → Bool
/-- A complex-valued observable of the selector in each dimension. -/
abbrev Observable := (n : ℕ) → Sample n → ℂ

open Classical in
/-- The expectation of a real-valued observable under independent Bernoulli sampling. -/
@[expose] def average {I : Type*} [Fintype I] (ρ : ℝ) (x : (I → Bool) → ℝ) : ℝ :=
  ∑ σ, probability ρ σ * x σ

/-- Convergence to a constant in mean absolute deviation under Bernoulli sampling. -/
@[expose] def Converges (ρ : ℝ) (X : Observable) (c : ℂ) : Prop :=
  Tendsto (fun n => average ρ (fun σ => ‖X n σ - c‖)) atTop (𝓝 0)

theorem prob_nonneg {I : Type*} [Fintype I] {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (σ : I → Bool) :
    0 ≤ probability ρ σ :=
  mass_nonneg (bernoulliLaw I ρ lo hi) σ

theorem average_le {I : Type*} [Fintype I] {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    {f g : (I → Bool) → ℝ} (h : ∀ σ, f σ ≤ g σ) : average ρ f ≤ average ρ g :=
  sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (h σ) (prob_nonneg lo hi σ))

theorem average_nonneg {I : Type*} [Fintype I] {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    {f : (I → Bool) → ℝ} (h : ∀ σ, 0 ≤ f σ) : 0 ≤ average ρ f :=
  sum_nonneg (fun σ _ => mul_nonneg (prob_nonneg lo hi σ) (h σ))

theorem average_add {I : Type*} [Fintype I] (ρ : ℝ) (f g : (I → Bool) → ℝ) :
    average ρ (fun σ => f σ + g σ) = average ρ f + average ρ g := by
  simp [average,mul_add,sum_add_distrib]

theorem average_const_mul {I : Type*} [Fintype I] (ρ c : ℝ) (f : (I → Bool) → ℝ) :
    average ρ (fun σ => c*f σ) = c * average ρ f := by
  unfold average
  rw [mul_sum]
  apply sum_congr rfl
  intro σ _; ring

theorem Converges.const (ρ : ℝ) (c : ℂ) : Converges ρ (fun _ _ => c) c := by
  simp [Converges, average]

theorem Converges.add {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1) {X Y : Observable} {x y : ℂ}
    (hX : Converges ρ X x) (hY : Converges ρ Y y) :
    Converges ρ (fun n σ => X n σ + Y n σ) (x+y) := by
  unfold Converges at *
  refine squeeze_zero
      (g := fun n => average ρ (fun σ => ‖X n σ-x‖) + average ρ (fun σ => ‖Y n σ-y‖))
    (fun _ => average_nonneg lo hi (fun _ => norm_nonneg _))
        ?_ (by simpa using Filter.Tendsto.add hX hY)
  intro n
  dsimp only
  rw [← average_add]
  apply average_le lo hi
  intro σ
  rw [add_sub_add_comm]
  exact norm_add_le _ _

theorem Converges.smul {ρ : ℝ} {X : Observable} {x : ℂ} (hX : Converges ρ X x) (c : ℝ) :
    Converges ρ (fun n σ => c • X n σ) (c • x) := by
  unfold Converges at *
  simp only [← smul_sub,norm_smul,average_const_mul]
  simpa using hX.const_mul ‖c‖

theorem Converges.mul_const {ρ : ℝ} {X : Observable} {x : ℂ} (hX : Converges ρ X x) (c : ℂ) :
    Converges ρ (fun n σ => c * X n σ) (c * x) := by
  unfold Converges at *
  simp only [← mul_sub,norm_mul,average_const_mul]
  simpa using hX.const_mul ‖c‖

theorem Converges.sum {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1) {J : Type*} (S : Finset J)
    (X : J → Observable) (x : J → ℂ) (h : ∀ i ∈ S, Converges ρ (X i) (x i)) :
    Converges ρ (fun n σ => ∑ i ∈ S, X i n σ) (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Converges.const ρ 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    apply Converges.add lo hi (h a (mem_insert_self a s))
    exact ih (fun i hi => h i (mem_insert_of_mem hi))

/-- The weighted finite event probability tends to zero at every fixed positive accuracy. -/
theorem Converges.markov {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1) {X : Observable} {x : ℂ}
    (hX : Converges ρ X x) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ∑ σ ∈ univ.filter (fun σ => ε ≤ ‖X n σ-x‖), probability ρ σ) atTop (𝓝 0) := by
  unfold Converges at hX
  refine squeeze_zero (g := fun n => average ρ (fun σ => ‖X n σ-x‖) / ε)
    (fun n => sum_nonneg (fun σ _ => prob_nonneg lo hi σ)) ?_ (by simpa using hX.div_const ε)
  intro n
  apply (le_div_iff₀ hε).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ σ ∈ univ.filter (fun σ => ε ≤ ‖X n σ-x‖), probability ρ σ * ‖X n σ-x‖ :=
      sum_le_sum (fun σ h => mul_le_mul_of_nonneg_left (mem_filter.mp h).2 (prob_nonneg lo hi σ))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun σ _ _ =>
      mul_nonneg (prob_nonneg lo hi σ) (norm_nonneg _))
  exact le_of_eq (Finset.sum_congr (by ext; simp) (fun _ _ => rfl))

theorem mean_sq_le {I : Type*} [Fintype I] {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (x : (I → Bool) → ℝ) :
    (average ρ x)^2 ≤ average ρ (fun σ => (x σ)^2) := by
  let a := average ρ x
  have h := average_nonneg lo hi (fun σ => sq_nonneg (x σ-a))
  have hp (σ : I → Bool) : (x σ-a)^2 = (x σ)^2 + (-2*a)*x σ + a^2 := by ring
  simp only [hp,average_add,average_const_mul] at h
  have hc : average (I := I) ρ (fun _ => a^2) = a^2 := by
    rw [average,← sum_mul,RandomFrameOpenPath.mass_one,one_mul]
  rw [hc] at h
  change 0 ≤ _ + (-2*a)*a+a^2 at h
  change a^2 ≤ _
  linarith

theorem converges_zero_of_squared {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (X : Observable)
    (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ n, average ρ (fun σ => ‖X n σ‖ ^ 2) ≤ g n) : Converges ρ X 0 := by
  unfold Converges
  simp only [sub_zero]
  apply squeeze_zero (g := fun n => Real.sqrt (g n))
      (fun _ => average_nonneg lo hi (fun _ => norm_nonneg _))
    (fun n => Real.le_sqrt_of_sq_le ((mean_sq_le lo hi _).trans (h n))) (by simpa using hg.sqrt)

theorem cyclic_converges (ρ : ℝ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (k : ℕ) :
    Converges ρ
        (fun n σ => normalizedTrace (centeredPair (fourierMatrix (n+1)) ρ σ ^ (k+1))) 0 := by
  let c : ℝ := ((2*k+2:ℕ) : ℝ)^(2*(2*k+2))
  apply converges_zero_of_squared lo hi _ (fun n => c*(1/((n:ℝ)+1))^2)
  · simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul c)
  · intro n
    have h := fourier_centered_pair_moment (n+1) ρ lo hi k 1
    simp only [Nat.mul_one, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul] at h
    unfold average
    have hD : ZMod.decidableEq (n+1) = (fun a b : ZMod (n+1) => Classical.propDecidable (a=b)) :=
      Subsingleton.elim _ _
    rw [hD] at h ⊢
    dsimp only [c]
    simpa only [Nat.cast_add,Nat.cast_one,one_div, inv_pow] using h

private theorem centered_single_second {I : Type*} [Fintype I] [Nonempty I]
    (ρ : ℝ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    average ρ (fun σ : I → Bool => ‖normalizedTrace (diagCentered ρ σ)‖^2) ≤
        1/(Fintype.card I : ℝ) := by
  let P := bernoulliLaw I ρ lo hi
  have hcen (_ : Unit) (i : I) : ∑ b, P.p i b * d ρ b = 0 := by
    simp [P, bernoulliLaw, d]; ring
  have hb (_ : Unit) (_ : I) (b : Bool) : |d ρ b| ≤ 1 := by
    cases b
    · change |0 - ρ| ≤ 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |1 - ρ| ≤ 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he (σ : I → Bool) :
      sitePathSum (fun (_ : Unit) (_ : I) => d ρ)
          (fun _ => (1:ℂ)) σ = (diagCentered ρ σ).trace := by
    simp only [sitePathSum,mono,Fintype.prod_unique,one_mul,diagCentered,trace_diagonal]
    exact (Equiv.funUnique Unit I).sum_comp (fun i => (d ρ (σ i) : ℂ))
  have h := RandomJointOpenPath.absolute_moment P (fun (_ : Unit) (_ : I) => d ρ) hcen hb
    (fun _ => (1:ℂ)) zero_le_one (fun _ => (norm_one (α := ℂ)).le) 1
  have hm (σ : I → Bool) : mass P σ = probability ρ σ := rfl
  simp only [hm,he,Fintype.card_unit,mul_one,one_mul,one_pow,pow_one] at h
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  simp only [average,normalizedTrace,norm_div,Complex.norm_natCast,
      div_pow,← mul_div_assoc,← sum_div]
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  simpa [div_eq_mul_inv, pow_two, mul_assoc, hn.ne'] using h

theorem single_converges (ρ : ℝ) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    Converges ρ (fun _ σ => normalizedTrace (diagCentered ρ σ)) 0 := by
  apply converges_zero_of_squared lo hi _ (fun n => 1/((n:ℝ)+1))
      tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  simpa only [Index,ZMod.card,Nat.cast_add,Nat.cast_one] using
    centered_single_second (I := Index n) ρ lo hi

end FourierBernoulliTraceConvergence

end

end Papers.fourier_ten_percent
