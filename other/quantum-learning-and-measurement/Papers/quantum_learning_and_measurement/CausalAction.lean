/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.CausalSelection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! The fourth-power retention bound for a selection after all outputs.
The physical input is the binary action inequality applied to rejection.
All other steps, including aggregation over histories, are proved here. -/

noncomputable section
open Real Filter Topology
namespace QuantumLearning.Selection

lemma cos_loss {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ π / 2) :
    Real.cos u - Real.cos v ≤ (v^2-u^2)/2 := by
  have h1 := Real.sin_le (by linarith : 0 ≤ (u+v)/2)
  have h2 := Real.sin_le (by linarith : 0 ≤ (v-u)/2)
  have h3 : 0 ≤ Real.sin ((v-u)/2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith) (by linarith [Real.pi_pos])
  have hm := mul_le_mul h1 h2 h3 (by linarith)
  rw [Real.cos_sub_cos,show (u-v)/2 = -((v-u)/2) by ring,Real.sin_neg]
  linarith only [hm]

lemma chord {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ π / 2) :
    π * (1 - Real.cos u) ≤ 2*u := by
  have hs := Real.mul_le_sin (by linarith : 0 ≤ π/2-u) (by linarith)
  rw [Real.sin_pi_div_two_sub,div_mul_eq_mul_div] at hs
  have hv := (div_le_iff₀ Real.pi_pos).mp hs
  linarith only [hv]

lemma cos_retention {u v τ : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ π / 2)
    (ht : v ^ 2 - u ^ 2 ≤ τ ^ 2) :
    π*(Real.cos u - Real.cos v) ≤ τ^2*(1 + π/2 * Real.cos u) := by
  have hc := chord hu (huv.trans hv)
  have hh := (le_abs_self _).trans (Real.abs_cos_sub_cos_le u v)
  rw [abs_of_nonpos (sub_nonpos.mpr huv)] at hh
  have ha := mul_le_mul_of_nonneg_left hh (show 0 ≤ u+v by linarith)
  have hn : 0 ≤ Real.cos u :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],huv.trans hv⟩
  have hb : Real.cos u - Real.cos v ≤ τ^2/2 := by linarith only [cos_loss hu huv hv,ht]
  have hp := mul_le_mul_of_nonneg_left hb (mul_nonneg Real.pi_pos.le hn)
  have hm := mul_le_mul_of_nonneg_right
    (show π*(1-Real.cos u) ≤ u+v by linarith only [huv,hc])
    (show 0 ≤ Real.cos u - Real.cos v from sub_nonneg.mpr
      (Real.cos_le_cos_of_nonneg_of_le_pi hu (by linarith [Real.pi_pos]) huv))
  linarith only [hm,ha,hp,ht]

/-- `loss` is given by `max (√a - √b) 0`. -/
def loss (a b : ℝ) := max (√a - √b) 0

/-- The direction of the test matters. Dropping an already present
acceptance amplitude is the operation that incurs a fourth-power cost. -/
lemma loss_bound {a b τ : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (ht : arccos (√b) ^ 2 - arccos (√a) ^ 2 ≤ τ ^ 2) :
    π * loss a b ≤ τ^2 * (1 + π/2*√a) := by
  rcases le_total a b with h|h
  · unfold loss
    rw [max_eq_right (sub_nonpos.mpr (Real.sqrt_le_sqrt h)),mul_zero]
    positivity
  · have hu := Real.arccos_nonneg (√a)
    have hv := Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg b)
    have hh := cos_retention hu (Real.arccos_le_arccos (Real.sqrt_le_sqrt h)) hv ht
    rw [Real.cos_arccos (by linarith [Real.sqrt_nonneg a]) (Real.sqrt_le_one.mpr ha),
        Real.cos_arccos (by linarith [Real.sqrt_nonneg b]) (Real.sqrt_le_one.mpr hb)] at hh
    rwa [loss,max_eq_left (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]

lemma loss_scale {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    loss (r*a) (r*b) = √r * loss a b := by
  rw [loss,loss,Real.sqrt_mul hr,Real.sqrt_mul hr,←mul_sub,
      mul_max_of_nonneg _ _ (Real.sqrt_nonneg _),mul_zero]

variable {A : Type*} [Fintype A]

/-- `deficit` is given by `√(∑ i, (loss (p i) (q i))^2)`. -/
def deficit (p q : A → ℝ) := √(∑ i, (loss (p i) (q i))^2)

/-- Physical input for two laws of postselected records. a and b
are retention probabilities conditionally on the earlier outcome. -/
structure LateSelection (p q μ a b : A → ℝ) (r τ : ℝ) : Prop where
  /-- `LateSelection.common` has type `Law μ`. -/
  common : Law μ
  /-- `LateSelection.a0` has type `∀ i, 0 ≤ a i`. -/
  a0 : ∀ i, 0 ≤ a i
  /-- `LateSelection.a1` has type `∀ i, a i ≤ 1`. -/
  a1 : ∀ i, a i ≤ 1
  /-- `LateSelection.b0` has type `∀ i, 0 ≤ b i`. -/
  b0 : ∀ i, 0 ≤ b i
  /-- `LateSelection.b1` has type `∀ i, b i ≤ 1`. -/
  b1 : ∀ i, b i ≤ 1
  /-- `LateSelection.first` has type `∀ i, μ i * a i = r * p i`. -/
  first : ∀ i, μ i * a i = r * p i
  /-- `LateSelection.second` has type `∀ i, μ i * b i = r * q i`. -/
  second : ∀ i, μ i * b i = r * q i
  /-- `LateSelection.reject` has type `∀ i, arccos (√(b i)) ^2 - arccos (√(a i)) ^2 ≤ τ^2`. -/
  reject : ∀ i, arccos (√(b i)) ^2 - arccos (√(a i)) ^2 ≤ τ^2

variable {p q μ a b : A → ℝ} {r τ : ℝ}

lemma LateSelection.coordinate (S : LateSelection p q μ a b r τ) (hr : 0 ≤ r) (i : A) :
    π * √r * loss (p i) (q i) ≤ τ^2 * √(μ i) + τ^2 * (π/2) * √r * √(p i) := by
  have hi := S.common.nn i
  have h := mul_le_mul_of_nonneg_left (loss_bound (S.a1 i) (S.b1 i) (S.reject i))
    (Real.sqrt_nonneg (μ i))
  have h1 : √(μ i) * loss (a i) (b i) = √r * loss (p i) (q i) := by
    rw [← loss_scale hi,S.first,S.second,loss_scale hr]
  have h2 : √(μ i) * √(a i) = √r * √(p i) := by rw [←Real.sqrt_mul hi,S.first,Real.sqrt_mul hr]
  linarith only [h,congrArg (fun t => π*t) h1,congrArg (fun t => τ^2*π*t) h2]

lemma Law.dual (S : Law p) (d : A → ℝ) :
    (∑ i, d i * √(p i)) ≤ √(∑ i, d i ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ d (fun i => √(p i))
  simpa only [Real.sq_sqrt (S.nn _),S.total,Real.sqrt_one,mul_one] using h

lemma deficit_nonneg (p q : A → ℝ) : 0 ≤ deficit p q := Real.sqrt_nonneg _

theorem LateSelection.cost (S : LateSelection p q μ a b r τ) (hr : 0 ≤ r) (hp : Law p) :
    π * √r * deficit p q ≤ τ^2 * (1 + π/2 * √r) := by
  let d := fun i => loss (p i) (q i)
  have hn := deficit_nonneg p q
  rcases hn.eq_or_lt with h0|hpos
  · rw [←h0,mul_zero]
    positivity
  have hsq : (∑ i, d i * d i) = deficit p q ^2 := by
    rw [deficit,Real.sq_sqrt (by positivity)]
    simp [d,sq]
  have hh (i : A) : (π*√r) * (d i * d i) ≤
      τ^2 * (d i*√(μ i)) + (τ^2 * (π/2) * √r) * (d i * √(p i)) := by
    have h := mul_le_mul_of_nonneg_right (S.coordinate hr i)
      (show 0 ≤ d i from le_max_right _ _)
    change _ * d i * d i ≤ _ at h
    linarith only [h]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [← Finset.mul_sum,hsq,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hs
  have h1 := mul_le_mul_of_nonneg_left (S.common.dual d) (sq_nonneg τ)
  have h2 := mul_le_mul_of_nonneg_left (hp.dual d) (show 0 ≤ τ^2 * (π/2) * √r by positivity)
  apply le_of_mul_le_mul_right _ hpos
  unfold deficit at hs ⊢
  unfold d at *
  linarith only [hs,h1,h2]

/-- A finite-action bound. With fixed distinct conditional laws, the
retention fraction is at most fourth order in the action. -/
theorem LateSelection.fourth_power (S : LateSelection p q μ a b r τ)
    (hr : 0 ≤ r) (hp : Law p) (ht : τ ^ 2 < 2 * deficit p q) :
    r ≤ τ^4 / (π * (deficit p q - τ^2/2))^2 := by
  have hv : 0 < π * (deficit p q - τ^2/2) :=
    mul_pos Real.pi_pos (by linarith)
  have he : √r * (π * (deficit p q - τ^2/2)) ≤ τ^2 := by linarith only [S.cost hr hp]
  have hh := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hv.le) he 2
  rw [mul_pow,Real.sq_sqrt hr,←pow_mul] at hh
  exact (le_div_iff₀ (sq_pos_of_pos hv)).mpr hh

end QuantumLearning.Selection
end

end Papers.quantum_learning_and_measurement
