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

public import Papers.quantum_learning_and_measurement.ResetBridgeMoments

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The uniform lower bound for stopping, with classical records alone

Two weighted Cauchy inequalities convert the charge moments into
an average binary contrast. No positive lower bound on individual
branch probabilities is needed.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Tree
variable {m : Menu} {next : Fin m.L → Tree} {B x E : ℝ}


theorem weighted_cs {ι : Type} [Fintype ι] {p x f g : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (he : ∀ i, x i ^ 2 ≤ f i * g i) :
    (∑ i, p i*x i)^2 ≤ (∑ i, p i*f i)*(∑ i, p i*g i) := by
  let a := fun i => Real.sqrt (p i*f i)
  let b := fun i => Real.sqrt (p i*g i)
  have ha (i) : a i^2 = p i*f i := Real.sq_sqrt (mul_nonneg (hp i) (hf i))
  have hb (i) : b i^2 = p i*g i := Real.sq_sqrt (mul_nonneg (hp i) (hg i))
  have hh (i) : p i*x i ≤ a i * b i := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow,mul_pow,ha,hb]
    exact (mul_le_mul_of_nonneg_left (he i) (sq_nonneg (p i))).trans_eq (by ring)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simp only [ha,hb] at h
  exact (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hx i))
    (Finset.sum_le_sum fun i _ => hh i) 2).trans h

theorem per_path {k z : ℝ} (hz : 0 ≤ z) (hk : k ^ 2 ≤ Real.exp (-(3 / 32) * z)) :
    z^2 ≤ prior.score k * (z * Real.sqrt (z*(32/3+z))) := by
  have hc : k^2 * (32/3+z) ≤ 32/3 := by
    have ht := mul_le_mul_of_nonneg_right hk (show 0 ≤ 32/3+z by positivity)
    refine ht.trans ?_
    rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (3/32*z)]
  have hr : z ≤ (prior.score k)^2 * (32/3+z) := by
    have he : prior.score k = Real.sqrt (1-k^2) := by
      change Real.sqrt (((1/2)*1+(1/2)*1)^2 - (2*k*((1/2)*1))^2) = _
      ring_nf
    have hl := (Real.sqrt_le_iff.mp (le_refl (Real.sqrt (1-k^2)))).2
    rw [he]
    linarith only [hc,mul_le_mul_of_nonneg_right hl (show 0 ≤ 32/3+z by positivity)]
  rw [mul_left_comm,show z^2 = z*z from sq z]
  refine mul_le_mul_of_nonneg_left (le_of_sq_le_sq ?_
    (mul_nonneg (prior.score_nonneg _) (Real.sqrt_nonneg _))) hz
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hr hz]

theorem Routes.weak {t : Tree} (R : Routes t B (B ^ 2)) (hb : 0 < B) (hu : B ≤ 1 / 2) :
    B / Real.sqrt 73 ≤ t.value false false prior := by
  let f := fun i => R.z i * (32/3+R.z i)
  let g := fun i => R.z i * Real.sqrt (f i)
  have hf (i) : 0 ≤ f i := mul_nonneg (R.nonnegative i)
    (add_nonneg (by norm_num) (R.nonnegative i))
  have hg (i) : 0 ≤ g i := mul_nonneg (R.nonnegative i) (Real.sqrt_nonneg _)
  have hf' : (∑ i, R.p i * f i) ≤ (73/6)*B^2 := by
    have h (i) : R.p i * f i = 32/3 * (R.p i*R.z i) + R.p i * (R.z i)^2 := by
      unfold f
      ring
    simp only [h,Finset.sum_add_distrib,← Finset.mul_sum,R.mean]
    have hs : B^2 ≤ 1/4 := by nlinarith
    linarith only [R.second,mul_le_mul_of_nonneg_right hs (sq_nonneg B)]
  have hg' : (∑ i, R.p i*g i) ≤ Real.sqrt 73 * B^3 := by
    have hh := weighted_cs R.valid hg (fun i => sq_nonneg (R.z i)) hf
      (fun i => by rw [show g i = _ from rfl,mul_pow,Real.sq_sqrt (hf i)])
    apply le_of_sq_le_sq _ (by positivity)
    refine hh.trans ((mul_le_mul R.second hf'
      (Finset.sum_nonneg fun i _ => mul_nonneg (R.valid i) (hf i)) (by positivity)).trans_eq ?_)
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  let D := t.value false false prior
  have hd : (B^2)^2 ≤ D * (Real.sqrt 73*B^3) := by
    have h := weighted_cs R.valid R.nonnegative (fun i => prior.score_nonneg (R.k i)) hg
      (fun i => per_path (R.nonnegative i) (R.response i))
    rw [R.mean] at h
    exact h.trans (mul_le_mul (R.returns prior) hg'
      (Finset.sum_nonneg fun i _ => mul_nonneg (R.valid i) (hg i)) (t.nonnegative _ _ _))
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 73)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < B^3 by positivity)
  linarith only [hd]

theorem stopping_lower (t : Tree) (a : Bool) :
    min (Real.sqrt t.info) (1/2) / Real.sqrt 73 ≤ t.value a false prior := by
  let r := Real.sqrt t.info
  let B := min r (1/2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hb : 0 ≤ B := le_min hr (by norm_num)
  rcases hb.eq_or_lt with h|h
  · change B / _ ≤ _
    rw [← h,zero_div]
    exact t.nonnegative _ _ _
  have h' : 0 < r := h.trans_le (min_le_left _ _)
  have he : (B/r)^2*t.info = B^2 := by
    rw [div_pow,show r^2 = t.info from Real.sq_sqrt t.info_nonneg]
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mp h').ne'
  obtain ⟨R⟩ := t.designed (div_nonneg hb hr) ((div_le_one h').mpr (min_le_left _ _))
    h (min_le_right _ _) he.le
  rw [he] at R
  exact (R.weak h (min_le_right _ _)).trans (t.storage _ _ _)

theorem stopping_bounds (t : Tree) (a : Bool) :
    min (Real.sqrt t.info) (1/2) / Real.sqrt 73 ≤ t.value a false prior ∧
      t.value a false prior ≤ Real.sin (min (Real.pi/2) (Real.sqrt t.info)) :=
  ⟨t.stopping_lower a,t.sine_upper _ _⟩

end Tree
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
