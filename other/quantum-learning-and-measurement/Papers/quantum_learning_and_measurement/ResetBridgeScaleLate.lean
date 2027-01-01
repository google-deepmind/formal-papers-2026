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

public import Papers.quantum_learning_and_measurement.ResetBridgeScaleEarly

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The clipped term, including vanishing probability of continuation
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Three

variable {γ : Angle} {p s t : ℝ} {S T : Gram}


open Filter Topology
namespace Candidate

variable {α : Type*} {F : Filter α} {f : α → Candidate}


/-- `lateSq` is given by `(c.p^2-(c.γ.k*max 0 c.raw)^2)/c.γ.θ^2`. -/
def lateSq (c : Candidate) :=
  (c.p^2-(c.γ.k*max 0 c.raw)^2)/c.γ.θ^2

/-- `majorant` is given by `c.p^2*(c.γ.s/c.γ.θ)^2 + c.γ.k^2*c.rawCost*(c.p+max 0 c.raw)`. -/
def majorant (c : Candidate) :=
  c.p^2*(c.γ.s/c.γ.θ)^2 + c.γ.k^2*c.rawCost*(c.p+max 0 c.raw)

lemma raw_le (c : Candidate) : c.raw ≤ c.p := by
  have h := c.valid
  have hh := sub_nonneg.mpr h.live
  refine (sub_le_self _ (mul_nonneg (Real.sqrt_nonneg _) c.γ.hs)).trans ?_
  exact (mul_le_of_le_one_right hh (Real.cos_le_one _)).trans
    (sub_le_self _ (mul_nonneg (deficit_nonneg _) (sub_nonneg.mpr h.factor.2)))

lemma nonnegative (c : Candidate) : 0 ≤ c.lateSq := by
  refine div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (mul_nonneg c.γ.hk (le_max_left _ _))
    ?_ 2)) (sq_nonneg _)
  exact (mul_le_of_le_one_left (le_max_left _ _) (Real.cos_le_one _)).trans
    (max_le c.valid.prior.1 c.raw_le)

lemma clip_identity (c : Candidate) :
    c.lateSq = c.p^2*(c.γ.s/c.γ.θ)^2 +
      c.γ.k^2*((c.p-max 0 c.raw)/c.γ.θ^2)*(c.p+max 0 c.raw) := by
  have he : c.p^2*(c.γ.k^2+c.γ.s^2) = c.p^2 := by rw [c.γ.unit,mul_one]
  have h := c.positive
  rw [lateSq]
  field_simp
  linarith only [he]

lemma bounded (c : Candidate) : c.lateSq ≤ c.majorant := by
  rw [c.clip_identity,majorant,rawCost]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sub_le_sub_left (le_max_right _ _) _) (sq_nonneg _))
    (sq_nonneg _)) (add_nonneg c.valid.prior.1 (le_max_left _ _)))

lemma no_clip (c : Candidate) (h : 0 ≤ c.raw) : c.lateSq = c.majorant := by
  rw [clip_identity,majorant,rawCost,max_eq_right h]

lemma payoff (c : Candidate) : c.value = Real.sqrt c.earlySq + Real.sqrt c.lateSq := by
  rw [value,result,live_overlap,earlySq,lateSq,Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq c.positive.le,add_div]
  rfl

variable (h : shrinks F f) (hp : Tendsto (fun i => (f i).p) F (𝓝 p))
  (ht : Tendsto (fun i => (f i).t) F (𝓝 t)) (h₀ : 0 ≤ p) (h₁ : t ≤ 1)
include h hp ht h₀ h₁

lemma raw_tends : Tendsto (fun i => (f i).raw) F (𝓝 p) := by
  have hh : Tendsto (fun i => (f i).γ.θ) F (𝓝 0) := h
  have he := hp.sub ((raw_limit h hp ht h₀ h₁).mul (hh.pow 2))
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  simp only [rawCost,div_mul_cancel₀ _ (pow_ne_zero 2 (f i).positive.ne'),sub_sub_cancel]

lemma majorant_tends :
    Tendsto (fun i => (f i).majorant) F (𝓝 (p^2+p*(Real.sqrt p+Real.sqrt (1-t))^2)) := by
  have hh := (tendsto_const_nhds (x := (0:ℝ))).max (raw_tends h hp ht h₀ h₁)
  rw [max_eq_right h₀] at hh
  have he := ((hp.pow 2).mul ((sine_ratio h).pow 2)).add
    ((((cosine h).pow 2).mul (raw_limit h hp ht h₀ h₁)).mul (hp.add hh))
  rw [show p^2*1^2+1^2*target p t*(p+p) = p^2+p*(Real.sqrt p+Real.sqrt (1-t))^2
    by unfold target;ring] at he
  exact he

theorem late_limit :
    Tendsto (fun i => (f i).lateSq) F (𝓝 (p^2+p*(Real.sqrt p+Real.sqrt (1-t))^2)) := by
  have hu := majorant_tends h hp ht h₀ h₁
  rcases h₀.eq_or_lt with he|he
  · rw [← he,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_add] at hu ⊢
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun i => (f i).nonnegative) (fun i => (f i).bounded)
  · refine hu.congr' ?_
    filter_upwards [(raw_tends h hp ht h₀ h₁).eventually (lt_mem_nhds he)] with i hi
    exact ((f i).no_clip hi.le).symm

theorem joint_limit : Tendsto (fun i => (f i).value) F (𝓝 (limiting p t)) := by
  simp only [payoff]
  exact (early_limit h hp ht).sqrt.add (late_limit h hp ht h₀ h₁).sqrt

end Candidate
end Three
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
