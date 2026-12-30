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

public import Papers.quantum_learning_and_measurement.ResetBridgeEnergy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Symmetric representation by two real amplitudes

Average the two branch masses. For unequal masses the resulting
planar motion turns through no more than the original gate angle.
This permits an interpolation proof of the sharp sine bound.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

/-- Abbreviation for `ℝ × ℝ`. -/
abbrev Plane := ℝ × ℝ

namespace Plane

/-- `sq` is given by `x.1^2 + x.2^2`. -/
def sq (x : Plane) := x.1^2 + x.2^2

/-- `dot` is given by `x.1*y.1 + x.2*y.2`. -/
def dot (x y : Plane) := x.1*y.1 + x.2*y.2

/-- `rotate` is given by `(x.1 * Real.cos r - x.2 * Real.sin r,x.1 * Real.sin r + x.2 * Real.cos
r)`. -/
def rotate (r : ℝ) (x : Plane) : Plane :=
  (x.1 * Real.cos r - x.2 * Real.sin r,x.1 * Real.sin r + x.2 * Real.cos r)

/-- `mirror` is given by `(x.1,-x.2)`. -/
def mirror (x : Plane) : Plane := (x.1,-x.2)

lemma sq_nonnegative (x : Plane) : 0 ≤ sq x := add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma rotate_mirror (r : ℝ) (x : Plane) : rotate (-r) (mirror x) = mirror (rotate r x) := by
  simp [rotate,mirror];ring

lemma sq_rotate (r : ℝ) (x : Plane) : sq (rotate r x) = sq x := by
  unfold sq rotate
  dsimp only
  linear_combination (x.1^2+x.2^2) * Real.sin_sq_add_cos_sq r

end Plane


namespace Gram

/-- `weight` is given by `G.mass/2`. -/
def weight (G : Gram) : ℝ := G.mass/2

lemma weight_nonneg (G : Gram) : 0 ≤ G.weight := div_nonneg G.mass_nonneg (by norm_num)

lemma c_le (G : Gram) : G.c ≤ G.weight := by unfold weight;linarith [G.twice_le]

lemma weight_split {G P Q : Gram} (h : G.Split P Q) : G.weight = P.weight + Q.weight := by
  unfold weight mass
  rw [h.left,h.right]
  ring

/-- `beta` is given by `Real.arccos (G.c/G.weight)`. -/
def beta (G : Gram) := Real.arccos (G.c/G.weight)

lemma beta_nonneg (G : Gram) : 0 ≤ G.beta := Real.arccos_nonneg _

lemma beta_le (G : Gram) : G.beta ≤ Real.pi/2 :=
  Real.arccos_le_pi_div_two.mpr (div_nonneg G.hc G.weight_nonneg)

lemma beta_cos (G : Gram) : G.weight * Real.cos G.beta = G.c := by
  rcases G.weight_nonneg.eq_or_lt with h | h
  · rw [← h,zero_mul]
    exact G.hc.antisymm (G.c_le.trans_eq h.symm)
  rw [beta,Real.cos_arccos (by linarith [div_nonneg G.hc h.le])
    ((div_le_one h).mpr G.c_le),mul_div_cancel₀ _ h.ne']

lemma beta_sin (G : Gram) :
    Real.sqrt (G.a*G.b-G.c^2) ≤ G.weight * Real.sin G.beta := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi G.beta_nonneg
    (by linarith [G.beta_le,Real.pi_pos])
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg G.weight_nonneg hs,?_⟩
  have he : (G.weight * Real.sin G.beta)^2 + G.c^2 = G.weight^2 := by
    rw [← G.beta_cos,mul_pow,mul_pow,← mul_add,Real.sin_sq_add_cos_sq,mul_one]
  have hm : G.a*G.b ≤ G.weight^2 := by
    unfold weight mass
    nlinarith [sq_nonneg (G.a-G.b)]
  linarith

lemma turn_bound (G : Gram) (γ : Angle) :
    G.beta ≤ (G.step γ).beta ∧ (G.step γ).beta ≤ G.beta + γ.θ := by
  refine ⟨Real.arccos_le_arccos (div_le_div_of_nonneg_right (G.cut_le _) G.weight_nonneg),?_⟩
  rcases G.weight_nonneg.eq_or_lt with h | h
  · have he : (G.step γ).weight = 0 := h.symm
    simp only [beta,he,← h,div_zero]
    exact le_add_of_nonneg_right γ.nonneg
  have he : G.weight * Real.cos (G.beta + γ.θ) ≤ (G.step γ).c := by
    rw [Real.cos_add,mul_sub,← mul_assoc,G.beta_cos,← mul_assoc]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right G.beta_sin γ.hs) _).trans
      (le_max_right _ _)
  have hc : Real.cos (G.beta + γ.θ) ≤ (G.step γ).c / (G.step γ).weight :=
    (le_div_iff₀ h).mpr ((mul_comm _ _).trans_le he)
  exact (Real.arccos_le_arccos hc).trans_eq (Real.arccos_cos
    (add_nonneg G.beta_nonneg γ.nonneg) (by linarith [G.beta_le,γ.le]))

/-- `base` is given by `(Real.sqrt G.weight * Real.cos (G.beta/2),Real.sqrt G.weight * Real.sin
(G.beta/2))`. -/
def base (G : Gram) : Plane :=
  (Real.sqrt G.weight * Real.cos (G.beta/2),Real.sqrt G.weight * Real.sin (G.beta/2))

lemma base_nonneg (G : Gram) : 0 ≤ G.base.1 ∧ 0 ≤ G.base.2 :=
  ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [G.beta_nonneg,Real.pi_pos],by linarith [G.beta_le,Real.pi_pos]⟩),
    mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg G.beta_nonneg
        (by norm_num))
      (by linarith [G.beta_le,Real.pi_pos]))⟩

lemma base_sq (G : Gram) : Plane.sq G.base = G.weight := by
  simp only [Plane.sq,base,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,
    Real.sq_sqrt G.weight_nonneg]

lemma base_dot (G : Gram) : Plane.dot (Plane.mirror G.base) G.base = G.c := by
  simp only [Plane.dot,Plane.mirror,base,neg_mul,← sq,← sub_eq_add_neg,mul_pow,
    ← mul_sub,← Real.cos_two_mul',mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.sq_sqrt G.weight_nonneg,G.beta_cos]

lemma coordinates (G : Gram) :
    G.base.1^2 = (G.weight+G.c)/2 ∧ G.base.2^2 = (G.weight-G.c)/2 := by
  have h := G.base_dot
  have hs := G.base_sq
  simp only [Plane.dot,Plane.mirror,Plane.sq] at h hs
  constructor <;> nlinarith

lemma base_zero : (0 : Gram).base = (0,0) := by
  simp [base,weight,mass,show (0 : Gram).a = 0 from rfl,show (0 : Gram).b = 0 from rfl]

lemma base_fresh : fresh.base = (1,0) := by
  norm_num [base,beta,weight,mass,fresh]

lemma base_rotate (G : Gram) (γ : Angle) :
    Plane.rotate (((G.step γ).beta-G.beta)/2) G.base = (G.step γ).base := by
  have he : (G.step γ).weight = G.weight := rfl
  simp only [Plane.rotate,base,he]
  ext <;> dsimp only
  · rw [mul_assoc,mul_assoc,← mul_sub,← Real.cos_add,
      show G.beta/2 + ((G.step γ).beta-G.beta)/2 = (G.step γ).beta/2 by ring]
  · rw [mul_assoc,mul_assoc,← mul_add,add_comm (Real.cos _ * _),← Real.sin_add,
      show G.beta/2 + ((G.step γ).beta-G.beta)/2 = (G.step γ).beta/2 by ring]

end Gram
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
