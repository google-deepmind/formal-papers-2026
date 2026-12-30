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

public import Papers.quantum_learning_and_measurement.ResetBridgeLocalize

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Comparing a short fresh design with an uninterrupted design
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


variable {j : ℕ}

theorem phase_scale (hv : traceless V) (hx : proc V X) (hd : D.IsHermitian)
    (hm : 0 < M) (hj : j ≤ M) :
    (j:ℝ)/M * R V M X D ≤ R V j X D := by
  obtain ⟨Z,hz,hb,he⟩ := R_attained M hv hx D
  have hp : 0 < (M:ℝ) := by exact_mod_cast hm
  have hy : scaledLoss j X Z ≤ scaledLoss M X Z :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (hz.loss_nonneg hx)
  have hall := abs_im_le_R hv hx hd hz (hy.trans hb)
  rw [← he,rScore,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hp.ne']
  have h₁ : 0 ≤ 1 - scaledLoss M X Z/3 := by linarith only [hb]
  have h₂ := pow_le_pow_left₀ h₁
    (show 1 - scaledLoss M X Z/3 ≤ 1 - scaledLoss j X Z/3 by linarith only [hy]) 3
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg j))
      (abs_nonneg _)).trans hall)

theorem Surface.two_scale (h : Surface V f A) (v : E) (hm : 0 < M) (hj : j ≤ M) :
    ((j:ℝ)/M)^2 * two V f A v M ≤ two V f A v j := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast hm
  have hq : (j:ℝ)/M ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr hj)
  have hn : 0 ≤ (j:ℝ)/M := by positivity
  have hd := (h.tangent_data v).1
  have hu := pow_le_pow_left₀ (mul_nonneg hn (R_nonneg M h.proper (h.valid 0) hd))
    (phase_scale h.proper (h.valid 0) hd hm hj) 2
  rw [mul_pow] at hu
  unfold two design
  rw [mul_max_of_nonneg _ _ (sq_nonneg _)]
  refine max_le_max ?_ hu
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (h.star_positive v)
  rw [sq,mul_assoc,div_mul_cancel₀ _ hp.ne']
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hq

/-- `duration` is given by `i`. -/
def duration (i : ℕ) : ℝ := i
/-- `weight` is given by `best L (fun i => duration i ^ 2)`. -/
def weight (L : Set (List ℕ)) := best L (fun i => duration i ^ 2)

theorem weight_sq (hl : Schedules M L) : weight L = (familyNorm L duration)^2 := by
  obtain ⟨l,hs,he⟩ := (greatest hl (fun i => duration i ^ 2)).1
  obtain ⟨l',hs',he'⟩ := (family_greatest hl duration).1
  refine le_antisymm ?_ ?_
  · rw [weight,← he]
    exact (path_sq duration l).symm.trans_le
      (pow_le_pow_left₀ (path_nonneg _ _) (path_le hl hs _) 2)
  · rw [← he',path_sq]
    exact cost_upper hl hs' _

theorem sqrt_weight (hl : Schedules M L) : Real.sqrt (weight L) = familyNorm L duration := by
  rw [weight_sq hl,Real.sqrt_sq (family_nonneg hl _)]

theorem choose_long (hl : Schedules M L) :
    ∃ l ∈ L, Declared.cost (fun i => duration i ^ 2) l = weight L ∧
      pathNorm duration l = Real.sqrt (weight L) := by
  obtain ⟨l,hs,he⟩ := (greatest hl (fun i => duration i ^ 2)).1
  exact ⟨l,hs,he,congrArg Real.sqrt he⟩

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
