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

public import Papers.quantum_learning_and_measurement.GatePairAdvance
public import Papers.quantum_learning_and_measurement.GatePairWeights

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The overlap factor of a declared interval

Prefixes are indexed by the number of calls already made. A fresh
pair with no intervening split accumulates angles until orthogonality.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

/-- `capped` is given by `Real.cos (min (Real.pi/2) t)`. -/
def capped (t : ℝ) := Real.cos (min (Real.pi/2) t)

theorem capped_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ capped t :=
  Real.cos_nonneg_of_mem_Icc ⟨by
    have h1 := Real.pi_pos
    exact le_min (by linarith) (by linarith),min_le_left ..⟩

theorem capped_zero {t : ℝ} (h : 0 ≤ t) : capped t = 0 ↔ Real.pi/2 ≤ t := by
  refine ⟨fun he => ?_,fun he => by rw [capped,min_eq_left he,Real.cos_pi_div_two]⟩
  by_contra! ht
  rw [capped,min_eq_right ht.le] at he
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ht⟩).ne' he

theorem capped_add {t : ℝ} (h : 0 ≤ t) (γ : Angle) :
    max 0 (capped t*γ.k - Real.sqrt (1-(capped t)^2)*γ.s) = capped (t+γ.θ) := by
  rcases le_total (Real.pi/2) t with ht|ht
  · rw [(capped_zero h).mpr ht,(capped_zero (add_nonneg h γ.nonneg)).mpr
      (ht.trans (le_add_of_nonneg_right γ.nonneg)),zero_mul]
    exact max_eq_left (sub_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg _) γ.hs))
  · have hs := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos])
    unfold capped Angle.k Angle.s
    rw [min_eq_right ht,← Real.sin_sq, Real.sqrt_sq hs, ← Real.cos_add]
    rcases le_total (Real.pi/2) (t+γ.θ) with hu|hu
    · rw [min_eq_left hu,Real.cos_pi_div_two]
      exact max_eq_left (Real.cos_nonpos_of_pi_div_two_le_of_le hu
        (by linarith [γ.le,Real.pi_pos]))
    · rw [min_eq_right hu]
      exact max_eq_right (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [γ.nonneg,Real.pi_pos],hu⟩)

variable {L : ℕ} {γ : Fin L → Angle} {allowed : Fin L → Prop}

/-- `width` is given by `∑ i ∈ past k, (γ i).θ`. -/
def width (γ : Fin L → Angle) (k : Fin (L + 1)) := ∑ i ∈ past k, (γ i).θ
/-- `factor` is given by `capped (width γ j.succ)`. -/
def factor (γ : Fin L → Angle) (j : Fin L) := capped (width γ j.succ)

theorem width_nonneg (γ : Fin L → Angle) (k : Fin (L + 1)) : 0 ≤ width γ k :=
  Finset.sum_nonneg (fun i _ => (γ i).nonneg)

theorem factor_nonneg (γ : Fin L → Angle) (j : Fin L) : 0 ≤ factor γ j :=
  capped_nonneg (width_nonneg γ _)

theorem factor_le (γ : Fin L → Angle) (j : Fin L) : factor γ j ≤ 1 := Real.cos_le_one _

theorem width_succ (γ : Fin L → Angle) (j : Fin L) :
    width γ j.succ = width γ j.castSucc + (γ j).θ := by
  unfold width
  rw [past_succ,← past_insert,Finset.sum_insert (not_past _),add_comm]

/-- `unbroken` is given by `Gram.fresh.trim (capped (width γ k)) (capped_nonneg (width_nonneg γ
_)) (Real.cos_le_one _)`. -/
def unbroken (γ : Fin L → Angle) (k : Fin (L + 1)) : Gram :=
  Gram.fresh.trim (capped (width γ k)) (capped_nonneg (width_nonneg γ _)) (Real.cos_le_one _)

theorem unbroken_first (γ : Fin L → Angle) : unbroken γ 0 = Gram.fresh := by
  refine Gram.ext rfl rfl ?_
  change capped (width γ 0) = 1
  simp [capped,width,past_zero,min_eq_right (show 0 ≤ Real.pi/2 by linarith [Real.pi_pos])]

theorem unbroken_step (γ : Fin L → Angle) (j : Fin L) :
    (unbroken γ j.castSucc).step (γ j) = unbroken γ j.succ := by
  refine Gram.ext rfl rfl ?_
  change max 0 (capped (width γ j.castSucc)*(γ j).k -
    Real.sqrt (1*1 - capped (width γ j.castSucc)^2)*(γ j).s) = capped (width γ j.succ)
  rw [one_mul,width_succ,capped_add (width_nonneg _ _)]

theorem zero_step (γ : Angle) : (0 : Gram).step γ = 0 := Gram.zero_of_diag rfl rfl

theorem zero_split (G : Gram) : G.Split 0 G :=
  ⟨(zero_add _).symm,(zero_add _).symm,(zero_add _).symm⟩

theorem split_zero (G : Gram) : G.Split G 0 :=
  ⟨(add_zero _).symm,(add_zero _).symm,(add_zero _).symm⟩

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
