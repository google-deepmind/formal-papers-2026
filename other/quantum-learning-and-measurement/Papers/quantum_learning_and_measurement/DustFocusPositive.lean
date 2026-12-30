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

public import Papers.quantum_learning_and_measurement.DustFocusLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Strict positive definiteness of the integrated weight before the comparison time
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator

variable {T t : ℝ} {S : Mat} {K L : ℝ → Mat} (p : Path T S K)

theorem future_symmetric (ht : t ∈ Icc 0 T) : (future p t)ᵀ = future p t := by
  have h := trpMap.intervalIntegral_comp_comm (axes_integral p ht)
  have e (u : ℝ) : trpMap (axes p u) = axes p u := by
    change (axes p u)ᵀ = axes p u
    rw [axes,transpose_mul,transpose_transpose]
  exact h.symm.trans (intervalIntegral.integral_congr (fun u _ => e u))

theorem self_adjoint (ht : t ∈ Icc 0 T) : (H p t).IsHermitian := by
  unfold IsHermitian H
  rw [conjTranspose_eq_transpose_of_trivial,transpose_mul,transpose_mul,
    transpose_transpose,future_symmetric p ht,mul_assoc]

theorem positive_weight (ht : t ∈ Ico 0 T) : (H p t).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨self_adjoint p (Ico_subset_Icc_self ht),?_⟩
  intro x hx
  let e : Fin 2 → ℝ := ![1,0]
  have he : e ⬝ᵥ e = 1 := by simp [dotProduct,Fin.sum_univ_two,e]
  have h : vecMulVec x e ≠ 0 := by
    intro h'
    apply hx
    ext i
    have hi := congrArg (fun A : Mat => A i 0) h'
    simpa [vecMulVec,e] using hi
  have ha := strictly_weighted p ht h
  rw [transpose_vecMulVec,vecMulVec_mul_vecMulVec,he,one_smul,mul_vecMulVec,
    trace_vecMulVec,dotProduct_comm] at ha
  simpa using ha

end QuantumLearning.Receiver.Grain.Focus


end

end Papers.quantum_learning_and_measurement
