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

public import Papers.quantum_learning_and_measurement.DustFocusOptics

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The backward matrix weight and its differential equation
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator

variable {T t : ℝ} {S : Mat} {K L : ℝ → Mat} (p : Path T S K)

theorem normalized_axes (h : t ∈ Icc 0 T) :
    p.J t * axes p t * (p.J t)ᵀ = 1 := by
  unfold axes
  rw [← mul_assoc,cancelR (p.regular t h),one_mul,← transpose_mul,cancelR (p.regular t h),
    transpose_one]

theorem H_final : H p T = 0 := by simp [H,future]

theorem H_cont (ht : 0 ≤ T) : ContinuousOn (H p) (Icc 0 T) :=
  ((J_cont p).mul (future_cont p ht)).mul (trpMap.continuous.comp_continuousOn (J_cont p))

theorem H_deriv (h : t ∈ Ioo 0 T) :
    HasDerivAt (H p) (C p t * H p t + H p t * C p t - 1) t := by
  have hx := Ioo_subset_Icc_self h
  have d := p.velocity t hx
  have e := (d.fun_mul (future_rate p h)).fun_mul (trp_rate d)
  convert e using 1 <;> try rfl
  rw [add_mul,mul_neg,neg_mul,normalized_axes p hx,← apply_C p hx,transpose_mul,symmetric p hx]
  unfold H
  noncomm_ring

variable (q : Path T S L)
/-- `D` is given by `C q s - C p s`. -/
def D (s : ℝ) := C q s - C p s

theorem D_initial : D p q 0 = 0 := by simp [D,initial_C]

theorem D_symm (h : t ∈ Icc 0 T) : (D p q t)ᵀ = D p q t := by
  unfold D
  rw [transpose_sub,symmetric p h,symmetric q h]

theorem D_cont : ContinuousOn (D p q) (Icc 0 T) := (C_cont q).sub (C_cont p)

theorem D_deriv (h : t ∈ Icc 0 T) :
    HasDerivAt (D p q) ((L t-K t) - C p t*D p q t - D p q t*C p t - D p q t*D p q t) t := by
  convert (riccati q h).sub (riccati p h) using 1 <;> try rfl
  unfold D
  noncomm_ring

end QuantumLearning.Receiver.Grain.Focus


end

end Papers.quantum_learning_and_measurement
