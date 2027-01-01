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

public import Papers.quantum_learning_and_measurement.StopBridgeShift

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

namespace Uniform
variable [Nonempty D]

omit [DecidableEq D] in
theorem card_ge : 1 ≤ (Fintype.card D : ℝ) := by
  exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos

omit [DecidableEq D] in
theorem card_norm : ‖(Fintype.card D : ℂ) - 1‖ = (Fintype.card D : ℝ) - 1 := by
  rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr card_ge)]

omit [DecidableEq D] in
theorem response_schur (n : ℕ) : Schur (response D n) := by
  refine ⟨⟨?_,response_one D n⟩,fun z hz => ?_⟩
  · intro z _
    unfold response
    fun_prop (disch:=exact card)
  rw [response,norm_pow,norm_div,Complex.norm_natCast]
  refine pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr ?_)
  refine (norm_add_le _ _).trans ?_
  rw [card_norm,hz,sub_add_cancel]

omit [DecidableEq D] in
theorem response_nonzero (h : 2 ≤ Fintype.card D) (n : ℕ) (z : ℂ)
    (hz : z ∈ ball (0 : ℂ) 1) : response D n z ≠ 0 := by
  rw [response]
  refine pow_ne_zero n (div_ne_zero ?_ card)
  intro he
  have he' := congrArg norm (eq_neg_of_add_eq_zero_left he)
  rw [card_norm,norm_neg] at he'
  rw [mem_ball,dist_zero_right] at hz
  have hd : 2 ≤ (Fintype.card D:ℝ) := by exact_mod_cast h
  linarith

omit [DecidableEq D] in
theorem response_deriv (n : ℕ) :
    deriv (response D n) 1 = (n : ℂ) / Fintype.card D := by
  have hh := ((((hasDerivAt_id' (1:ℂ)).const_add ((Fintype.card D : ℂ) - 1)).div_const
    (Fintype.card D : ℂ)).pow n).deriv
  simp only [sub_add_cancel,div_self card,one_pow,mul_one,← mul_div_assoc] at hh
  exact hh

theorem sharp (n : ℕ) (h : 2 ≤ Fintype.card D) :
    (∑ x, information (fun t => affinity (law (tester D n) 1)
      (law (tester D n) (gate (shift x) (circle t))))) = ENNReal.ofReal n := by
  simp only [gate_affinity,(response_schur n).sharp (response_nonzero h n),response_deriv,
    ← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re,
    sum_const,card_univ,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    mul_div_cancel₀ _ (by positivity)]

end Uniform
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
