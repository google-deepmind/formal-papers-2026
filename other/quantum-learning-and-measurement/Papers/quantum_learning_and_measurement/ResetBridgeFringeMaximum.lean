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

public import Papers.quantum_learning_and_measurement.ResetBridgeFringeMetric

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact maximum over equatorial quadratures
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Fringe

variable {z u w : ℂ}


theorem metric_gap (hz : ‖z‖ < 1) (u w : ℂ) :
    value z u * variance z w - (w*u).re^2 =
      (1-‖z‖^2) * (w*conj (normal z u)).im^2 := by
  rw [← weighted hz,mul_comm,← normal_identity hz]
  exact determinant z w (normal z u)

theorem metric_bound (hz : ‖z‖ < 1) (u w : ℂ) :
    (w*u).re^2 ≤ value z u * variance z w := by
  rw [← sub_nonneg,metric_gap hz]
  exact mul_nonneg (positive_gap hz).le (sq_nonneg _)

theorem value_nonneg (hz : ‖z‖ < 1) (u : ℂ) : 0 ≤ value z u :=
  add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (positive_gap hz).le)

theorem value_controls (hz : ‖z‖ < 1) (u : ℂ) : Controls z u (√(value z u)) := by
  intro w
  rw [Real.sq_sqrt (value_nonneg hz u)]
  exact metric_bound hz u w

lemma unit_line (g : ℂ) : ∃ w : ℂ, ‖w‖ = 1 ∧ (w*conj g).im = 0 := by
  obtain ⟨w,hw,he⟩ := Phase.align (conj g)
  have hn := congrArg norm hw
  rw [norm_mul,Complex.norm_conj,norm_one] at hn
  exact ⟨w,by nlinarith only [hn,norm_nonneg w],by rw [he,Complex.ofReal_im]⟩

theorem optimum (hz : ‖z‖ < 1) (u : ℂ) :
    IsGreatest (quotient z u '' {w | ‖w‖ = 1}) (value z u) := by
  constructor
  · obtain ⟨w,hw,he⟩ := unit_line (normal z u)
    have h := metric_gap hz u w
    rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_eq_zero,variance,hw,one_pow] at h
    exact ⟨w,hw,(div_eq_iff (positive_denominator hz hw).ne').mpr h.symm⟩
  · rintro _ ⟨w,hw,rfl⟩
    have h := metric_bound hz u w
    change ‖w‖ = 1 at hw
    rw [variance,hw,one_pow] at h
    exact (div_le_iff₀ (positive_denominator hz hw)).mpr h

theorem measurement_bound {Ω : Type} [Fintype Ω] {E : Ω → Mat Q}
    (hz : ‖z‖ < 1) (u : ℂ) (he : ∀ i, (E i).PosSemidef) (ht : ∑ i, E i = 1) :
    oneFisher E (state z) (differential u) ≤ value z u :=
  (povm_bound hz.le (value_controls hz u) he ht).trans_eq (Real.sq_sqrt (value_nonneg hz u))

end QuantumLearning.GuardedPhase.Fringe

end

end Papers.quantum_learning_and_measurement
