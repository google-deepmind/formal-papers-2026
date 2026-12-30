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

public import Papers.quantum_learning_and_measurement.VectorPulse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite Kraus instruments and averaging across histories

The outcome alphabet may depend on every previous outcome. The identity
for the sum of squared norms is the completeness condition on amplitudes.
The constructor below derives it from the usual adjoint identity.
-/

noncomputable section
namespace Phase.VectorMemory
open scoped InnerProductSpace

/-- Fields of `Instrument` for finite Kraus instruments and averaging across histories: `op`,
`complete`. -/
structure Instrument (E F B : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype B] where
  /-- `Instrument.op` has type `B → E →L[ℂ] F`. -/
  op : B → E →L[ℂ] F
  /-- `Instrument.complete` has type `∀ x, ∑ b, ‖op b x‖ ^ 2 = ‖x‖ ^ 2`. -/
  complete : ∀ x, ∑ b, ‖op b x‖ ^ 2 = ‖x‖ ^ 2

variable {p k m : ℕ} {B H E F : Type*} [Fintype B] [Fintype H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem adjoint_kraus_complete [CompleteSpace E] [CompleteSpace F] (A : B → E →L[ℂ] F)
    (h : ∑ b, (ContinuousLinearMap.adjoint (A b)).comp (A b) = ContinuousLinearMap.id ℂ E)
    (x : E) : ∑ b, ‖A b x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hh := congrArg (ContinuousLinearMap.apply ℂ E x) h
  rw [map_sum, ContinuousLinearMap.apply_apply, ContinuousLinearMap.id_apply] at hh
  have hi := congrArg (inner ℂ x) hh
  simp only [inner_sum, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at hi
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  exact hi

/-- `Instrument.ofKraus` is given by `⟨A, adjoint_kraus_complete A h⟩`. -/
def Instrument.ofKraus [CompleteSpace E] [CompleteSpace F] (A : B → E →L[ℂ] F)
    (h : ∑ b, (ContinuousLinearMap.adjoint (A b)).comp (A b) = ContinuousLinearMap.id ℂ E) :
    Instrument E F B := ⟨A, adjoint_kraus_complete A h⟩

/-- A parameter-independent instrument can only decrease the total
derivative energy after independent phase minimization. -/
theorem instrument_budget (A : Instrument E F B) (x : E) (y : Fin p → E) :
    ∑ b, budget (A.op b x) (fun i => A.op b (y i)) ≤ budget x y := by
  unfold budget
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← A.complete (phaseTangent x (y i))]
  refine Finset.sum_le_sum fun b _ => ?_
  conv_rhs => rw [phaseTangent, map_sub, map_smul]
  exact tangent_min _ _ _

/-- Weighted averaging of the square-root gain. A null branch needs no
special case and contributes no interference. -/
lemma sum_interference (r s : H → ℝ) (hr : ∀ h, 0 ≤ r h) (hs : ∀ h, 0 ≤ s h)
    (ht : ∑ h, r h = 1) (k : ℕ) :
    ∑ h, Real.sqrt (k * r h * s h) ≤ Real.sqrt (k * ∑ h, s h) := by
  have hkr (h : H) : 0 ≤ (k : ℝ) * r h := mul_nonneg (Nat.cast_nonneg _) (hr h)
  have hh := Real.sum_sqrt_mul_sqrt_le Finset.univ hkr hs
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun h _ => hkr h), ← Finset.mul_sum, ht,
    mul_one] at hh
  simp_rw [Real.sqrt_mul (hkr _)]
  exact hh

theorem sum_growth (r s : H → ℝ) (hr : ∀ h, 0 ≤ r h) (hs : ∀ h, 0 ≤ s h)
    (ht : ∑ h, r h = 1) (hu : ∑ h, s h ≤ f p k m) :
    ∑ h, (s h + p * r h + 2 * Real.sqrt (k * r h * s h)) ≤ f p k (m+1) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ht, mul_one,
    ← Finset.mul_sum, f_succ]
  have hv := sum_interference r s hr hs ht k
  exact add_le_add (add_le_add_left hu _) (mul_le_mul_of_nonneg_left
    (hv.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)))) (by norm_num))

end Phase.VectorMemory
end

end Papers.quantum_learning_and_measurement
