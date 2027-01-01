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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqTracked

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pointwise convergence for a fixed terminal operation
-/

open MeasureTheory Filter Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Subsequence
open Calibration.Subsequence Mesh

universe u
variable {T a : ℝ} {p q : ℕ} {X : Type*} {M : X → Device.{u} a} {z : ℕ → X}

open Stationary.Boson (divisor shrink shrink_small shrink_cancel)
open Stationary.Boson.Dilation (Cell Register store recover)
open Probe Setting Readout Volterra Joint Feedback
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {l b t r c : ℝ}
variable {v : ∀ x, Joint (M x).E H}

omit [CompleteSpace H] [CompleteSpace F] in
open scoped Classical in
theorem rescale (W : H →L[ℂ] F) (x : Joint E H) :
    ‖send W x‖^2 = divisor W ^ 2 * ‖send (shrink W) x‖^2 := by
  have h : send W x = (divisor W : ℂ) • send (shrink W) x := by
    have he : W = (divisor W : ℂ) • shrink W :=
      ContinuousLinearMap.ext fun y => (shrink_cancel W y).symm
    change sendL W x = (divisor W : ℂ) • sendL (shrink W) x
    conv_lhs => rw [he,map_smul]
    rfl
  rw [h,norm_smul,Complex.norm_real,Real.norm_of_nonneg
    (Stationary.Boson.divisor_pos W).le,mul_pow]

omit [CompleteSpace H] [CompleteSpace F] in
open scoped Classical in
theorem Tracked.fixed (h : Tracked M T v) (hm : Moments T M z)
    (ha : 0 < a) (ht : 0 ≤ T) (W : H →L[ℂ] F) :
    CauchySeq (fun n => ‖send W (v (z n))‖ ^ 2) := by
  obtain ⟨L,nL,iL,cL,dL,S,B,hv⟩ := h
  let V := W.comp B
  let R : Trial := { H := L, G := F, setting := ⟨S,shrink V,shrink_small V⟩ }
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (hm.trial ha ht R)
  have he (n) : ‖send W (v (z n))‖ ^ 2 = divisor V^2 * R.read T (M (z n)).bath := by
    rw [hv _,send_comp,rescale,Trial.read,R.setting.born_mass _ ha.le ht]
    rfl
  simp_rw [he]
  exact ((tendsto_const_nhds (x := divisor V^2)).mul hx).cauchySeq


end Subsequence
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
