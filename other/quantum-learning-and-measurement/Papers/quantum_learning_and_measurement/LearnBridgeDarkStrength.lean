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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkScreen

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A larger accuracy scale for a mode with a strong residual
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open scoped Classical in
/-- `enlarged` is given by `√(4*t*u/D)`. -/
def enlarged (t D u : ℝ) := √(4*t*u/D)

open scoped Classical in
theorem Budget.leakage (hb : Budget B h t R D k) : R*h ≤ k*B.κ*t^2 := by
  rcases hb.baseline.eq_or_lt with hh | hh
  · rw [← hh,mul_zero]
    have := B.contrast
    positivity
  linarith [hb.leak hh,mul_pos hb.rate_pos hb.accuracy]

open scoped Classical in
theorem Budget.enlarge (hb : Budget B h t R D k) (hu : t ≤ u) (hq : q ≤ h + u) :
    0 < enlarged t D u ∧ 1 ≤ k*B.κ*enlarged t D u ∧
      B.ρ+q ≤ k*B.κ*(enlarged t D u)^2 := by
  have ht := hb.accuracy
  have hu' := ht.trans_le hu
  have hd := zero_lt_one.trans_le hb.unit
  have hκ := B.contrast
  have hn : 0 ≤ k*B.κ := by positivity
  have he : (enlarged t D u)^2 = 4*t*u/D := Real.sq_sqrt (by positivity)
  refine ⟨by unfold enlarged; positivity,?_,?_⟩
  · have hs : t/D ≤ enlarged t D u := by
      apply le_of_sq_le_sq _ (by unfold enlarged; positivity)
      rw [he]
      field_simp
      linarith [mul_le_mul_of_nonneg_left hb.unit hu'.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hn)
    rw [← mul_div_assoc]
    exact (one_le_div hd).mpr hb.linear
  have h₀ : D*B.ρ ≤ k*B.κ*t*u := by
    refine (mul_le_mul_of_nonneg_right hb.order B.rho_nonneg).trans (hb.noise.trans ?_)
    rw [sq,← mul_assoc]
    gcongr
  have h₁ : D*h ≤ k*B.κ*t*u := by
    refine (mul_le_mul_of_nonneg_right hb.order hb.baseline).trans (hb.leakage.trans ?_)
    rw [sq,← mul_assoc]
    gcongr
  rw [he,← mul_div_assoc]
  apply (le_div_iff₀ hd).mpr
  linarith [mul_le_mul_of_nonneg_right hb.linear hu'.le,mul_le_mul_of_nonneg_left hq hd.le,
    mul_nonneg (mul_nonneg hn ht.le) hu'.le]


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
