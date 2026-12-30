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

public import Papers.quantum_learning_and_measurement.LearnBridgeGridInformation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The detector-dependent additional search term, including zero background
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

open Bands Spectrum Wick

open Wick.Readout
variable {i : ι} {z z' : Line}
variable {J : ℕ} {T : Tuning M G} {c : ℝ}

namespace Visible
open Packing

open scoped Classical in
/-- `overhead` is given by `depth j L / Real.log (1+ε/ρ)`. -/
def overhead (ρ ε L : ℝ) (j : ℕ) := depth j L / Real.log (1+ε/ρ)

open scoped Classical in
theorem overhead_zero (ε L : ℝ) (j : ℕ) : overhead 0 ε L j = 0 := by simp [overhead]

open scoped Classical in
theorem overhead_nonneg {ρ L : ℝ} (hρ : 0 ≤ ρ) (he : 0 ≤ ε) (hL : 1 ≤ L) (j : ℕ) :
    0 ≤ overhead ρ ε L j :=
  div_nonneg (zero_le_one.trans (depth_one _ hL))
    (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg he hρ)))

open scoped Classical in
/-- `extraCost` is given by `widthCost T s p * multiplier T * (1+multiplier T)`. -/
def extraCost (T : Tuning M G) (s p : ℝ) :=
  widthCost T s p * multiplier T * (1+multiplier T)

open scoped Classical in
theorem extraCost_nonneg (T : Tuning M G) (s p : ℝ) : 0 ≤ extraCost T s p := by
  have h₁ := multiplier_pos T
  have h₂ := widthCost_nonneg T s p
  unfold extraCost
  positivity

open scoped Classical in
theorem information_scale (T : Tuning M G) (B : BinaryDevice) (he : 0 ≤ ε) :
    infoScale (multiplier T * ε) B ≤
      multiplier T * (1+multiplier T) * (B.κ * ε * Real.log (1+ε/B.ρ)) := by
  have hm := multiplier_pos T
  have hk := B.contrast
  unfold infoScale
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (Info.log_scale hm.le (div_nonneg he B.rho_nonneg))
    (by positivity : 0 ≤ B.κ * (multiplier T * ε))).trans_eq (by ring)

open scoped Classical in
theorem extra (h : Packing T s ε J)
    (hf : Restricted i M s G (some B) ε p (batches + 1) N) (hp : 1 / 2 < p) :
    extent s ε / ε * overhead B.ρ ε (extent s ε) (batches+1) ≤
      extraCost T s p * (N * B.κ) := by
  have hk := B.contrast
  have hc := extraCost_nonneg T s p
  rcases B.lower.eq_or_lt with h₀ | hb
  · have hz : B.ρ = 0 := by simp [BinaryDevice.ρ,← h₀]
    rw [hz,overhead_zero,mul_zero]
    positivity
  have he := h.accuracy
  have hlog : 0 < Real.log (1+ε/B.ρ) :=
    Real.log_pos (lt_add_of_pos_right _ (div_pos he (B.rho_pos hb)))
  have hv := (width_information h hf hp hb).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (information_scale T B he.le) (Nat.cast_nonneg _))
    (widthCost_nonneg _ _ _))
  unfold overhead
  rw [← mul_div_assoc,div_le_iff₀ hlog,div_mul_eq_mul_div,div_le_iff₀ he,mul_comm (extent s ε)]
  exact hv.trans_eq (by unfold extraCost; ring)


end Visible
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
