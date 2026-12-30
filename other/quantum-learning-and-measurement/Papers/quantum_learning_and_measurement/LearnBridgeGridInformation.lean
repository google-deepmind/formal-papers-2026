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

public import Papers.quantum_learning_and_measurement.LearnBridgeOperationalPacking

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Passing from the integer packing to the physical frequency width uniformly in depth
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
/-- `ratio` is given by `2 * spacing T s`. -/
def ratio (T : Tuning M G) (s : ℝ) := 2 * spacing T s

open scoped Classical in
theorem ratio_one (T : Tuning M G) (s : ℝ) : 1 ≤ ratio T s := by
  unfold ratio
  linarith [spacing_one T s]

open scoped Classical in
/-- `gridCost` is given by `137 * (baseFactor G / (2*p-1)^2 + forwardFactor G)`. -/
def gridCost (G p : ℝ) := 137 * (baseFactor G / (2*p-1)^2 + forwardFactor G)

open scoped Classical in
theorem gridCost_nonneg (G p : ℝ) : 0 ≤ gridCost G p := by
  have h₁ := movement_nonneg G
  have h₂ := penalty_nonneg G
  have h₃ := forwardFactor_pos G
  unfold gridCost baseFactor
  positivity

open scoped Classical in
/-- `widthCost` is given by `ratio T s * (1 + Real.log (ratio T s)) * gridCost G p`. -/
def widthCost (T : Tuning M G) (s p : ℝ) :=
  ratio T s * (1 + Real.log (ratio T s)) * gridCost G p

open scoped Classical in
theorem widthCost_nonneg (T : Tuning M G) (s p : ℝ) : 0 ≤ widthCost T s p := by
  have h₁ := ratio_one T s
  have h₂ := Real.log_nonneg h₁
  have h₃ := gridCost_nonneg G p
  unfold widthCost
  positivity

variable (h : Packing T s ε J)
    (hf : Restricted i M s G (some B) ε p (batches + 1) N) (hp : 1 / 2 < p) (hb : 0 < B.b)
include h hf hp hb

open scoped Classical in
theorem grid_information :
    depth (batches+1) (J:ℝ) * J ≤ gridCost G p * (N * infoScale (multiplier T * ε) B) := by
  have := h.nonempty
  have hi := hf.identify T hp.le (grid_located J) h.lines h.accuracy le_rfl h.unit hb
  have ha := hf.absorb T hp.le h.mass.le (grid_located J) h.lines h.accuracy le_rfl h.unit hb
  rw [Fintype.card_fin] at hi ha
  have hδ : 0 < 2*p-1 := by linarith
  have hh : (J:ℝ) ≤ baseFactor G / (2*p-1)^2 * (N * infoScale (multiplier T * ε) B) := by
    field_simp
    linarith
  unfold gridCost
  linarith only [hi,hh]

open scoped Classical in
theorem width_information :
    depth (batches+1) (extent s ε) * extent s ε ≤
      widthCost T s p * (N * infoScale (multiplier T * ε) B) := by
  have ht := ratio_one T s
  have hlog := Real.log_nonneg ht
  have hc := depth_one (batches+1) h.card
  have hd := depth_one (batches+1) h.width
  have hj := depth_factor h.width h.card ht h.size batches
  have hd' : depth (batches+1) (extent s ε) ≤ (1+Real.log (ratio T s)) * depth (batches+1) J :=
    by nlinarith only [hj,hlog,hc]
  have he : extent s ε ≤ ratio T s * J := h.size
  refine (mul_le_mul hd' he (zero_le_one.trans h.width)
    (zero_le_one.trans (hd.trans hd'))).trans ?_
  refine le_trans (le_of_eq (by ring :
    (1+Real.log (ratio T s)) * depth (batches+1) J * (ratio T s * J) =
    ratio T s * (1+Real.log (ratio T s)) * (depth (batches+1) J * J))) ?_
  rw [widthCost,mul_assoc _ (gridCost _ _)]
  exact mul_le_mul_of_nonneg_left (grid_information h hf hp hb) (by positivity)


end Visible
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
