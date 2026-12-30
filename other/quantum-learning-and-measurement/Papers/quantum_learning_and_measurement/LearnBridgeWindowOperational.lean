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

public import Papers.quantum_learning_and_measurement.LearnBridgeWindowDual
public import Papers.quantum_learning_and_measurement.LearnBridgeFockEquivalence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The matrix sequence norm controls actual receivers for every finite exponent
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dual
namespace Window

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℕ} {a b M d u : ℝ} {F U : ℝ → ℂ} {f g : ℝ → E}
    {q r : ℤ → ℂ} {s : Finset ℤ}
variable {h c : ℝ}

open Wick
variable {ι : Type} [Fintype ι] (P Q : Spectrum ι M)

/-- `differences` is given by `P.mode i j n - Q.mode i j n`. -/
def differences (i j : ι) (n : ℤ) := P.mode i j n - Q.mode i j n

/-- `costAll` is given by `∑ i, ∑ j, total (differences P Q i j) h`. -/
def costAll (h : ℝ) := ∑ i, ∑ j, total (differences P Q i j) h

/-- `priceAll` is given by `(costAll P Q h)^h⁻¹`. -/
def priceAll (h : ℝ) := (costAll P Q h)^h⁻¹

theorem cost_nonneg (h : ℝ) : 0 ≤ costAll P Q h :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => total_nonneg _ _

theorem price_nonneg (h : ℝ) : 0 ≤ priceAll P Q h :=
  Real.rpow_nonneg (cost_nonneg P Q h) _

theorem costs (hh : 1 ≤ h) (i j : ι) : Summable (power (differences P Q i j) h) := by
  refine raise_summable zero_lt_one hh ?_
  simpa only [show power (differences P Q i j) 1 = (fun n => ‖P.mode i j n - Q.mode i j n‖) by
    funext n
    simp [power,differences]] using ((P.mode_summable i j).sub (Q.mode_summable i j)).norm

theorem close (hh : 1 ≤ h) : P.Close Q ⌈h⌉₊ (priceAll P Q h) := by
  intro i j
  have hh' : 0 < h := zero_lt_one.trans_le hh
  refine ceil_price hh' (price_nonneg _ _ _) (costs P Q hh i j) ?_
  rw [priceAll,Real.rpow_inv_rpow (cost_nonneg _ _ _) hh'.ne']
  exact (single_le_sum (f := fun j => total (differences P Q i j) h)
    (fun _ _ => total_nonneg _ _) (mem_univ j)).trans (single_le_sum
      (f := fun i => ∑ j, total (differences P Q i j) h)
      (fun _ _ => sum_nonneg fun _ _ => total_nonneg _ _) (mem_univ i))

theorem real_exponent (G : ℝ) (hh : 1 ≤ h) :
    During.distance G P Q ≤ Receiver.scale ⌈h⌉₊ M G * priceAll P Q h := by
  rw [Boson.distance_exact]
  exact (eventDistance_le _ _ _).trans
    (metric_four G (close P Q hh) (Nat.ceil_pos.mpr (zero_lt_one.trans_le hh)) (price_nonneg _ _ _))

theorem four (G : ℝ) :
    During.distance G P Q ≤ Receiver.scale 4 M G *
      (∑ i, ∑ j, ∑' n, ‖P.mode i j n - Q.mode i j n‖^4)^((1:ℝ)/4) := by
  simpa [priceAll,costAll,total,power,differences,one_div] using
    real_exponent P Q G (h := 4) (by norm_num)


end Window
end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
