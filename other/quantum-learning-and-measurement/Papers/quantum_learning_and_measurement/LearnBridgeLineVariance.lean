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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineSearch

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Small increases of line powers, with and without adaptive changes of setting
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
variable (T : Tuning M G)

open scoped Classical in
/-- `shiftFactor` is given by `(multiplier T)^2 * growth (√M) G / (2*p-1)^2`. -/
def shiftFactor (p : ℝ) := (multiplier T)^2 * growth (√M) G / (2*p-1)^2

open scoped Classical in
theorem shiftFactor_nonneg (p : ℝ) : 0 ≤ shiftFactor T p :=
  div_nonneg (mul_nonneg (sq_nonneg _) (growth_nonneg _ _)) (sq_nonneg _)

open scoped Classical in
theorem Fits.known (hf : Fits i M s G d ε p batches N) (hp : 1 / 2 < p)
    (hn : 0 < n) (ha : 0 < a) (hz : admissible M s (n, a))
    (hz' : admissible M s (n, a + multiplier T * ε)) (he : 0 < ε) :
    a ≤ shiftFactor T p * (N * access d) * ε^2 := by
  obtain ⟨_,P,gap⟩ := hf.compare (fun _ : Unit => ⟨_,hz⟩) (fun _ => ⟨_,hz'⟩)
    (fun _ => separation_same T i hz hz' hn he (by linarith))
  have hδ : 0 < 2*p-1 := by linarith
  have hh := single_pair P hn ha (le_add_of_nonneg_right (mul_pos (multiplier_pos T) he).le)
    hz'.mass (fun _ => Hit.valid _ _ _ _) hδ.le (gap ())
  apply le_of_mul_le_mul_right _ (pow_pos hδ 2)
  refine hh.trans_eq ?_
  unfold shiftFactor
  field_simp
  ring

open scoped Classical in
theorem Fits.many (hf : Fits i M s G d ε p batches N) (hp : 1 / 2 < p)
    (hr : batches ≤ 1) (hu : Located u) (w : I → ℝ) (hz : ∀ j, admissible M s (u j, w j))
    (hz' : ∀ j, admissible M s (u j, w j + multiplier T * ε)) (he : 0 < ε) :
    ∑ j, w j ≤ shiftFactor T p * (N * access d) * ε^2 := by
  obtain ⟨_,P,gap⟩ := hf.compare (fun j => ⟨_,hz j⟩) (fun j => ⟨_,hz' j⟩)
    (fun j => separation_same T i (hz j) (hz' j) (hu.2 j) he (by linarith))
  have hδ : 0 < 2*p-1 := by linarith
  have hh := multiple_pair P hr hu w (fun j => w j + multiplier T * ε)
    (fun j => (hz j).1) (fun _ => le_add_of_nonneg_right (mul_pos (multiplier_pos T) he).le)
    (fun j => (hz' j).mass) (ε := multiplier T * ε) (fun j => by linarith)
    (fun _ => Hit.valid _ _ _ _) hδ.le gap
  apply le_of_mul_le_mul_right _ (pow_pos hδ 2)
  refine hh.trans_eq ?_
  unfold shiftFactor
  field_simp


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
