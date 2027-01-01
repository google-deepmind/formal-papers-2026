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

public import Papers.quantum_learning_and_measurement.ReceiverSkyReadoutTree

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! S55. Measure the qubit after each call and take a majority vote. -/

noncomputable section
namespace QuantumLearning.PaperWitness.Recorded

open QuantumLearning.Receiver.Decision QuantumLearning.Receiver.Decision.Sky

/-- The two parts of the input receive eigenvalues 1 and z, respectively. -/
def probe (z : ℂ) : Qubit := ket splitFactor 0 + z • ket 0 splitFactor

/-- Mix the two arms, then measure in the computational basis. -/
def read (i : Fin 2) : Qubit →ₗ[ℂ] ℂ where
  toFun x := (plusMinus x) i
  map_add' x y := by rw [map_add, PiLp.add_apply]
  map_smul' r x := by rw [map_smul, PiLp.smul_apply]; rfl

theorem probe_form (z : ℂ) : probe z = ket splitFactor (z * splitFactor) := by
  apply qubit_ext <;> simp [probe, ket_zero, ket_one]

theorem normalized {z : ℂ} (hz : ‖z‖ = 1) : ‖probe z‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [probe_form, qubit_norm, ket_zero, ket_one, norm_mul, hz, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, split_sq]
  norm_num

theorem complete (z : ℂ) (hz : ‖z‖ = 1) : ∑ i, ‖read i (probe z)‖ ^ 2 = 1 := by
  change ∑ i, ‖(plusMinus (probe z)) i‖ ^ 2 = 1
  rw [← EuclideanSpace.norm_sq_eq, pm_norm, normalized hz, one_pow]

theorem chance {z : ℂ} (hz : ‖z‖ = 1) :
    ‖read 0 (probe z)‖ ^ 2 = (1 + z.re) / 2 := by
  change ‖(plusMinus (probe z)) 0‖ ^ 2 = _
  rw [output_cross _ (normalized hz), probe_form, ket_zero, ket_one,
    Complex.conj_ofReal, mul_assoc, ← Complex.ofReal_mul, ← sq, split_sq, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- A fresh readout selects one of two continuations. -/
def fork (f g : ℂ → ℝ) (z : ℂ) := ∑ i, ‖read i (probe z)‖ ^ 2 * ![f, g] i z

theorem branch {n : ℕ} {f g : ℂ → ℝ} (hf : readoutTree n f) (hg : readoutTree n g) :
    readoutTree (n + 1) (fork f g) := by
  refine readoutTree.call (ket splitFactor 0) (ket 0 splitFactor) read ![f, g] complete ?_
  intro i
  fin_cases i
  · exact hf
  · exact hg

theorem step (f g : ℂ → ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    fork f g z = (1 + z.re) / 2 * f z + (1 - (1 + z.re) / 2) * g z := by
  have ht := complete z hz
  rw [Fin.sum_univ_two, chance hz] at ht
  rw [fork, Fin.sum_univ_two, chance hz, show ‖read 1 (probe z)‖ ^ 2 =
    1 - (1 + z.re) / 2 by linarith only [ht]]
  rfl

/-- The last decision is determined by at least two votes for the first arc. -/
def majority : ℂ → ℝ :=
  let yes : ℂ → ℝ := fun _ => 1
  let no : ℂ → ℝ := fun _ => 0
  let tie := fork yes no
  fork (fork (fork yes yes) tie) (fork tie (fork no no))

theorem tree : readoutTree 3 majority := by
  have hy := readoutTree.decide 1 zero_le_one le_rfl
  have hn := readoutTree.decide 0 le_rfl zero_le_one
  exact branch (branch (branch hy hy) (branch hy hn)) (branch (branch hy hn) (branch hn hn))

theorem tally {z : ℂ} (hz : ‖z‖ = 1) : majority z = vote3 ((1 + z.re) / 2) := by
  simp only [majority, step _ _ hz, vote3]
  ring

theorem increasing {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    vote3 x ≤ vote3 y := by
  have han := sub_nonneg.mpr hxy
  have hbn := sub_nonneg.mpr hy
  have hcn := sub_nonneg.mpr (hxy.trans hy)
  have hyd := hx.trans hxy
  rw [← sub_nonneg, show vote3 y - vote3 x = (y - x) *
    (2*x*(1-x) + 2*y*(1-y) + y*(1-x) + x*(1-y)) by unfold vote3; ring]
  positivity

theorem votes : separatesArcs splitFactor majority (vote3 ((1 + splitFactor) / 2)) := by
  intro z w hz hw ha hb
  have ha₀ : 0 ≤ (1 + splitFactor) / 2 := by linarith only [quarter_cos.1]
  have h₁ := increasing ha₀ (show (1 + splitFactor) / 2 ≤ (1 + z.re) / 2 by linarith)
    (by linarith only [Complex.re_le_norm z, hz])
  have h₂ := increasing ha₀ (show (1 + splitFactor) / 2 ≤ (1 - w.re) / 2 by linarith)
    (by linarith only [neg_le_abs w.re, Complex.abs_re_le_norm w, hw])
  rw [tally hz, tally hw, show 1 - vote3 ((1 + w.re) / 2) = vote3 ((1 - w.re) / 2) by
    unfold vote3; ring]
  linarith only [h₁, h₂]

/-- A three-call tree with a guarantee above 94.19% meets both classical bounds. -/
theorem example_three :
    ∃ (P Q : ℂ → ℝ) (p : ℝ), readoutTree 3 P ∧ classicalRecord 3 Q ∧
      (∀ z : ℂ, ‖z‖ = 1 → Q z = P z) ∧ separatesArcs splitFactor P p ∧
      separatesArcs splitFactor Q p ∧ 0.9419 < p ∧ p ≤ 1/2 + Real.sqrt 14/8 ∧
      1 - arcValue splitFactor < (1 - 0.325) * (1 - p) := by
  obtain ⟨Q, hQ, he⟩ := extend_tree tree
  refine ⟨majority, Q, _, tree, hQ, he, votes, ?_, ?_, adaptive_readout_bound tree votes⟩
  · intro z w hz hw ha hb
    rw [he z hz, he w hw]
    exact votes z w hz hw ha hb
  · exact lt_trans (by norm_num) quarter_probabilities.2.1.1

end QuantumLearning.PaperWitness.Recorded
end
end Papers.quantum_learning_and_measurement
