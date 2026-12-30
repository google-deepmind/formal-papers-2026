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

public import Papers.quantum_learning_and_measurement.WordSpectralPair
public import Papers.quantum_learning_and_measurement.WordSpectralResponse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A short relative interpolation has the stipulated bandwidth
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
open Real
variable {n : Type} [Fintype n] [DecidableEq n] {U V W Q A B : Mat n}

variable {b : ℝ} {a : n → ℝ}

/-- `along` is given by `U * Q * diagonal (fun j => phase (a j * (t+1/2))) * Qᴴ`. -/
def along (U Q : Mat n) (a : n → ℝ) (t : ℝ) : Mat n :=
  U * Q * diagonal (fun j => phase (a j * (t+1/2))) * Qᴴ

lemma phases (f : n → ℝ) :
    (diagonal fun j => phase (f j))ᴴ * diagonal (fun j => phase (f j)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Complex.conj_mul',phase_abs]
  simp [hij]

lemma along_valid (hu : Uᴴ * U = 1) (hq : Qᴴ * Q = 1) (t : ℝ) :
    (along U Q a t)ᴴ * along U Q a t = 1 := by
  unfold along
  apply multiply (multiply (multiply hu hq) (phases _))
  rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hq]

lemma phase_wave (x t : ℝ) : phase (x * (t+1/2)) = phase (x/2) * wave x t := by
  rw [phase,wave,phase,← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma phase_band {x : ℝ} (h : |b| ≤ x) : Band x (fun t => phase (b * (t+1/2))) := by
  simp_rw [phase_wave]
  exact ((wave_band b).mono h).const_mul _

theorem along_band (h : ∀ j, |a j| ≤ b) (i j : n) :
    Band b (fun t => along U Q a t i j) := by
  unfold along
  apply sum_band
  intro k
  simp only [Matrix.mul_diagonal,mul_right_comm ((U * Q) i k) _ (Qᴴ k j)]
  exact (phase_band (h k)).const_mul _

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
