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

public import Papers.quantum_learning_and_measurement.WordSpectralResponse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choosing a point off a finite unitary spectrum
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
open Real
variable {n : Type} [Fintype n] [DecidableEq n] {U V W Q A B : Mat n}

theorem pole (U : Mat n) : ∃ z : ℂ, ‖z‖ = 1 ∧ IsUnit (z • (1 : Mat n) - U) := by
  let t : ℕ → ℝ := fun j => 1 / (j + 1:ℝ)
  have ht : StrictAnti t := by
    intro j k h
    exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)
  have hb (j : ℕ) : t j ≤ π := by
    have h : t j ≤ 1 := (div_le_self zero_le_one (by simp))
    linarith [Real.pi_gt_three]
  let y (j : ℕ) := Complex.exp ((t j:ℂ)*Complex.I)
  have hinj : Function.Injective y := by
    have h : StrictMono (fun i => (y i).re) := by
      intro i j hij
      simp only [y,Complex.exp_ofReal_mul_I_re]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by unfold t; positivity) (hb i) (ht hij)
    exact fun i j e => h.injective (congrArg Complex.re e)
  obtain ⟨j,hj⟩ := (U.finite_spectrum.preimage hinj.injOn).exists_notMem
  exact ⟨y j,Complex.norm_exp_ofReal_mul_I _,by
    simpa [Set.mem_preimage,spectrum.mem_iff,Algebra.algebraMap_eq_smul_one] using hj⟩

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
