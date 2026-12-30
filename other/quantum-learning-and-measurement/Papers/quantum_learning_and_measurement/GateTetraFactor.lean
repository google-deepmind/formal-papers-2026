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

public import Papers.quantum_learning_and_measurement.GateTetraTable

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive matrices from integer weighted sums of squares
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {n k : Type} [Fintype k] [DecidableEq k]

/-- `ofInt` is given by `Matrix.of fun i j => (A i j : ℂ)`. -/
def ofInt (A : n → n → ℤ) : Mat n := Matrix.of fun i j => (A i j : ℂ)

omit [DecidableEq k] in
lemma factor (A : n → n → ℤ) (L : k → n → ℤ) (d : k → ℤ) (c : ℤ)
    (hc : 0 < c) (hd : ∀ i, 0 ≤ d i)
    (he : ∀ i j, ∑ l, L l i * d l * L l j = c * A i j) :
    (ofInt A).PosSemidef := by
  classical
  let M : Matrix n k ℂ := Matrix.of fun i l => (L l i : ℂ)
  have h : (diagonal (fun l => (d l : ℂ))).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro l
    exact_mod_cast hd l
  have ht : M * diagonal (fun l => (d l : ℂ)) * Mᴴ = (c:ℂ) • ofInt A := by
    ext i j
    simp only [M,Matrix.mul_apply (N := Mᴴ),Matrix.mul_diagonal,conjTranspose_apply,
      Matrix.of_apply,Complex.star_def,map_intCast,Matrix.smul_apply,smul_eq_mul,ofInt]
    exact_mod_cast he i j
  have hp := h.mul_mul_conjTranspose_same M
  rw [ht] at hp
  have hn : (0:ℂ) < c := by exact_mod_cast hc
  have ho := hp.smul (inv_nonneg.mpr hn.le)
  rwa [inv_smul_smul₀ hn.ne'] at ho

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
