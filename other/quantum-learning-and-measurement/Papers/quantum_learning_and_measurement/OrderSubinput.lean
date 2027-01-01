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

public import Papers.quantum_learning_and_measurement.OrderTwoParts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Subnormalized inputs and isometries for a coherent circuit
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


open QuantumLearning.CombFactor
variable {n : Type} [Fintype n] [DecidableEq n]
theorem matrix_weight (M : Mat n) (p : M.PosSemidef)
    (hd : ∀ i j, i ≠ j → M i j = 0) :
    ∃ v : n → ℂ, (∑ i, conj (v i)*v i) = M.trace ∧ (diagonal v)ᴴ * diagonal v = M := by
  classical
  let v := fun i => (Real.sqrt (M i i).re : ℂ)
  have h (i : n) : conj (v i)*v i = M i i := by
    have hi : 0 ≤ (M i i).re ∧ 0 = (M i i).im := Complex.nonneg_iff.mp p.diag_nonneg
    rw [show v i = (Real.sqrt (M i i).re:ℂ) from rfl,
      Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt hi.1]
    exact Complex.ext rfl hi.2
  refine ⟨v,?_,?_⟩
  · simp_rw [h]
    rfl
  · ext i j
    rw [diagonal_conjTranspose,diagonal_mul_diagonal]
    by_cases e : i = j
    · subst j
      rw [diagonal_apply_eq]
      exact h i
    · rw [diagonal_apply_ne _ e, hd i j e]


theorem branch_input {F : CM} (p : F.PosSemidef) (t : Ready F) :
    ∃ (v : PairIx → ℂ) (U : Matrix Lab PairIx ℂ), Isometric U ∧
      (∑ i, conj (v i)*v i) = F.trace ∧
      (lastRows v U)ᴴ * lastRows v U = F := by
  obtain ⟨l,r⟩ := t
  obtain ⟨v,hv,hd⟩ := matrix_weight (layers F)
    (Matrix.posSemidef_sum _ (fun z _ => p.submatrix (place z))) r
  rw [trace_layers] at hv
  choose W hw using fun z => square_factor (p.submatrix (place z))
  obtain ⟨R,hr⟩ := QuantumLearning.Reset.Ports.pad (D:=Bit) (n:=PairIx)
  have hg : (diagonal v)ᴴ * diagonal v = (listMatrix W)ᴴ * listMatrix W := by
    rw [hd,layers,list_gram]
    exact Finset.sum_congr rfl fun z _ => (hw z).symm
  obtain ⟨U,hu,he⟩ := gramIsoEmbedding _ _ R hr hg
  refine ⟨v,U,hu,hv,?_⟩
  rw [lastRows,he]
  change (routed W)ᴴ * routed W = F
  ext i j
  rw [routed_gram]
  by_cases e : low i = low j
  · rw [ite_eq_left e, hw, Matrix.submatrix_apply, pack,e,pack]
  · rw [ite_eq_right e,l _ _ e]


end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
