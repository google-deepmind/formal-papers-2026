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

public import Papers.quantum_learning_and_measurement.OrderPairDiagonal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One and two calls can be used in parallel for independently chosen parameters
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {n Ω : Type} [Fintype n] [DecidableEq n] [Fintype Ω]

theorem diagonal_readout {E : Ω → Mat n} (h : ∀ i, (E i).PosSemidef)
    (ht : (∑ i, E i).trace = 1) (hd : ∀ i j, i ≠ j → (∑ y, E y) i j = 0) :
    ∃ v M, Prepared v ∧ Observable M ∧ ∀ y (R : Mat n),
      (M y * (diagonal v * R * (diagonal v)ᴴ)).trace = (E y * R).trace := by
  have hh : Nonempty Ω := by
    by_contra! h'
    simp at ht
  obtain ⟨v,hv,he⟩ := matrix_normal _ (Matrix.posSemidef_sum _ (fun y _ => h y)) ht hd
  obtain ⟨M,hM,hg⟩ := realizes_all h he
  exact ⟨v,M,hv,hM,hg⟩

theorem both_sum (E : Ω → Mat PairIx) : ∑ i, both (E i) = both (∑ i, E i) := by
  ext i j
  simp only [both,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.submatrix_apply,
    Matrix.transpose_apply,Finset.smul_sum,← Finset.sum_add_distrib]

theorem two_trace {F : Mat PairIx} (n : twoNormal F) : F.trace = 1 := by
  have e := pair_cancel n 0 0
  simpa [Matrix.trace,pairEv,Fin.sum_univ_four,pick,code,topBit,botBit,place,high,mid,offset]
    using e

theorem two_calls (E : Ω → Mat PairIx) (p : ∀ y, (E y).PosSemidef)
    (n : twoNormal (∑ y, E y)) :
    ∃ (v : PairIx → ℂ) (M : Ω → Mat PairIx), Prepared v ∧ Observable M ∧
      ∀ y (x z : ℂ), (M y * (diagonal v * pairState x z * (diagonal v)ᴴ)).trace =
        (E y * pairState x z).trace := by
  have h₂ : twoNormal (∑ y, both (E y)) := by
    intro x z hx hz
    rw [both_sum,both_trace,n x z hx hz]
  have hd : ∀ i j, i ≠ j → (∑ y, both (E y)) i j = 0 := by
    rw [both_sum]
    exact pair_diagonal n
  obtain ⟨v,M,hv,hM,he⟩ := diagonal_readout (fun y => both_positive (p y))
    (two_trace h₂) hd
  exact ⟨v,M,hv,hM,fun y x z => (he y _).trans (both_trace (E y) x z)⟩

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
