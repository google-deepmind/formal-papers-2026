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

public import Papers.quantum_learning_and_measurement.StopBridgeWindow

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}

variable {H : κ → Mat n} (G : Groups n (Option ι)) (S : Simplex ι)

theorem OffDiagonal.centered (hh : OffDiagonal H) (w : n → ℝ) (k : κ) :
    (pop w * H k).trace = 0 := by
  simp [Matrix.trace,pop,Matrix.diagonal_mul,hh.hollow]

theorem OffDiagonal.separate (hh : OffDiagonal H) (w z : n → ℝ) (k : κ) :
    (pop w * (H k * pop z)).trace = 0 ∧ (pop w * (pop z * H k)).trace = 0 := by
  simp [Matrix.trace,pop,Matrix.diagonal_mul,Matrix.mul_diagonal,hh.hollow]

theorem OffDiagonal.split (hh : OffDiagonal H) :
    gram (pop G.w) (Sum.elim H (diagFamily G S)) =
      Matrix.fromBlocks (gram (pop G.w) H) 0 0 (1 : Mat ι) := by
  ext (i|i) (j|j)
  · rfl
  · exact (hh.separate _ _ _).1
  · exact (hh.separate _ _ _).2
  exact Matrix.ext_iff.mpr (diag_gram G S) i j

theorem OffDiagonal.combine [Nonempty n] (hh : OffDiagonal H) :
    Suitable (purify G.w) (Sum.elim H (diagFamily G S)) := by
  obtain ⟨hc,hd,he⟩ := G.state
  constructor
  · rwa [he]
  · rwa [he]
  · rintro (i|i)
    · exact hh.hermitian i
    exact pop_hermitian _
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,hh.balanced,diag_balance,← add_smul,
      Fintype.card_sum,Nat.cast_add]
  · rintro (i|i) <;> rw [he]
    · exact hh.centered _ i
    exact diag_center G S i
  rw [he,hh.split G S]
  exact (hh.window G).sum one_window

theorem OffDiagonal.complete [Nonempty n] (hh : OffDiagonal H)
    (hc : Fintype.card κ + v = t) (hv : v < Fintype.card n) :
    ∃ (C : Mat n) (X : Fin t → Mat n), Suitable C X := by
  obtain ⟨G⟩ := groups_exist (ι:=Option (Fin v)) (n:=n)
    (by rw [Fintype.card_option,Fintype.card_fin]; exact hv)
  obtain ⟨S⟩ := simplex_exists (Fin v)
  have he : Fintype.card (Fin t) = Fintype.card (κ ⊕ Fin v) := by simp [hc]
  exact ⟨_,_,(hh.combine G S).relabel (Fintype.equivOfCardEq he)⟩

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
