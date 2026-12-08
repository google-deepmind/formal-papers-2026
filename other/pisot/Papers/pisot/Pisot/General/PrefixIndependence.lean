/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

public section

noncomputable section
open Module Set Submodule

namespace Papers.pisot.Pisot.General.Cyclicity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Starting with a nonzero vector, each next vector outside the span
of the independent prefix extends it by one up to the prescribed length. -/
theorem independent_prefix_of_no_next_mem (P : ℕ → V) (m : ℕ) (h0 : P 0 ≠ 0)
    (hnext : ∀ r, 0 < r → r < m → LinearIndependent K (fun j : Fin r => P j.val) →
      P r ∉ span K (Set.range fun j : Fin r => P j.val)) :
    LinearIndependent K (fun j : Fin m => P j.val) := by
  have hi (n : ℕ) : n ≤ m → LinearIndependent K (fun j : Fin n => P j.val) := by
    induction n with
    | zero =>
      intro _
      exact Fintype.linearIndependent_iff.mpr fun _ _ j => Fin.elim0 j
    | succ n ih =>
      intro hn
      apply linearIndependent_finSucc'.mpr
      have h := ih (Nat.le_of_succ_le hn)
      refine ⟨h, ?_⟩
      change P n ∉ span K (Set.range fun j : Fin n => P j.val)
      by_cases hz : n = 0
      · subst n
        simpa using h0
      · exact hnext n (Nat.pos_of_ne_zero hz) hn h
  exact hi m le_rfl

/-- The right number of independent closed vectors spans the kernel. -/
theorem span_eq_kernel_of_independent [FiniteDimensional K V] (b : V →ₗ[K] K) (hb : b ≠ 0)
    {n : ℕ} (hn : n = finrank K V - 1) (v : Fin n → V)
    (hi : LinearIndependent K v) (hclosed : ∀ i, v i ∈ LinearMap.ker b) :
    span K (Set.range v) = LinearMap.ker b := by
  apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.range_subset_iff.mpr hclosed))
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hb
  rw [finrank_span_eq_card hi, Fintype.card_fin, hn]
  omega

end Papers.pisot.Pisot.General.Cyclicity
