/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierAnalyticSubordinationWords
import Mathlib.Tactic.NormNum



namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierAnalyticSubordination

theorem Matching.membership_across_edge (m : Matching) (i : ℤ) (K : Submodule ℂ Vertices)
    (invariant : ∀ x ∈ K, m.projection x ∈ K) (hn : m.u i * m.v i ≠ 0) :
    evenVertex i ∈ K ↔ oddVertex (m.k.symm i) ∈ K := by
  have nonzero : (m.u i : ℂ)*m.v i ≠ 0 := by exact_mod_cast hn
  constructor
  · intro hx
    have h := K.sub_mem (invariant _ hx) (K.smul_mem ((m.u i : ℂ)^2) hx)
    rw [m.projection_even, add_sub_cancel_left] at h
    exact (K.smul_mem_iff nonzero).mp h
  · intro hx
    have h := K.sub_mem (invariant _ hx) (K.smul_mem ((m.v i : ℂ)^2) hx)
    rw [m.projection_odd, add_sub_cancel_right] at h
    exact (K.smul_mem_iff nonzero).mp h

/-- At a nondegenerate density, the orbit of the empty word generates the
whole Hilbert space under the two projections. -/
theorem cyclic_vacuum (s t : ℝ) (h : s ^ 2 + t ^ 2 = 1) (hs : s ≠ 0) (ht : t ≠ 0)
    (K : Submodule ℂ Vertices) (root : evenVertex 0 ∈ K)
    (left : ∀ x ∈ K, (leftMatching s t h).projection x ∈ K)
    (right : ∀ x ∈ K, (rightMatching s t h).projection x ∈ K) : K.topologicalClosure = ⊤ := by
  have lr (i : ℤ) : evenVertex i ∈ K ↔ oddVertex i ∈ K :=
    (leftMatching s t h).membership_across_edge i K left (by
      dsimp [leftMatching]; split_ifs <;> exact mul_ne_zero (by assumption) (by assumption))
  have rl (i : ℤ) : evenVertex i ∈ K ↔ oddVertex (i-1) ∈ K :=
    (rightMatching s t h).membership_across_edge i K right (by
      dsimp [rightMatching]; split_ifs <;> exact mul_ne_zero (by assumption) (by assumption))
  have all (i : ℤ) : evenVertex i ∈ K := by
    induction i using Int.induction_on with
    | zero => exact root
    | succ n ih => exact (rl _).mpr (by simpa using (lr _).mp ih)
    | pred n ih => exact (lr _).mpr (by simpa using (rl _).mp ih)
  have orth : Kᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    change z = 0
    apply WithLp.ofLp_injective
    apply Prod.ext <;> apply lp.ext <;> funext i
    · have inner := K.inner_right_of_mem_orthogonal (all i) hz
      simpa [WithLp.prod_inner_apply, evenVertex, lp.inner_single_left, RCLike.inner_apply]
        using inner
    · have inner := K.inner_right_of_mem_orthogonal ((lr i).mp (all i)) hz
      simpa [WithLp.prod_inner_apply, oddVertex, lp.inner_single_left, RCLike.inner_apply]
        using inner
  rw [← K.orthogonal_orthogonal_eq_closure, orth, Submodule.bot_orthogonal_eq_top]

end FourierAnalyticSubordination

end

end Papers.fourier_ten_percent
