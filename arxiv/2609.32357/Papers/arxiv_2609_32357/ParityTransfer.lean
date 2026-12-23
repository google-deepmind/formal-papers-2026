/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.PPTransferLower
public import Papers.arxiv_2609_32357.ParityLower

/-! # Transfer from the four-variable parity language

The parity relations are irredundant, so any pp definitions of them can be made equality-free.
The lower bound therefore transfers to any language which pp-defines both relations.
-/

namespace Papers.arxiv_2609_32357

public section

/-- Section 4.3, conditional on the systematic LTC family and parity pp expressibility. -/
theorem sparse_approximation_lower_of_parity_ppDefines {Γ : Language}
    (hfamily : HasSystematicParityLTCFamily) (hPP : ∀ R ∈ parityLanguage, Γ.PPDefines R) :
    ∃ (ε c : ℝ) (D : ℕ) (N : Set ℕ), 0 < ε ∧ ε ≤ 1 ∧ 0 < c ∧ 1 ≤ D ∧
      SparseApproximationLowerBound Γ ε c D N := by
  have hfree : ∀ R ∈ parityLanguage, Γ.EqualityFreePPDefines R := by
    intro R hR
    have hirr : R.Irredundant := by
      simp only [parityLanguage, Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl
      · exact parityRelation_irredundant false
      · exact parityRelation_irredundant true
    exact equalityFreePPDefines_of_irredundant hirr (hPP R hR)
  obtain ⟨a, b, ha, hbounded⟩ := exists_boundedEqualityFreePPDefines hfree
  obtain ⟨ε₀, c₀, D, N₀, hε₀, hε₁, hc₀, hD, hsize, hParity⟩ :=
    parity_approximability_lower_bound hfamily
  let N := {n ∈ N₀ | 1 ≤ n}
  have hLower : SparseApproximationLowerBound parityLanguage ε₀ c₀ D N := by
    refine ⟨fun _ hn => hn.2, ?_, fun B hB n hn => hParity B hB n hn.1⟩
    intro m
    obtain ⟨n, hn, hm⟩ := hsize (max 1 m)
    exact ⟨n, ⟨hn, (le_max_left _ _).trans hm⟩, (le_max_right _ _).trans hm⟩
  let η := ε₀ / (2 * (a : ℝ))
  let K := 1 + b * D
  let C := (c₀ * η ^ (a - 1) / a) / (K : ℝ)
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hK : 1 ≤ K := Nat.le_add_right 1 _
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hη : 0 < η := div_pos hε₀ (by positivity)
  have hη₁ : η ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2 * (a : ℝ))).mpr (by linarith)
  have hscale (n : ℕ) : n ≤ K * n := by simpa only [one_mul] using Nat.mul_le_mul_right n hK
  refine ⟨η, C, a * D, (fun n => K * n) '' N, hη, hη₁,
    by dsimp [C]; positivity, Nat.mul_pos (by omega) (by omega), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact hn.2.trans (hscale n)
  · intro m
    obtain ⟨n, hn, hm⟩ := hLower.2.1 m
    exact ⟨K * n, ⟨n, hn, rfl⟩, hm.trans (hscale n)⟩
  · rintro A hA _ ⟨n, hn, rfl⟩
    obtain ⟨V, fV, eV, I, hV, hCard, hI, hSat, hSens⟩ :=
      pp_transfer_approximation_lower_bound ha hD hε₀ hε₁ hc₀ hbounded hLower A hA n hn
    refine ⟨V, fV, eV, I, hV, hCard.trans (Nat.mul_le_mul_left _ (hscale n)), hI, hSat, ?_⟩
    simpa only [C, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ hK'.ne'] using hSens

end

end Papers.arxiv_2609_32357
