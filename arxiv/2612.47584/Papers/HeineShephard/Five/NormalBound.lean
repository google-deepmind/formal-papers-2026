/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Five.LargeTest
public import Papers.HeineShephard.Five.Support

/-!
# Uniform bounds on the comparison atoms

Set all variables equal to one. For a test containing the unit neighbourhood
of the sum each term of the reversed identity is nonnegative. Dropping every
term but one controls its norm independently of the chosen representation.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials
open Set MeasureTheory Module
open scoped Pointwise Topology

variable {n d : ℕ} {Q : Fan d}

open BodySupport

private theorem one_atom (Y P : Body d) (A : Atoms Q n)
    (hP : ∀ F : Q.Face, 0 < F.faceVolume P)
    (he : ∀ u, ‖u‖ ≤ -supportGap Y P u)
    (F : Q.Face) (α : MultiIndex n (F.j - 1)) (i : Fin (n + F.j)) :
    F.faceVolume P * ‖A F α i‖ ≤
      ∑ G : Q.Face, ∑ β : MultiIndex n (G.j - 1),
        G.faceVolume P * ∑ j, -supportGap Y P (A G β j) := by
  let f (G : Q.Face) (β : MultiIndex n (G.j - 1)) :=
    G.faceVolume P * ∑ j, -supportGap Y P (A G β j)
  have hn (u : Normal d) : 0 ≤ -supportGap Y P u := (norm_nonneg u).trans (he u)
  have hf (G : Q.Face) (β : MultiIndex n (G.j - 1)) : 0 ≤ f G β :=
    mul_nonneg (hP G).le (Finset.sum_nonneg fun _ _ => hn _)
  have hx : ‖A F α i‖ ≤ ∑ j, -supportGap Y P (A F α j) :=
    (he _).trans (Finset.single_le_sum (f := fun j => -supportGap Y P (A F α j))
      (fun _ _ => hn _) (Finset.mem_univ i))
  refine (mul_le_mul_of_nonneg_left hx (hP F).le).trans ?_
  exact (Finset.single_le_sum (f := f F) (fun _ _ => hf _ _) (Finset.mem_univ α)).trans
    (Finset.single_le_sum (f := fun G => ∑ β, f G β)
      (fun _ _ => Finset.sum_nonneg fun _ _ => hf _ _) (Finset.mem_univ F))

theorem atom_bound {K : Fin n → Body d} {c : Coefficients n d} (A : Atoms Q n)
    (h : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∀ P : Body d, Q.IsTest P →
      evaluate c x - bodyVolume P = comparisonSum Q K A x P)
    (hc : 0 ≤ evaluate c 1) {P : Body d} (ht : Q.IsTest P) (hP : ∀ F : Q.Face, 0 < F.faceVolume P)
    (he : ∀ u, ‖u‖ ≤ -supportGap (weightedSum K 1) P u)
    (F : Q.Face) (α : MultiIndex n (F.j - 1)) (i : Fin (n + F.j)) :
    ‖A F α i‖ ≤ bodyVolume P / F.faceVolume P := by
  have hh := h 1 (fun _ => zero_le_one) P ht
  have hu := one_atom _ _ A hP he F α i
  simp only [comparisonSum, weight, Pi.one_apply, one_pow, Finset.prod_const_one, one_mul] at hh
  simp only [Finset.sum_neg_distrib, mul_neg] at hu
  rw [le_div_iff₀ (hP F), mul_comm]
  linarith only [hu, hh, hc]

/-- A fixed fan and an upper bound on the size of the input sum determine
a single norm bound for the vectors in every family satisfying (5.4). -/
theorem Fan.uniform_bound (Q : Fan d) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (K : Fin n → Body d) (c : Coefficients n d) (A : Atoms Q n),
      (∀ u, support (weightedSum K 1) u ≤ ‖u‖ * R) → 0 ≤ evaluate c 1 →
      (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∀ P : Body d, Q.IsTest P →
        evaluate c x - bodyVolume P = comparisonSum Q K A x P) →
        ∀ F α i, ‖A F α i‖ ≤ C := by
  obtain ⟨P, ht, hP, hp⟩ := Q.large_test (show 0 < R + 1 by positivity)
  obtain ⟨C, hC⟩ := (Set.finite_range
    (fun F : Q.Face => bodyVolume P / F.faceVolume P)).isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro n K c A hK hc h F α i
  have he (u : Normal d) : ‖u‖ ≤ -supportGap (weightedSum K 1) P u := by
    unfold supportGap
    linarith only [hp u, hK u]
  refine (atom_bound A h hc ht hP he F α i).trans ?_
  exact (le_abs_self _).trans ((hC _ (Set.mem_range_self F)).trans (le_max_left _ _))

end Papers.HeineShephard.Comparison

end
