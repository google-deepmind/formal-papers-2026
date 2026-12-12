module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.Singleton
import Papers.arxiv_2607_10119.SingletonSimplex

/-!
# The sharp singleton entropy inequality
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators
open Cslib.Probability.PMF (uniformOfFintype)

private theorem singletonSimplex_log {ι : Type*} [Fintype ι] (hcard : 3 ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    0 ≤ ∑ i, (-(1 - p i) * Real.log (1 - p i) +
      ((Fintype.card ι : ℝ) - 1) * wrongColorLogCoefficient (Fintype.card ι) * p i *
        Real.log (p i)) := by
  simpa only [singletonComplementIntegrand, wrongColorLogCoefficient, mul_div_assoc]
    using singletonComplement_sum_nonneg hcard p hp hsum

/-- The wrong-color transition contracts relative entropy by the sharp factor in Lemma 4.4. -/
theorem wrongColorRelativeEntropy_le {ι : Type*} [Fintype ι] (hcard : 3 ≤ Fintype.card ι)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    uniformRelativeEntropy (wrongColorMass p) ≤
      wrongColorLogCoefficient (Fintype.card ι) * uniformRelativeEntropy p :=
  (wrongColorRelativeEntropy_le_iff_simplexLog hcard p hsum).mpr
    (singletonSimplex_log hcard p hp hsum)

/-- The uniform coloring law of a one-vertex graph satisfies the exact bound in Lemma 4.3. -/
theorem acse_singleton_coloring_sharp {V C : Type*} {G : SimpleGraph V}
    [Fintype V] [Subsingleton V] [Nonempty V] [Fintype C] [Nonempty (G.Coloring C)]
    (hcard : 3 ≤ Fintype.card C) :
    ACSE (uniformOfFintype (G.Coloring C)) (fun x v ↦ x v)
      (Real.log (Fintype.card C) / (((Fintype.card C : ℝ) - 1) *
        Real.log ((Fintype.card C : ℝ) - 1))) :=
  acse_singleton_coloring_of_simplexLog hcard (singletonSimplex_log hcard)

/-- Any color gives a proper constant coloring on a graph with at most one vertex. -/
theorem nonempty_singleton_coloring {V C : Type*} [Subsingleton V] {G : SimpleGraph V}
    (hC : Nonempty C) : Nonempty (G.Coloring C) := by
  obtain ⟨c⟩ := hC
  exact ⟨SimpleGraph.Coloring.mk (fun _ ↦ c) (fun h ↦
    False.elim (G.ne_of_adj h (Subsingleton.elim _ _)))⟩

/-- Lemma 4.3 with the uniform coloring law constructed from the palette size. -/
theorem acse_singleton_coloring_sharp_of_card {V C : Type*} {G : SimpleGraph V}
    [Fintype V] [Subsingleton V] [Nonempty V] [Fintype C] (hcard : 3 ≤ Fintype.card C) :
    let _ : Nonempty (G.Coloring C) := nonempty_singleton_coloring
      (Fintype.card_pos_iff.mp (zero_lt_three.trans_le hcard))
    ACSE (uniformOfFintype (G.Coloring C)) (fun x v ↦ x v)
      (Real.log (Fintype.card C) / (((Fintype.card C : ℝ) - 1) *
        Real.log ((Fintype.card C : ℝ) - 1))) := by
  let : Nonempty (G.Coloring C) := nonempty_singleton_coloring
    (Fintype.card_pos_iff.mp (zero_lt_three.trans_le hcard))
  exact acse_singleton_coloring_sharp hcard

end

end Papers.arxiv_2607_10119
