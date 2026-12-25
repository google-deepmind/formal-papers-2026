/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Real parameters for the genericity convention in §2

A finite transcendence basis over the rationals would make the reals algebraic over a
countable ring. Choose as many elements of an infinite basis as the coordinates require.
-/

namespace Cubical

open Cardinal

/-- The generic real tuples used for pinning exist for any finite list of coordinates. -/
theorem exists_independent_tuple (ι : Type*) [Finite ι] :
    ∃ x : ι → ℝ, AlgebraicIndependent ℚ x := by
  obtain ⟨κ, y, h⟩ := exists_isTranscendenceBasis' ℚ ℝ
  have : Infinite κ := by
    refine ⟨fun hfin => ?_⟩
    let K := Algebra.adjoin ℚ (Set.range y)
    have : Algebra.IsAlgebraic K ℝ := h.isAlgebraic
    have hK : #K ≤ ℵ₀ := by
      rw [← Cardinal.mk_congr h.1.aevalEquiv.toEquiv]
      exact MvPolynomial.cardinalMk_le_max.trans
        (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl)
    exact (aleph0_lt_mk (α := ℝ)).not_ge ((Algebra.IsAlgebraic.cardinalMk_le_max K ℝ).trans
      (max_le hK le_rfl))
  let e := (Finite.equivFin ι).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding κ))
  exact ⟨y ∘ e, h.1.comp e e.injective⟩

end Cubical

end Papers.arxiv_2612_40165
