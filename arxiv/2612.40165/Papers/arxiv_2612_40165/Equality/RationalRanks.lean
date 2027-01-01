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

public import Papers.arxiv_2612_40165.Equality.GenericPins
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Rank certificates over the prime field

The local rigidity matrices are initially constructed over real polynomial
rings. Their coefficients are rational. This observation upgrades the
existence of a single injective specialization to injectivity at *every*
tuple algebraically independent over the rationals, as required in §2.
-/

namespace Cubical

open _root_.Matrix

variable {W : Type*} {d : ℕ}

theorem injective_at_independent {σ R C : Type*} [Finite R] [Fintype C]
    (A : Matrix R C (MvPolynomial σ ℝ))
    (ha : ∀ i j, A i j ∈ (MvPolynomial.map (σ := σ) (algebraMap ℚ ℝ)).range)
    (hw : ∃ y : σ → ℝ, Function.Injective (evalMatrix A y).mulVec)
    {x : σ → ℝ} (hx : AlgebraicIndependent ℚ x) :
    Function.Injective (evalMatrix A x).mulVec := by
  classical
  let : Fintype R := Fintype.ofFinite R
  let φ := MvPolynomial.map (σ := σ) (algebraMap ℚ ℝ)
  have he (i j) : ∃ q, φ q = A i j := ha i j
  choose q hq using he
  let M : Matrix R C (MvPolynomial σ ℚ) := q
  have hm : M.map φ = A := Matrix.ext hq
  have hd : φ (Mᵀ * M).det = (Aᵀ * A).det := by
    rw [RingHom.map_det, ← hm]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.mul_apply, map_sum, map_mul]
  have hev (y : σ → ℝ) :
      Function.Injective (evalMatrix A y).mulVec ↔
        MvPolynomial.aeval y (Mᵀ * M).det ≠ 0 := by
    rw [← gram_det_ne_zero_iff, ← eval_gram_det, ← hd]
    unfold φ
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  obtain ⟨y, hy⟩ := hw
  refine (hev x).mpr fun h => (hev y).mp hy ?_
  rw [hx.eq_zero_of_aeval_eq_zero _ h, map_zero]

theorem independentParameters_of_algebraicIndependent {x : W × Fin d → ℝ}
    (hx : AlgebraicIndependent ℚ x) : IndependentParameters (fun z i => x (z, i)) := by
  intro s hs
  let w (a : s) := a.val
  apply (neighborMatrix_injective_iff d w x).mp
  refine injective_at_independent _ ?_ (neighborMatrix_has_injective_specialization d w
    Subtype.val_injective (by simpa using hs)) hx
  intro i a
  exact ⟨MvPolynomial.X (w a, i), by simp [neighborPolynomialMatrix]⟩

namespace StarData

variable {B E N L T : Type*} {b : E → B} {w : E → W}

theorem rank_of_algebraicIndependent [Fintype N] [Finite L] [Finite T]
    (S : StarData b w N L T)
    (hw : ∃ y : W × Fin d → ℝ, Function.Injective (evalMatrix (S.matrix d) y).mulVec)
    {x : W × Fin d → ℝ} (hx : AlgebraicIndependent ℚ x) :
    Function.Injective (evalMatrix (S.matrix d) x).mulVec := by
  classical
  let R := (MvPolynomial.map (σ := W × Fin d) (algebraMap ℚ ℝ)).range
  have hX (a : W × Fin d) : MvPolynomial.X a ∈ R :=
    ⟨MvPolynomial.X a, by simp⟩
  refine injective_at_independent _ ?_ hw hx
  intro i j
  change _ ∈ R
  rcases i with a | l | t
  · simp only [matrix, Local.polynomialMatrix]
    split_ifs
    · exact hX _
    · exact R.zero_mem
  · simp only [matrix, Local.polynomialMatrix]
    apply R.sub_mem
    all_goals split_ifs
    all_goals first | exact hX _ | exact R.zero_mem
  · simp only [matrix, Local.polynomialMatrix]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem

end StarData
end Cubical

end Papers.arxiv_2612_40165
