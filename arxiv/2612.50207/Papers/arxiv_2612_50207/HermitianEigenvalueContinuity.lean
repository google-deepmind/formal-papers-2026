/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PenaltyRootPerturbation
import Mathlib.Tactic

/-! # Continuity of ordered eigenvalues of a real symmetric matrix -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory Module WithLp
open scoped Matrix.Norms.L2Operator

private theorem exists_ordinary_pencil_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : A.IsHermitian) :
    ∃ F : OrderedPencilBasis A 1, F.root = h.eigenvalues₀ := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let w := fun i ↦ (h.eigenvectorBasis (e i)).ofLp
  have ho (i j) : w i ⬝ᵥ w j = if i = j then 1 else 0 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, w,
      EmbeddingLike.apply_eq_iff_eq, @eq_comm _ j i]
      using (orthonormal_iff_ite.mp h.eigenvectorBasis.orthonormal (e j) (e i))
  have hli : LinearIndependent ℝ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha k
    have ht := congrArg (fun v ↦ w k ⬝ᵥ v) ha
    simpa [dotProduct_sum, dotProduct_smul, ho, mul_ite] using ht
  let b := basisOfLinearIndependentOfCardEqFinrank' w hli (by simp [finrank_fintype_fun_eq_card])
  have hb : ⇑b = w := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  refine ⟨⟨PosDef.one, b, h.eigenvalues₀, h.eigenvalues₀_antitone, ?_, ?_⟩, rfl⟩
  · simpa only [one_mulVec, hb] using ho
  · intro i
    simpa [hb, w, IsHermitian.eigenvalues, e] using h.mulVec_eigenvectorBasis (e i)

/-- Ordered eigenvalues of a real symmetric matrix are continuous, including at repeated roots. -/
theorem continuous_orderedHermitianEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : Fin (Fintype.card ι)) :
    Continuous (fun A : {A : Matrix ι ι ℝ // A.IsHermitian} ↦ A.property.eigenvalues₀ i) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro A B
  obtain ⟨F,hF⟩ := exists_ordinary_pencil_basis A.val A.property
  obtain ⟨G,hG⟩ := exists_ordinary_pencil_basis B.val B.property
  simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, Real.norm_eq_abs, hF, hG]
    using F.root_sub_le_opNorm G i

end Papers.arxiv_2612_50207
