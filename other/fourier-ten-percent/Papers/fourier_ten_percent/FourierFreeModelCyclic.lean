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

public import Papers.fourier_ten_percent.FourierFreeModelMass
public import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Positive marginal masses make the reduced-word vacuum cyclic. Every
reduced-word basis vector is obtained by applying a finite product of
explicit color functions to it. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Matrix Monoid.CoprodI

section Column
variable {I : Type*} [Fintype I] [DecidableEq I] [One I]

/-- A color function whose action sends the distinguished coordinate vector
to the coordinate vector indexed by `k`. -/
def creatingFunction (p : Mass I) (k j : I) : ℂ :=
  -(colorRotation p j k) / amplitude p j

theorem creatingFunction_column (p : Mass I) (hp : ∀ j, 0 < p.val j) (k i : I) :
    colorMatrix p (creatingFunction p k) i 1 = (if i = k then 1 else 0) := by
  have hnon (j : I) : amplitude p j ≠ 0 := by
    unfold amplitude
    exact_mod_cast (Real.sqrt_pos.mpr (hp j)).ne'
  unfold colorMatrix
  rw [Matrix.mul_apply]
  calc
    _ = ∑ j, colorRotation p i j * colorRotation p j k := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mul_diagonal, colorRotation_col]
      unfold creatingFunction
      field_simp [hnon]
    _ = _ := by
      change (colorRotation p * colorRotation p) i k = _
      rw [colorRotation_sq, Matrix.one_apply]

end Column

section Cyclic
variable {S : Type*} {G : S → Type*} [DecidableEq S] [∀ s, Monoid (G s)]
  [∀ s, DecidableEq (G s)] [∀ s, Fintype (G s)]

open Classical in
private theorem block_single {I T W : Type*} [Fintype I] [DecidableEq I] [One I]
    (e : W ≃ I × T) (A : Matrix I I ℂ) (k : I)
    (hk : ∀ i, A i 1 = (if i = k then 1 else 0)) (t : T) :
    block e A (lp.single 2 (e.symm (1,t)) 1) = lp.single 2 (e.symm (k,t)) 1 := by
  classical
  apply lp.ext
  funext w
  obtain ⟨⟨i,u⟩,rfl⟩ := e.symm.surjective w
  simp only [block_apply, Equiv.apply_symm_apply, lp.single_apply, Pi.single_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hu : u = t
  · subst u
    simp [mul_ite, hk, eq_comm]
  · simp [hu]

open Classical in
/-- For strictly positive marginals, the orbit of the vacuum contains every
individual word basis vector, already in the algebraic color algebra. -/
theorem vacuum_basis_orbit (p : ∀ s, Mass (G s)) (hp : ∀ s j, 0 < (p s).val j)
    (B : StarSubalgebra ℂ (Operator (Word G))) (hB : ∀ s f, colorOperator p s f ∈ B)
    (w : Word G) : ∃ A ∈ B, A vacuum = lp.single 2 w 1 := by
  classical
  induction w using Word.consRecOn with
  | empty => exact ⟨1,B.one_mem,rfl⟩
  | cons s k w hw hk ih =>
    obtain ⟨A,hA,ha⟩ := ih
    let f := creatingFunction (p s) k
    refine ⟨colorOperator p s f * A,B.mul_mem (hB _ _) hA,?_⟩
    change colorOperator p s f (A vacuum) = _
    rw [ha]
    let t : Tail G s := ⟨w,hw⟩
    have newWord : (splitWord s).symm (k,t) = Word.cons k w hw hk := by
      change Word.rcons ⟨k,w,hw⟩ = _
      simp [Word.rcons,hk]
    have h := block_single (splitWord s) (colorMatrix (p s) f) k
      (creatingFunction_column (p s) (hp s) k) t
    simp only [attach_one, newWord] at h
    convert h using 2
    · congr 1
    · apply lp.ext
      funext j
      simp [t, lp.single_apply, Pi.single_apply]

/-- The orbit of the vacuum spans a dense subspace of the model. -/
theorem vacuum_cyclic (p : ∀ s, Mass (G s)) (hp : ∀ s j, 0 < (p s).val j)
    (B : StarSubalgebra ℂ (Operator (Word G))) (hB : ∀ s f, colorOperator p s f ∈ B) :
    (Submodule.span ℂ (Set.range fun A : B => (A : Operator (Word G)) vacuum)).topologicalClosure
      = ⊤ := by
  classical
  let b : HilbertBasis (Word G) ℂ (Hilbert (Word G)) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  apply top_unique
  rw [← b.dense_span]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨w,rfl⟩
  obtain ⟨A,hA,ha⟩ := vacuum_basis_orbit p hp B hB w
  refine ⟨⟨A,hA⟩,?_⟩
  rw [← b.repr_symm_single w]
  exact ha

end Cyclic
end FourierFreeModel

end

end Papers.fourier_ten_percent
