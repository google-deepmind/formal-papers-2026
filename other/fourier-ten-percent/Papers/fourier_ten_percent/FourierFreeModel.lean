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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A fixed reduced-word Hilbert space for finite color algebras. At each
factor, splitting off the first letter identifies the space with copies of
the finite color space. This realizes finite matrices as bounded operators
and permits their coefficients to vary on the same Hilbert space. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Finset Matrix
open scoped ComplexConjugate InnerProductSpace

/-- The Hilbert space of square-summable complex functions on `W`. -/
abbrev Hilbert (W : Type*) := lp (fun _ : W => ℂ) 2
/-- The bounded complex-linear operators on the Hilbert space indexed by `W`. -/
abbrev Operator (W : Type*) := Hilbert W →L[ℂ] Hilbert W

section Block
variable {I T W : Type*} [DecidableEq I] (e : W ≃ I × T)

private def swapRows (i j : I) : W ≃ W :=
  (e.trans ((Equiv.swap i j).prodCongr (Equiv.refl T))).trans e.symm

private def matrixUnitFn (i j : I) (x : Hilbert W) (w : W) : ℂ :=
  if (e w).1 = i then x (swapRows e i j w) else 0

private theorem unit_bound (i j : I) (x : Hilbert W) (w : W) :
    ‖matrixUnitFn e i j x w‖ ^ (2 : ENNReal).toReal ≤
      ‖x (swapRows e i j w)‖ ^ (2 : ENNReal).toReal := by
  unfold matrixUnitFn
  split_ifs <;> simp

private theorem perm_summable (i j : I) (x : Hilbert W) :
    Summable fun w => ‖x (swapRows e i j w)‖ ^ (2 : ENNReal).toReal :=
  (swapRows e i j).summable_iff.mpr ((lp.memℓp x).summable (by norm_num))

private def matrixUnitVec (i j : I) (x : Hilbert W) : Hilbert W :=
  ⟨matrixUnitFn e i j x, memℓp_gen <| (perm_summable e i j x).of_nonneg_of_le
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (unit_bound e i j x)⟩

/-- A matrix unit changes the color coordinate and leaves the tail unchanged. -/
def matrixUnit (i j : I) : Operator W :=
  LinearMap.mkContinuous
    { toFun := matrixUnitVec e i j
      map_add' := by
        intro x y
        ext w
        change matrixUnitFn _ _ _ _ _ = _ + _
        by_cases h : (e w).1 = i <;> simp [matrixUnitVec, matrixUnitFn, h]
      map_smul' := by
        intro c x
        ext w
        change matrixUnitFn _ _ _ _ _ = c * _
        by_cases h : (e w).1 = i <;> simp [matrixUnitVec, matrixUnitFn, h] }
    1 (by
      intro x
      rw [one_mul]
      apply lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg _)
      rw [lp.norm_rpow_eq_tsum (by norm_num)]
      calc
        _ ≤ ∑' w, ‖x (swapRows e i j w)‖ ^ (2 : ENNReal).toReal :=
          ((lp.memℓp (matrixUnitVec e i j x)).summable (by norm_num)).tsum_le_tsum
            (unit_bound e i j x) (perm_summable e i j x)
        _ = _ := (swapRows e i j).tsum_eq (fun w => ‖x w‖ ^ (2 : ENNReal).toReal))

@[simp] theorem matrixUnit_apply (i j : I) (x : Hilbert W) (w : W) :
    matrixUnit e i j x w = if (e w).1 = i then x (e.symm (j,(e w).2)) else 0 := by
  change matrixUnitFn _ _ _ _ _ = _
  by_cases h : (e w).1 = i <;> simp [matrixUnitFn, swapRows, Prod.map, h]

variable [Fintype I]

/-- The same finite matrix acts on every copy indexed by the tail. -/
@[expose] def block (A : Matrix I I ℂ) : Operator W :=
  ∑ i, ∑ j, A i j • matrixUnit e i j

theorem block_apply (A : Matrix I I ℂ) (x : Hilbert W) (w : W) :
    block e A x w = ∑ j, A (e w).1 j * x (e.symm (j,(e w).2)) := by
  change lp.evalₗ (𝕜 := ℂ) (fun _ : W => ℂ) 2 w (block e A x) = _
  simp only [block, _root_.sum_apply, _root_.smul_apply, map_sum, map_smul]
  simp [lp.evalₗ_apply, mul_ite, Finset.sum_ite_irrel]

@[simp] theorem block_one : block e (1 : Matrix I I ℂ) = 1 := by
  ext x w
  simp [block_apply, Matrix.one_apply, ite_mul]

theorem block_mul (A B : Matrix I I ℂ) : block e (A * B) = block e A * block e B := by
  ext x w
  change block e (A * B) x w = block e A (block e B x) w
  simp only [block_apply, Equiv.apply_symm_apply, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem continuous_block {X : Type*} [TopologicalSpace X] (A : X → Matrix I I ℂ)
    (h : ∀ i j, Continuous fun t => A t i j) : Continuous fun t => block e (A t) := by
  unfold block
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (h i j).smul continuous_const

end Block

section Words
open Monoid.CoprodI
variable {S : Type*} {G : S → Type*} [DecidableEq S] [∀ s, Monoid (G s)]
  [∀ s, DecidableEq (G s)] [∀ s, Fintype (G s)]

/-- Words whose first letter, if present, belongs to a factor other than `s`. -/
abbrev Tail (G : S → Type*) [∀ s, Monoid (G s)] (s : S) :=
  {w : Word G // w.fstIdx ≠ some s}

/-- Split the word at its first letter when that letter belongs to factor `s`.
The identity index represents an empty leading slot. -/
@[expose] def splitWord (s : S) : Word G ≃ G s × Tail G s :=
  (Word.equivPair s).trans
    { toFun := fun p => (p.head, ⟨p.tail,p.fstIdx_ne⟩)
      invFun := fun p => ⟨p.1,p.2,p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The factor indices of a reduced word, in word order. -/
@[expose] def tags (w : Word G) : List S := w.toList.map Sigma.fst

omit [∀ s, Fintype (G s)] in
theorem tags_attach (s : S) (i : G s) (t : Tail G s) :
    tags ((splitWord s).symm (i,t)) = if i = 1 then tags t.1 else s :: tags t.1 := by
  change tags (Word.rcons ⟨i,t,t.property⟩) = _
  by_cases h : i = 1 <;> simp [tags, Word.rcons, h]

omit [∀ s, Fintype (G s)] in
@[simp] theorem attach_one (s : S) (t : Tail G s) :
    (splitWord s).symm (1,t) = t.1 := by
  change Word.rcons (M := G) (i := s) ⟨1,t,t.property⟩ = _
  simp [Word.rcons]

/-- A matrix on one factor, paired with its factor index. -/
abbrev Letter (G : S → Type*) := Σ s, Matrix (G s) (G s) ℂ

/-- Product in operator order, with the rightmost factor acting first. -/
@[expose] def wordOperator (l : List (Letter G)) : Operator (Word G) :=
  (l.map fun a => block (splitWord a.1) a.2).prod

/-- The cyclic vector indexed by the empty word. -/
@[expose] def vacuum : Hilbert (Word G) := by
  classical exact lp.single 2 Word.empty 1

/-- The coefficient of the vacuum in the image of the vacuum under `B`. -/
@[expose] def vacuumMean (B : Operator (Word G)) : ℂ :=
  B vacuum Word.empty

/-- The reduced-word condition uses the centered matrix coefficient in each
finite marginal, and tests only consecutive factor indices. -/
@[expose] def Reduced : List (Letter G) → Prop
  | [] => True
  | a :: l => a.2 1 1 = 0 ∧ (∀ r, l.map Sigma.fst ≠ a.1 :: r) ∧ Reduced l

private theorem centered_step (s : S) (A : Matrix (G s) (G s) ℂ) (hA : A 1 1 = 0)
    (L : List S) (hL : ∀ r, L ≠ s :: r) (x : Hilbert (Word G))
    (hx : ∀ w, tags w ≠ L → x w = 0) :
    ∀ w, tags w ≠ s :: L → block (splitWord s) A x w = 0 := by
  intro w
  obtain ⟨⟨i,t⟩,rfl⟩ := (splitWord s).symm.surjective w
  intro h
  have hzero (j : G s) (hj : j ≠ 1) : x ((splitWord s).symm (j,t)) = 0 :=
    hx _ (by rw [tags_attach, ite_eq_right hj]; exact (hL _).symm)
  rw [block_apply, Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (1 : G s)]
  · simp only [attach_one]
    by_cases hi : i = 1
    · simp [hi,hA]
    · have ht : tags t.1 ≠ L := by
        simpa [tags_attach,hi] using h
      simp [hx _ ht]
  · intro j _ hj
    simp [hzero j hj]
  · simp

/-- A centered alternating product applied to the vacuum is supported on
exactly its sequence of factor indices. This identifies all its coefficients
off that sequence, including those seen from a single observation factor. -/
theorem reduced_word_support (l : List (Letter G)) (h : Reduced l) :
    ∀ w, tags w ≠ l.map Sigma.fst → wordOperator l vacuum w = 0 := by
  classical
  induction l with
  | nil =>
    intro w h
    have hw : w ≠ Word.empty := by rintro rfl; exact h rfl
    simp [wordOperator, vacuum, lp.single_apply, Ne.symm hw]
  | cons a l ih =>
    exact centered_step a.1 a.2 h.1 _ h.2.1 _ (ih h.2.2)

/-- Every nonempty centered alternating product has vacuum mean zero. -/
theorem centered_alternating_mean (a : Letter G) (l : List (Letter G))
    (h : Reduced (a :: l)) : vacuumMean (wordOperator (a :: l)) = 0 :=
  reduced_word_support _ h _ (by simp [tags])

/-- The vacuum coefficients at all words in an observation factor vanish if
the reduced product contains any letter from a different factor. -/
theorem reduced_word_factor_coeff (l : List (Letter G)) (h : Reduced l) (s : S)
    (hOther : ∃ j ∈ l.map Sigma.fst, j ≠ s) (w : Word G)
    (hw : ∀ j ∈ tags w, j = s) : wordOperator l vacuum w = 0 := by
  apply reduced_word_support _ h
  rintro he
  rcases hOther with ⟨j,hj,hjs⟩
  exact hjs (hw j (he.symm ▸ hj))

end Words

end FourierFreeModel

end

end Papers.fourier_ten_percent
