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

public import Papers.fourier_ten_percent.FourierFreeModelTrace
public import Papers.fourier_ten_percent.FourierFreeModelSpan

/-! Tracial rotation of a color observable against centered alternating words. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Matrix Finset Monoid.CoprodI
open scoped InnerProductSpace ComplexConjugate
section Vacuum
variable {S : Type*} {G : S → Type*} [DecidableEq S] [∀ s, Monoid (G s)]
  [∀ s, DecidableEq (G s)] [∀ s, Fintype (G s)]

omit [∀ s, Fintype (G s)] in
/-- The vacuum state is conjugated by taking the operator adjoint. -/
theorem vacuumMean_adjoint (B : Operator (Word G)) :
    vacuumMean B.adjoint = star (vacuumMean B) := by
  classical
  have h := B.adjoint_inner_right (vacuum (G := G)) (vacuum (G := G))
  simpa [vacuumMean, vacuum, lp.inner_single_left, lp.inner_single_right, RCLike.inner_apply]
    using h

private def reverseAdjoint (l : List (Letter G)) : List (Letter G) :=
  l.reverse.map fun a => ⟨a.1, a.2ᴴ⟩

omit [DecidableEq S] [∀ s, Monoid (G s)] [∀ s, DecidableEq (G s)] [∀ s, Fintype (G s)] in
private theorem reverseAdjoint_tags (l : List (Letter G)) :
    (reverseAdjoint l).map Sigma.fst = (l.map Sigma.fst).reverse := by
  simp [reverseAdjoint, List.map_map, Function.comp_def]

omit [DecidableEq S] [∀ s, DecidableEq (G s)] [∀ s, Fintype (G s)] in
private theorem reduced_iff (l : List (Letter G)) : Reduced l ↔
    (∀ a ∈ l, a.2 1 1 = 0) ∧ (l.map Sigma.fst).IsChain (· ≠ ·) := by
  induction l with
  | nil => simp [Reduced]
  | cons a l ih =>
    rw [Reduced, ih]
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.map_cons, List.cons.injEq, not_and, forall_eq', List.isChain_cons_cons,
        List.mem_cons, forall_eq_or_imp]
      aesop

omit [DecidableEq S] [∀ s, DecidableEq (G s)] [∀ s, Fintype (G s)] in
private theorem reduced_reverseAdjoint (l : List (Letter G)) (h : Reduced l) :
    Reduced (reverseAdjoint l) := by
  rw [reduced_iff] at h ⊢
  constructor
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    simp [Matrix.conjTranspose_apply, h.1 b (List.mem_reverse.mp hb)]
  · rw [reverseAdjoint_tags, List.isChain_reverse]
    exact h.2.imp (fun _ _ hxy => Ne.symm hxy)

private theorem wordOperator_reverseAdjoint (l : List (Letter G)) :
    wordOperator (reverseAdjoint l) = star (wordOperator l) := by
  induction l with
  | nil => simp [reverseAdjoint, wordOperator]
  | cons a l ih =>
    change wordOperator (reverseAdjoint (a :: l)) =
      star (block (splitWord a.1) a.2 * wordOperator l)
    rw [StarMul.star_mul, ← ih, ContinuousLinearMap.star_eq_adjoint, block_adjoint]
    simp [wordOperator, reverseAdjoint]

private theorem left_mean_zero (s : S) (A : Matrix (G s) (G s) ℂ)
    (l : List (Letter G)) (h : Reduced l) (h₀ : l.map Sigma.fst ≠ [])
    (h₁ : l.map Sigma.fst ≠ [s]) :
    vacuumMean (block (splitWord s) A * wordOperator l) = 0 := by
  classical
  let t : Tail G s := ⟨Word.empty, by simp [Word.fstIdx, Word.empty]⟩
  have he : splitWord s (Word.empty : Word G) = (1,t) :=
    (splitWord s).eq_symm_apply.mp (attach_one s t).symm
  change block (splitWord s) A (wordOperator l vacuum) Word.empty = 0
  rw [block_apply, he]
  apply Finset.sum_eq_zero
  intro j _
  rw [reduced_word_support l h _ ?_, mul_zero]
  rw [tags_attach]
  by_cases hj : j = 1
  · simpa [hj,t,tags] using Ne.symm h₀
  · simpa [hj,t,tags] using Ne.symm h₁

/-- A single factor has zero mixed vacuum moment, in either order, with a
centered alternating word whose factor sequence is neither empty nor that
one factor. -/
theorem mixed_block_reduced_zero (s : S) (A : Matrix (G s) (G s) ℂ)
    (l : List (Letter G)) (h : Reduced l) (h₀ : l.map Sigma.fst ≠ [])
    (h₁ : l.map Sigma.fst ≠ [s]) :
    vacuumMean (block (splitWord s) A * wordOperator l) = 0 ∧
    vacuumMean (wordOperator l * block (splitWord s) A) = 0 := by
  refine ⟨left_mean_zero s A l h h₀ h₁, ?_⟩
  have hback := left_mean_zero s Aᴴ (reverseAdjoint l) (reduced_reverseAdjoint l h)
    (by simpa [reverseAdjoint_tags] using h₀)
    (by rw [reverseAdjoint_tags]; intro he
        have hh := congrArg List.reverse he
        exact h₁ (by simpa using hh))
  rw [wordOperator_reverseAdjoint, ← block_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
    ← StarMul.star_mul, ContinuousLinearMap.star_eq_adjoint, vacuumMean_adjoint] at hback
  simpa using congrArg star hback

/-- One generator may be moved around every reduced word if it commutes with
the letters from its own factor. -/
theorem rotate_reduced (s : S) (A : Matrix (G s) (G s) ℂ)
    (l : List (Letter G)) (h : Reduced l)
    (hcomm : ∀ a ∈ l, a.1 = s →
      Commute (block (splitWord s) A) (block (splitWord a.1) a.2)) :
    vacuumMean (block (splitWord s) A * wordOperator l) =
      vacuumMean (wordOperator l * block (splitWord s) A) := by
  cases l with
  | nil => simp [wordOperator]
  | cons a l =>
    by_cases h₁ : (a :: l).map Sigma.fst = [s]
    · have facts : a.1 = s ∧ l = [] := by simpa using h₁
      obtain ⟨ha,rfl⟩ := facts
      simpa [wordOperator] using congrArg vacuumMean (hcomm a (by simp) ha).eq
    · have hzero := mixed_block_reduced_zero s A _ h (by simp) h₁
      exact hzero.1.trans hzero.2.symm

/-- A color observable commutes under the vacuum expectation with every
centered alternating product from the concrete finite marginal algebras. -/
theorem rotate_color_reduced (p : ∀ s, Mass (G s)) (s : S) (f : G s → ℂ)
    (w : List (Color G)) (h : Reduced (colorLetters p w)) :
    vacuumMean (colorOperator p s f * colorWord p w) =
      vacuumMean (colorWord p w * colorOperator p s f) := by
  rw [← wordOperator_colorLetters]
  apply rotate_reduced s _ _ h
  intro a ha hs
  rcases List.mem_map.mp ha with ⟨⟨t,g⟩,_,rfl⟩
  change t = s at hs
  subst t
  change colorOperator p s f * colorOperator p s g = colorOperator p s g * colorOperator p s f
  rw [← colorOperator_mul, ← colorOperator_mul, mul_comm f g]

end Vacuum
end FourierFreeModel

end

end Papers.fourier_ten_percent
