module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.GraphRoot

/-!
# Finite support and the error for independent tests of reference marginals
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

variable {A B : Type} [Fintype A] [Fintype B] {l : ℕ} {b c : ℝ}

/-- Test for a single value, including values of zero mass. -/
@[expose] def point (z a : ℝ) : ℝ := if a = z then 1 else 0

theorem point_unit (z a : ℝ) : point z a ∈ Set.Icc (0 : ℝ) 1 := by
  unfold point
  split <;> simp

/-- Expectation against the prior coordinate of an experiment. -/
@[expose] def reference (X : Signal) (f : ℝ → ℝ) := E X.law (fun x ↦ f (X.prior x))

/-- Count each possible prior value only once. -/
@[expose] def support (X : Signal) : Finset ℝ := univ.image X.prior

/-- Sum of absolute discrepancies of prior masses on the finite support. -/
@[expose] def variation (μ : CoreLaw.Dist A) (q : A → ℝ) (X : Signal) :=
  ∑ z ∈ support X, |E μ (fun a ↦ point z (q a)) - reference X (point z)|

theorem variation_pos (μ : CoreLaw.Dist A) (q : A → ℝ) (X : Signal) :
    0 ≤ variation μ q X :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem point_expand (μ : CoreLaw.Dist A) (q : A → ℝ) (X : Signal)
    (hq : ∀ a, ∃ x, X.prior x = q a) (f : ℝ → ℝ) :
    E μ (fun a ↦ f (q a)) = ∑ z ∈ support X, E μ (fun a ↦ point z (q a)) * f z := by
  have he (a) : f (q a) = ∑ z ∈ support X, point z (q a) * f z := by
    obtain ⟨x, hx⟩ := hq a
    have hm : q a ∈ support X := mem_image.mpr ⟨x, mem_univ _, hx⟩
    simp [point, ite_mul, hm]
  simp only [he, E_sum, E_scale]

theorem variation_test (μ : CoreLaw.Dist A) (q : A → ℝ) (X : Signal)
    (hq : ∀ a, ∃ x, X.prior x = q a) (f : ℝ → ℝ)
    (hf : ∀ x, |f (X.prior x)| ≤ b) :
    |E μ (fun a ↦ f (q a)) - reference X f| ≤ variation μ q X * b := by
  rw [point_expand μ q X hq, reference,
    point_expand X.law X.prior X (fun x ↦ ⟨x, rfl⟩), ← sum_sub_distrib,
    variation, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz ↦ ?_)
  obtain ⟨x, _, rfl⟩ := mem_image.mp hz
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)

theorem iid_test (μ : CoreLaw.Dist A) (ν : CoreLaw.Dist B) (p : A → ℝ) (q : B → ℝ)
    (h : ∀ f : ℝ → ℝ, (∀ a, |f a| ≤ b) →
      |E μ (fun x ↦ f (p x)) - E ν (fun y ↦ f (q y))| ≤ c)
    (f : (Fin l → ℝ) → ℝ) (hf : ∀ x, |f x| ≤ b) :
    |E (iid μ l) (fun x ↦ f (p ∘ x)) - E (iid ν l) (fun y ↦ f (q ∘ y))| ≤ l * c := by
  induction l with
  | zero =>
    have he : ∀ x : Fin 0 → ℝ, f x = f Fin.elim0 :=
      fun _ ↦ congrArg f (Subsingleton.elim _ _)
    simp only [he, E_const, sub_self, abs_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ l ih =>
    rw [E_iid_cons, E_iid_cons, E_pair, E_pair, Nat.cast_succ, add_mul, one_mul,
      add_comm _ c]
    simp only [Ordinary.map_cons]
    refine (abs_sub_le _ _ _).trans (add_le_add
      (h (fun a ↦ E (iid μ l) fun x ↦ f (Fin.cons a (p ∘ x)))
        (fun _ ↦ (abs_E _ _).trans (E_le fun _ _ ↦ hf _))) ?_)
    rw [← E_sub]
    exact (abs_E _ _).trans (E_le fun _ _ ↦ ih _ (fun _ ↦ hf _))

end

end

end Papers.arxiv_2611_05981.GraphLaw
