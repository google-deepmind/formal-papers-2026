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

public import Papers.arxiv_2611_05981.GraphBasis

/-!
# Replacing ordered clauses by independent samples in prior tests
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation

variable {n d m N K t : ℕ} {D b : ℝ} {f : ℝ → ℝ}

theorem ordered_bound (hn : 0 < n) (h : d ≤ n)
    (g : (Fin (N * d) → Fin n) → (Fin N → Signs d) → ℝ)
    (hg : ∀ I s, g I s ∈ Set.Icc (0 : ℝ) b) :
    |E (iid (ordered h) N) (fun x ↦ g (partners x) (pattern ∘ x)) -
      E (sites hn (N * d)) (fun I ↦ E (iid (literals d) N) (g I))| ≤
        |ratio n d N - 1| * b := by
  have H (u : (Fin (N * d) → Fin n) → (Fin N → Signs d) → ℝ)
      (hu : ∀ I s, u I s ∈ Set.Icc (0 : ℝ) b) :
      E (iid (ordered h) N) (fun x ↦ u (partners x) (pattern ∘ x)) -
        E (sites hn (N * d)) (fun I ↦ E (iid (literals d) N) (u I)) ≤
          |ratio n d N - 1| * b := by
    have he := ordered_le hn h _ u (fun _ _ ↦ (hu _ _).1) (fun _ ↦ le_rfl)
    refine (sub_le_sub he le_rfl).trans ?_
    rw [← sub_one_mul]
    exact mul_le_mul (le_abs_self _) (E_le fun _ _ ↦ E_le fun _ _ ↦ (hu _ _).2)
      (E_nonneg fun _ _ ↦ E_nonneg fun _ _ ↦ (hu _ _).1) (abs_nonneg _)
  refine abs_sub_le_iff.mpr ⟨H g hg, ?_⟩
  have hc := H (fun I s ↦ b - g I s)
    (fun I s ↦ ⟨sub_nonneg.mpr (hg I s).2, sub_le_self _ (hg I s).1⟩)
  simp only [E_sub, E_const] at hc
  linarith only [hc]

/-- Mean test of the new prior at degree N. -/
@[expose] def rootMean (d : ℕ) (X : Signal) (f : ℝ → ℝ) (N : ℕ) :=
  E (iid (row X.law d) N) (fun x ↦ f (root X.prior x))

theorem rootMean_zero (d : ℕ) (X : Signal) (f : ℝ → ℝ) :
    rootMean d X f 0 = f (1 / 2) := by
  simp only [rootMean, root, posterior_empty, E_const]

theorem rootMean_unit (d : ℕ) (X : Signal) (N : ℕ) (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    rootMean d X f N ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨E_nonneg fun _ _ ↦ (hf _).1, E_le fun _ _ ↦ (hf _).2⟩

theorem rootMean_flat (d : ℕ) (X : Signal) (f : ℝ → ℝ) (N : ℕ) :
    rootMean d X f N =
      E (iid X.law (N * d)) (fun x ↦ E (iid (literals d) N)
        fun s ↦ f (posterior (rows N d ℝ (X.prior ∘ x)) s)) :=
  E_star_flat X.law (fun x s ↦ f (posterior (fun j i ↦ X.prior (x j i)) s))

theorem prior_test (hn : 0 < n) (h : d ≤ n) (hd : 0 < d) (hD : 0 ≤ D)
    (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m) (K t N : ℕ)
    (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    let X := free hd hD K t
    |E (iid (ordered h) N)
      (fun x ↦ f (prior K (t + 1) (restore v y (Prod.snd ∘ x)) v)) -
      (if N < K then rootMean d X f N else rootMean d X f 0)| ≤
        |ratio n d N - 1| +
          ↑(N * d) * variation (uniformIdx hn) (prior K t (bag y)) X := by
  intro X
  let q := prior K t (bag y)
  let g := fun (x : Fin (N * d) → ℝ) (s : Fin N → Signs d) ↦
    f (posterior (rows N d ℝ x) s)
  by_cases hNK : N < K
  · simp only [prior_restore, ite_eq_left hNK]
    rw [rootMean_flat]
    have h₁ := ordered_bound hn h (fun I ↦ g (q ∘ I)) (fun _ _ ↦ hf _)
    rw [mul_one] at h₁
    refine (abs_sub_le _ _ _).trans (add_le_add h₁ ?_)
    refine iid_test _ _ q X.prior (b := 1) ?_ (fun x ↦ E (iid (literals d) N) (g x)) ?_
    · intro a ha
      simpa only [mul_one, reference] using variation_test (uniformIdx hn) q X
        (prior_range hd hD K t (bag y)) a (b := 1) (fun _ ↦ ha _)
    · intro x
      exact (abs_E _ _).trans (E_le fun _ _ ↦ abs_le.mpr
        ⟨(neg_nonpos.mpr zero_le_one).trans (hf _).1, (hf _).2⟩)
  simp only [prior_restore, ite_eq_right hNK, rootMean_zero, E_const, sub_self, abs_zero]
  exact add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (variation_pos _ _ _))

end

end

end Papers.arxiv_2611_05981.GraphLaw
