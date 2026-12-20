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

public import Papers.arxiv_2611_05981.GraphReference

/-!
# Support of the bounded degree reference probabilities
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation

variable {n d m N K t : ℕ} {D : ℝ}

theorem posterior_empty (p : Fin 0 → Fin d → ℝ) (s : Fin 0 → Signs d) :
    posterior p s = 1 / 2 := by norm_num [posterior, normalizer, weight]

theorem advance_range (X : Signal) (hd : 0 < d) (hD : 0 ≤ D) (K : ℕ) (j : Option (Fin K))
    (p : Fin (deg j) → Fin d → ℝ) (s : Fin (deg j) → Signs d)
    (h : ∀ l i, ∃ x, X.prior x = p l i) :
    ∃ x, (advance X hd hD K).prior x = posterior p s := by
  choose y hy using h
  let z : Fin (deg j) → Row X.Sample d :=
    fun l ↦ (fun i ↦ (y l i, (s l).2 i), (s l).1)
  have he : array X.prior z = p := funext fun l ↦ funext fun i ↦ hy l i
  refine ⟨⟨j, z⟩, ?_⟩
  change posterior (array X.prior z) (labels z) = posterior p s
  rw [he]
  rfl

theorem advance_half (X : Signal) (hd : 0 < d) (hD : 0 ≤ D) (K : ℕ) :
    ∃ x, (advance X hd hD K).prior x = 1 / 2 :=
  (posterior_empty (d := d) Fin.elim0 Fin.elim0) ▸
    advance_range X hd hD K none Fin.elim0 Fin.elim0 (fun l ↦ Fin.elim0 l)

/-- The sample space suffices here, even for degree states of Poisson probability zero. -/
theorem prior_range (hd : 0 < d) (hD : 0 ≤ D) (K t : ℕ) (F : Instance n (d + 1)) (v : Fin n) :
    ∃ x, (free hd hD K t).prior x = prior K t F v := by
  induction t generalizing n with
  | zero => exact ⟨false, rfl⟩
  | succ t ih =>
    cases n with
    | zero => exact Fin.elim0 v
    | succ n =>
      obtain ⟨m, N, y, x, rfl⟩ := represent v F
      rw [prior_restore]
      split
      · next h =>
        exact advance_range (free hd hD K t) hd hD K (some ⟨N, h⟩)
          (matrix (prior K t (bag y)) (partners x)) (pattern ∘ x)
          (fun _ _ ↦ ih (bag y) _)
      exact advance_half (free hd hD K t) hd hD K

/-- An arbitrary test has a uniform bound when restricted to this finite support. -/
theorem prior_bounded (hd : 0 < d) (hD : 0 ≤ D) (K t : ℕ) (f : ℝ → ℝ) :
    ∃ b : ℝ, 0 < b ∧ (∀ x, |f ((free hd hD K t).prior x)| ≤ b) ∧
      ∀ (n : ℕ) (F : Instance n (d + 1)) (v : Fin n), |f (prior K t F v)| ≤ b := by
  let X := free hd hD K t
  let b := ∑ x, |f (X.prior x)|
  have hb : 0 ≤ b := sum_nonneg fun _ _ ↦ abs_nonneg _
  have he (x) : |f (X.prior x)| ≤ b + 1 :=
    (single_le_sum (f := fun y ↦ |f (X.prior y)|) (fun _ _ ↦ abs_nonneg _) (mem_univ x)).trans
      (le_add_of_nonneg_right zero_le_one)
  refine ⟨b + 1, by positivity, he, ?_⟩
  intro n F v
  obtain ⟨x, hx⟩ := prior_range hd hD K t F v
  exact hx ▸ he x

end

end

end Papers.arxiv_2611_05981.GraphLaw
