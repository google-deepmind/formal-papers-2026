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

public import Papers.arxiv_2611_05981.OrdinaryCut

/-!
# Iteration on bounded-degree trees with a revealed boundary
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {d K t : ℕ} {D v : ℝ}

theorem advance_prior (X : Signal) (h₁ : 0 < d) (hD : 0 ≤ D) (K : ℕ) (f : ℝ → ℝ) :
    E (advance X h₁ hD K).law (fun a ↦ f ((advance X h₁ hD K).prior a)) =
      avg hD K (fun N ↦ E (iid (row X.law d) N) (fun x ↦ f (root X.prior x))) := by
  rw [show E _ _ = (advance X h₁ hD K).test (fun a _ ↦ f a) from rfl, advance_test]
  exact E_congr fun i _ ↦ prior_tilt X h₁ (deg i) f

theorem Window.step_bound (h : Window d D) (X : Signal) (hG : X.envelope ≤ 4) (K : ℕ) :
    (advance X (by have := h.width; omega : 0 < d) h.rate K).envelope ≤ 7 / 2 := by
  rw [Signal.envelope, advance_prior]
  let z : ℝ := 1 + 6 * (1 / 3 : ℝ) ^ d
  have hz : 1 ≤ z := le_add_of_nonneg_right (by positivity)
  have hs : HasSum (fun N ↦ pois D N * (1 + 2 * z ^ N)) (1 + 2 * exp (D * (z - 1))) := by
    exact ((pois_total D).add ((pois_power D z).mul_left 2)).congr_fun fun _ ↦ by ring
  have h₁ : 0 < d := by have := h.width; omega
  exact (avg_le h.rate K hs (fun N ↦ envelope_degree h₁ X.interior hG N) fun i ↦
    by rw [pow_zero]; linarith only [one_le_pow₀ hz (n := i)]).trans h.odds

theorem Signal.info_bounds (X : Signal) : X.info ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨E_nonneg fun _ _ ↦ hd_nonneg _ _, E_le fun x _ ↦ hd_le (X.unit x) (X.closed x)⟩

theorem Window.contraction (h : Window d D) (X : Signal) (hG : X.envelope ≤ 4)
    (hv : v ∈ Set.Icc (0 : ℝ) (1 / 6)) (hV : v ≤ X.variance) (K : ℕ) :
    (advance X (by have := h.width; omega : 0 < d) h.rate K).info ≤
      2 * meanCoeff d v D * X.info := by
  have hs : HasSum (fun N ↦ pois D N * (2 * coeff d v N * X.info))
      (2 * meanCoeff d v D * X.info) :=
    (((coeff_sum D v d).mul_left 2).mul_right X.info).congr_fun fun _ ↦ by ring
  rw [show (advance X _ _ K).info = (advance X _ _ K).test (fun a b ↦ hd b a) from rfl,
    advance_test]
  refine avg_le h.rate K hs (fun N ↦ step_info X h.width N hG hv hV) (fun i ↦ ?_)
  have hn := coeff_nonneg d i (show v ≤ 1 / 2 by linarith [hv.2])
  have hz : coeff d v 0 = 0 := by simp [coeff]
  rw [hz, mul_zero, zero_mul]
  exact mul_nonneg (by positivity) X.info_bounds.1

/-- Ordinary recursion of the pair of marginals for a finite cutoff. -/
@[expose] def tree (h₁ : 0 < d) (hD : 0 ≤ D) (K : ℕ) (X : Signal) : ℕ → Signal
  | 0 => X
  | t + 1 => advance (tree h₁ hD K X t) h₁ hD K

/-- Free-boundary tree initialized at the unbiased bit. -/
@[expose] def free (h₁ : 0 < d) (hD : 0 ≤ D) (K t : ℕ) := tree h₁ hD K center t

/-- A root experiment with free depth-`t` priors at the revealed depth-`r` boundary. -/
@[expose] def boundary (h₁ : 0 < d) (hD : 0 ≤ D) (K t r : ℕ) :=
  tree h₁ hD K (reveal (free h₁ hD K t)) r

theorem Window.tree_envelope (h : Window d D) (h₁ : 0 < d) (X : Signal) (hX : X.envelope ≤ 7 / 2)
    (K t : ℕ) : (tree h₁ h.rate K X t).envelope ≤ 7 / 2 := by
  induction t with
  | zero => exact hX
  | succ t ih => exact h.step_bound _ (ih.trans (by norm_num)) K

theorem Window.free_envelope (h : Window d D) (h₁ : 0 < d) (K t : ℕ) :
    (free h₁ h.rate K t).envelope ≤ 7 / 2 := by
  apply h.tree_envelope
  change E fair (fun _ ↦ G (1 / 2)) ≤ 7 / 2
  rw [E_const]
  norm_num [G, min_def]

theorem Window.boundary_envelope (h : Window d D) (h₁ : 0 < d) (K t r : ℕ) :
    (boundary h₁ h.rate K t r).envelope ≤ 7 / 2 := by
  apply h.tree_envelope
  rw [Signal.envelope, reveal_prior]
  exact h.free_envelope _ _ _

end

end

end Papers.arxiv_2611_05981.Ordinary
