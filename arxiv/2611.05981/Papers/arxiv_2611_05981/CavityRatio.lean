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

public import Papers.arxiv_2611_05981.CavityInterior
public import Papers.arxiv_2611_05981.HellingerUnpin
public import Papers.arxiv_2611_05981.PinVariance

/-!
# Averaging normalized weight discrepancies on the deleted formula
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {n d N : ℕ} {a v : ℝ} {q : Fin n → ℝ}

/-- A vector of site probabilities arranged by clause and child position. -/
@[expose] def matrix (q : Fin n → ℝ) (I : Fin (N * d) → Fin n) :=
  rows N d ℝ (q ∘ I)

/-- Normalized squared discrepancy between root weights for a sampled star. -/
@[expose] def gapRatio (p : CoreLaw.Dist (Assignment n)) (q : Fin n → ℝ)
    (I : Fin (N * d) → Fin n) (s : Fin N → Signs d) :=
  weightGap (children p I) (matrix q I) s / normalizer (matrix q I) s

/-- Expected normalized discrepancy under independent child labels and signs. -/
@[expose] def meanGap (hn : 0 < n) (q : Fin n → ℝ) (d N : ℕ)
    (p : CoreLaw.Dist (Assignment n)) :=
  E (sites hn (N * d)) fun I ↦ E (iid (literals d) N) fun s ↦ gapRatio p q I s

theorem gapRatio_mem (hd : 0 < d) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hq : ∀ i, Inside a (q i)) (p : CoreLaw.Dist (Assignment n))
    (I : Fin (N * d) → Fin n) (s : Fin N → Signs d) :
    gapRatio p q I s ∈ Set.Icc (0 : ℝ) (2 / a ^ N) := by
  have hr : ∀ j i, Inside a (matrix q I j i) := fun _ _ ↦ hq _
  have hl := normalizer_floor hd ha hr s
  have hh := pow_pos ha.1 N
  have hf : 0 < normalizer (matrix q I) s := (mul_pos (by norm_num) hh).trans_le hl
  refine ⟨div_nonneg (weightGap_nonneg _ _ _) hf.le, ?_⟩
  have hu (b : Bool) :
      gap (weight b (children p I) s) (weight b (matrix q I) s) ≤ 2 := by
    have hp := weight_mem b _ s (children_mem p I)
    have hx := weight_mem b _ s (fun j i ↦ (hr j i).unit ha.1)
    exact (gap_sum hp.1 hx.1).trans (by linarith only [hp.2, hx.2])
  rw [gapRatio, div_le_div_iff₀ hf hh, weightGap, Fintype.sum_bool]
  linarith only [hl, mul_le_mul_of_nonneg_right (add_le_add (hu true) (hu false)) hh.le]

theorem meanGap_le (hn : 0 < n) (hd : 2 ≤ d) (N : ℕ)
    (hq : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1) (hG : E (uniformIdx hn) (fun i ↦ G (q i)) ≤ 4)
    (hv : v ∈ Set.Icc (0 : ℝ) (1 / 6)) (p : CoreLaw.Dist (Assignment n))
    (hV : v ≤ E (uniformIdx hn) (fun i ↦ marg p i * (1 - marg p i))) :
    meanGap hn q d N p ≤ coeff d v N * discrepancy hn q p := by
  let f := fun (x : Fin N → Fin d → Fin n) (s : Fin N → Signs d) ↦
    weightGap (fun j i ↦ marg p (x j i)) (fun j i ↦ q (x j i)) s /
      normalizer (fun j i ↦ q (x j i)) s
  have he := E_star_flat (uniformIdx hn) f
  have hi := fixed_degree hd N (marg_mem p) hq hG hv hV
  exact he.ge.trans hi

theorem discrepancy_mem (hn : 0 < n) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (p : CoreLaw.Dist (Assignment n)) : discrepancy hn q p ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨E_nonneg fun _ _ ↦ hd_nonneg _ _, E_le fun i _ ↦ hd_le (marg_mem _ _) (hq i)⟩

end

end

end Papers.arxiv_2611_05981.Ordinary
