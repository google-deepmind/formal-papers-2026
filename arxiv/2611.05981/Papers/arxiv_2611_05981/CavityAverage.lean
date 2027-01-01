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

public import Papers.arxiv_2611_05981.CavityCharge

/-!
# A finite contraction estimate on a sampled star of fixed degree
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {n d N M : ℕ} {a L v : ℝ} {q : Fin n → ℝ}

/-- The small error from random pinning at fixed tuple length. -/
@[expose] def pinCost (l M : ℕ) := √(l * ((l : ℝ) - 1) * log 2 / (4 * M))

theorem E_pinned {A : Type} [Fintype A] (μ : CoreLaw.Dist A)
    (hn : 0 < n) (hM : 0 < M) (p : CoreLaw.Dist (Assignment n))
    (f : A → CoreLaw.Dist (Assignment n) → ℝ) :
    E μ (fun x ↦ pinned hn hM p (f x)) = pinned hn hM p (fun r ↦ E μ (fun x ↦ f x r)) := by
  unfold pinned afterPin
  rw [E_comm μ]
  refine E_congr fun u _ ↦ ?_
  rw [E_comm μ]
  exact E_congr fun _ _ ↦ E_comm μ _ _

theorem charge_mean (hn : 0 < n) (hM : 0 < M) (p : CoreLaw.Dist (Assignment n))
    (q : Fin n → ℝ) (d N : ℕ) (a : ℝ) :
    E (sites hn (N * d)) (fun I ↦ E (iid (literals d) N) (fun s ↦
      pinned hn hM p (cavityCost a q I s))) =
      8 / a ^ N * pinned hn hM p (deviation hn (N * d)) +
        8 * pinned hn hM p (meanGap hn q d N) := by
  simp only [E_pinned, cavityCost, E_add, E_const, E_mul]
  simp only [pinned, afterPin, E_add, E_mul, meanGap, deviation, defect]

/-- Error term in the averaged cavity inequality for one degree. -/
@[expose] def localLoss (n d N M : ℕ) (a L : ℝ) :=
  8 / a ^ N * pinCost (N * d) M + 16 / a ^ N * rare n M L + M * (2 / (n + 1))

theorem Base.contraction {hn : 0 < n} {p : CoreLaw.Dist (Assignment n)}
    (h : Base hn q a L p) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hL : 0 < L) (hd : 2 ≤ d) (N : ℕ) (hv : v ∈ Set.Icc (0 : ℝ) (1 / 6))
    (hV : v ≤ 1 / (64 * L ^ 2)) (hM : 0 < M) :
    E (sites hn (N * d)) (fun I ↦ E (iid (literals d) N) (fun s ↦
      pinned hn hM p (cavityCost a q I s) + M * (2 / (n + 1)))) ≤
      8 * coeff d v N * pinned hn hM p (discrepancy hn q) + localLoss n d N M a L := by
  simp only [E_add, E_const, charge_mean]
  have hh := mul_le_mul_of_nonneg_left (factorization hn hM p (N * d))
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) (pow_nonneg ha.1.le N))
  rw [localLoss, pinCost, show 16 / a ^ N = 8 * (2 / a ^ N) by ring]
  linarith only [hh, h.mean ha hL hd N hv hV hM]

end

end

end Papers.arxiv_2611_05981.Ordinary
