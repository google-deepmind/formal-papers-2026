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

public import Papers.arxiv_2611_05981.GraphPinned

/-!
# The one-step graph bound conditionally on the cavity formula
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation
variable {n d m N K t M : ℕ} {L u : ℝ}

theorem loss_pos (n d N M : ℕ) {a : ℝ} (ha : 0 < a) (L : ℝ) :
    0 ≤ localLoss n d N M a L := by
  unfold localLoss pinCost rare
  positivity

theorem cavity_fixed (hd : 0 < d) (hn : 0 < n) (hM : 0 < M)
    (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (hNK : N < K) (t : ℕ) (x : Fin N → Ordered n d) :
    let a := floorAt K t
    let q := prior K t (bag y)
    pinnedSite (Nat.succ_pos n) hM K (t + 1) (restore v y (Prod.snd ∘ x)) v ≤
      pinned hn hM (gibbs (bag y)) (cavityCost a q (partners x) (pattern ∘ x)) +
        M * (2 / (n + 1)) := by
  intro a q
  rw [pinnedSite, prior_restore, ite_eq_left hNK]
  split
  · next hs =>
    exact (extension v y x).pinned_error hs hd (floorAt_mem K t)
      (prior_inside hd K t (bag y)) hn hM
  exact add_nonneg (pinned_pos _ _ _ _
    (cavityCost_nonneg hd (floorAt_mem K t) (prior_inside hd K t (bag y)))) (by positivity)

theorem cavity_base (hd : 2 ≤ d) (hn : 0 < n) (h : d ≤ n) (hM : 0 < M)
    (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (hNK : N < K) (ht : (models (bag y)).Nonempty)
    (hb : Base hn (prior K t (bag y)) (floorAt K t) L (gibbs (bag y)))
    (hL : 0 < L) (hu : u ∈ Set.Icc (0 : ℝ) (1 / 6)) (hU : u ≤ 1 / (64 * L ^ 2)) :
    E (iid (ordered h) N) (fun x ↦
      pinnedSite (Nat.succ_pos n) hM K (t + 1) (restore v y (Prod.snd ∘ x)) v) ≤
        ratio n d N * (8 * coeff d u N * pinnedMean hn hM K t (bag y) +
          localLoss n d N M (floorAt K t) L) := by
  have h₁ : 0 < d := by omega
  rw [pinnedMean_eq hn hM K t _ ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hb.contraction (floorAt_mem K t) hL hd N hu hU hM) (ratio_nonneg n d N))
  refine ordered_le hn h _ _ (fun _ _ ↦ ?_) (cavity_fixed h₁ hn hM v y hNK t)
  exact add_nonneg (pinned_pos _ _ _ _ (cavityCost_nonneg h₁ (floorAt_mem K t) hb.interior))
    (by positivity)

theorem cavity_bound (hd : 2 ≤ d) (hn : 0 < n) (h : d ≤ n) (hM : 0 < M)
    (v : Fin (n + 1)) (y : FormulaDraw n (d + 1) m)
    (hNK : N < K) (t : ℕ) (X : Signal) (hX : X.envelope ≤ 7 / 2)
    (hL : 0 < L) (hu : u ∈ Set.Icc (0 : ℝ) (1 / 6)) (hU : u ≤ 1 / (64 * L ^ 2)) :
    E (iid (ordered h) N) (fun x ↦
      pinnedSite (Nat.succ_pos n) hM K (t + 1) (restore v y (Prod.snd ∘ x)) v) ≤
        ratio n d N * (8 * coeff d u N * pinnedMean hn hM K t (bag y) +
          localLoss n d N M (floorAt K t) L) + exceptional hn K t L X (bag y) := by
  have h₁ : 0 < d := by omega
  by_cases he : exceptional hn K t L X (bag y) < 2
  · obtain ⟨ht, hb⟩ := base_of_exceptional h₁ hn K t X hX _ he
    exact (cavity_base hd hn h hM v y hNK ht hb hL hu hU).trans
      (le_add_of_nonneg_right (exceptional_pos _ _ _ _ _ _))
  have hc := coeff_nonneg d N (hu.2.trans (by norm_num : (1 : ℝ) / 6 ≤ 1 / 2))
  refine (E_le fun _ _ ↦ (pinnedSite_mem h₁ _ _ _ _ _ _).2).trans
    ((le_of_not_gt he).trans (le_add_of_nonneg_left ?_))
  exact mul_nonneg (ratio_nonneg _ _ _) (add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hc) (pinnedMean_pos h₁ _ _ _ _ _))
    (loss_pos _ _ _ _ (floorAt_mem _ _).1 _))

end

end

end Papers.arxiv_2611_05981.GraphLaw
