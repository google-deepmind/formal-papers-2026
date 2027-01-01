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

public import Papers.arxiv_2611_05981.GraphEmpirical
public import Papers.arxiv_2611_05981.GraphCount
public import Papers.arxiv_2611_05981.CavityAverage

/-!
# The pinned discrepancy at a fixed cutoff and depth
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter Augmentation
open scoped Topology

variable {n d K t M : ℕ} {α L : ℝ}

/-- Uniform solution distribution. Values at an unsatisfiable instance are discarded. -/
@[expose] def gibbs (F : Instance n (d + 1)) := uniformSet (models F)

open scoped Classical in
/-- Cost at a specified site, averaged over pins of random length less than M. -/
@[expose] def pinnedSite (hn : 0 < n) (hM : 0 < M) (K t : ℕ)
    (F : Instance n (d + 1)) (v : Fin n) : ℝ :=
  if (models F).Nonempty then
    pinned hn hM (gibbs F) (siteError v (prior K t F v))
  else 0

/-- Cost averaged over sites, pins and solutions. -/
@[expose] def pinnedMean (hn : 0 < n) (hM : 0 < M) (K t : ℕ)
    (F : Instance n (d + 1)) : ℝ :=
  E (uniformIdx hn) (pinnedSite hn hM K t F)

/-- Cost averaged over the finite graph. -/
@[expose] def pinnedGraph (d K t : ℕ) (hM : 0 < M) (i : Index) :=
  random d i (pinnedMean (positive d i.1) hM K t)

theorem pinned_pos (hn : 0 < n) (hM : 0 < M) (p : CoreLaw.Dist (Assignment n))
    (f : CoreLaw.Dist (Assignment n) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ pinned hn hM p f :=
  E_nonneg fun _ _ ↦ E_nonneg fun _ _ ↦ E_nonneg fun _ _ ↦ hf _

theorem pinnedSite_mem (hd : 0 < d) (hn : 0 < n) (hM : 0 < M) (K t : ℕ)
    (F : Instance n (d + 1)) (v : Fin n) :
    pinnedSite hn hM K t F v ∈ Set.Icc (0 : ℝ) 2 := by
  unfold pinnedSite
  split
  · exact ⟨pinned_pos _ _ _ _ (fun _ ↦ hd_nonneg _ _),
      E_le fun _ _ ↦ E_le fun _ _ ↦ E_le fun _ _ ↦ hd_le (marg_mem _ _)
        ((prior_inside hd K t F v).unit (floorAt_mem K t).1)⟩
  exact ⟨le_rfl, by norm_num⟩

theorem pinnedMean_pos (hd : 0 < d) (hn : 0 < n) (hM : 0 < M) (K t : ℕ)
    (F : Instance n (d + 1)) : 0 ≤ pinnedMean hn hM K t F :=
  E_nonneg fun _ _ ↦ (pinnedSite_mem hd hn hM K t F _).1

theorem pinnedMean_eq (hn : 0 < n) (hM : 0 < M) (K t : ℕ)
    (F : Instance n (d + 1)) (hF : (models F).Nonempty) :
    pinnedMean hn hM K t F = pinned hn hM (gibbs F) (discrepancy hn (prior K t F)) := by
  refine Eq.trans ?_ (E_pinned (uniformIdx hn) hn hM (gibbs F)
    (fun v ↦ siteError v (prior K t F v)))
  exact E_congr fun v _ ↦ by rw [pinnedSite, ite_eq_left hF]

theorem pinnedGraph_mem (hd : 0 < d) (K t : ℕ) (hM : 0 < M) (i : Index) :
    pinnedGraph d K t hM i ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨E_nonneg fun _ _ ↦ pinnedMean_pos hd _ _ _ _ _,
    E_le fun _ _ ↦ E_le fun _ _ ↦ (pinnedSite_mem hd _ _ _ _ _ _).2⟩

/-- Charge two units whenever the solution count fails, and enough to absorb any
violation of the envelope on the remaining graphs. -/
@[expose] def exceptional (hn : 0 < n) (K t : ℕ) (L : ℝ) (X : Signal)
    (F : Instance n (d + 1)) :=
  2 * shortage L F + 4 * |empirical hn K t F G - reference X G|

theorem exceptional_pos (hn : 0 < n) (K t : ℕ) (L : ℝ) (X : Signal)
    (F : Instance n (d + 1)) : 0 ≤ exceptional hn K t L X F :=
  add_nonneg (mul_nonneg (by norm_num) (shortage_nonneg _ _))
    (mul_nonneg (by norm_num) (abs_nonneg _))

theorem exceptional_zero (hd : 0 < d) (hD : 0 ≤ (d + 1) * α) (K t : ℕ)
    (h : Enough d α L) :
    Tendsto (fun i ↦ random d i (exceptional (positive d i.1) K t L (free hd hD K t)))
      (density α) (𝓝 0) := by
  unfold Enough at h
  have he := (h.const_mul 2).add ((empirical_limit hd hD K t G).const_mul 4)
  simpa only [random, exceptional, E_add, E_mul, mul_zero, add_zero] using he

theorem base_of_exceptional (hd : 0 < d) (hn : 0 < n) (K t : ℕ)
    (X : Signal) (hX : X.envelope ≤ 7 / 2) (F : Instance n (d + 1))
    (h : exceptional hn K t L X F < 2) :
    (models F).Nonempty ∧ Base hn (prior K t F) (floorAt K t) L (gibbs F) := by
  have he : Abundant L F := by
    by_contra ha
    unfold Abundant at ha
    rw [exceptional, shortage, ite_eq_right ha] at h
    linarith only [h, abs_nonneg (empirical hn K t F G - reference X G)]
  refine ⟨he.nonempty, prior_inside hd K t F, ?_, he.atom⟩
  change empirical hn K t F G ≤ 4
  change reference X G ≤ 7 / 2 at hX
  unfold exceptional at h
  linarith only [h, shortage_nonneg L F, hX, le_abs_self (empirical hn K t F G - reference X G)]

end

end

end Papers.arxiv_2611_05981.GraphLaw
