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

public import Papers.arxiv_2611_05981.LocalReveal
public import Papers.arxiv_2611_05981.LocalGraph

/-!
# Fully observed sites and the product of their empirical priors
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

variable {d n l : ℕ} {C D : ℝ}

theorem concealed_zero (F : Instance n (d + 1)) (I : Fin l → Fin n) :
    concealed F 0 0 I = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨a, ha⟩ := GraphLaw.mem_region.mp hi
  rw [radii, ite_eq_right (Nat.not_lt_zero _), GraphLaw.hidden] at ha
  exact notMem_empty _ ha

theorem restrict_singleton (I : Fin l → Fin n) (x : Assignment n) :
    restrict {x} I = Pinning.point (project I x) := by
  refine dist_eq fun y ↦ ?_
  rw [restrict, imageLaw, wt_point]
  change (uniformSet {x}).pr (fun a ↦ project I a = y) = _
  rw [uniform_pr (singleton_nonempty _)]
  by_cases h : project I x = y <;> simp [filter_singleton, h, eq_comm (a := y)]

theorem reveal_cell {T : Finset (Assignment n)} {x : Assignment n} (hx : x ∈ T) :
    cell T (see ∅) (see ∅ x) = {x} := by
  ext y
  rw [mem_cell, mem_singleton, see_eq]
  exact ⟨fun h ↦ funext fun i ↦ h.2 i (notMem_empty _),
    fun he ↦ he.symm ▸ ⟨hx, fun _ _ ↦ rfl⟩⟩

theorem view_zero {F : Instance n (d + 1)} (hs : (models F).Nonempty)
    (I : Fin l → Fin n) (f : Test l) :
    view F 0 0 I f = full f (restrict (models F) I) := by
  rw [view, concealed_zero, trial_mean hs, full, restrict, E_image]
  refine E_congr fun x hx ↦ ?_
  rw [reveal_cell ((uniform_support hs).mp hx), restrict_singleton]

/-- Empirical priors sampled at iid uniform locations, followed by full disclosure. -/
@[expose] def empirical (hn : 0 < n) (K t : ℕ) (F : Instance n (d + 1)) (f : Test l) :=
  E (sites hn l) fun I ↦ full f (independentBits (prior K t F ∘ I))

theorem view_empirical (hd : 0 < d) (hn : 0 < n) (K t : ℕ) (L : ℝ)
    (F : Instance n (d + 1)) {f : Test l} (hf : Controls C f) :
    |E (sites hn l) (fun I ↦ view F 0 0 I f) - empirical hn K t F f| ≤
      3 * C * tupleCost hd hn K t l F + C * shortage L F := by
  have hC := hf.pos
  by_cases h : (models F).Nonempty
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hC (shortage_nonneg _ _))
    rw [tupleCost, ite_eq_left h, tupleError, empirical, ← E_sub, ← E_mul]
    refine (abs_E _ _).trans (E_mono fun I _ ↦ ?_)
    rw [view_zero h, independent_eq (prior_unit hd _ _ _)]
    exact full_diff hf _ _
  have he : shortage L F = 1 := ite_eq_right fun hh ↦ h (Abundant.nonempty hh)
  simp only [view, trial_empty h, E_const, tupleCost, ite_eq_right h, mul_zero, he, mul_one,
    zero_add, zero_sub, abs_neg]
  exact (abs_E _ _).trans (E_le fun _ _ ↦ full_abs hf _)

theorem empirical_free (hd : 0 < d) (hD : 0 ≤ D) (hn : 0 < n) (K t : ℕ)
    (F : Instance n (d + 1)) {f : Test l} (hf : Controls C f) :
    |empirical hn K t F f - copies (reveal (free hd hD K t)) f| ≤
      l * (variation (uniformIdx hn) (prior K t F) (free hd hD K t) * C) := by
  rw [copies_reveal]
  exact iid_test (uniformIdx hn) (free hd hD K t).law (prior K t F) (free hd hD K t).prior
    (b := C) (fun g hg ↦ variation_test _ _ _ (prior_range hd hD K t F) g (fun _ ↦ hg _))
    (fun p ↦ full f (independentBits p)) (fun _ ↦ full_abs hf _)

end

end

end Papers.arxiv_2611_05981.LocalLaw
