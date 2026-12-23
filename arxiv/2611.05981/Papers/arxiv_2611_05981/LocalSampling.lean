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

public import Papers.arxiv_2611_05981.LocalView

/-!
# Signed test estimates for sampling with and without replacement
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

open Augmentation Filter
open scoped Topology

variable {n d l N m : ℕ} {C α : ℝ}

theorem skip_abs (hn : 0 < n) (v : Fin (n + 1))
    (f : (Fin l → Fin (n + 1)) → ℝ) (hf : ∀ x, |f x| ≤ C) :
    |E (sites (Nat.succ_pos n) l) f - E (sites hn l) (fun I ↦ f (skip v ∘ I))| ≤
        l * (2 * C / (n + 1)) := by
  have hp := sites_skip hn v (fun I ↦ C + f I) (b := 2 * C)
    (fun I ↦ ⟨by linarith only [(abs_le.mp (hf I)).1],
      by linarith only [(abs_le.mp (hf I)).2]⟩)
  have hm := sites_skip hn v (fun I ↦ C - f I) (b := 2 * C)
    (fun I ↦ ⟨by linarith only [(abs_le.mp (hf I)).2],
      by linarith only [(abs_le.mp (hf I)).1]⟩)
  simp only [E_add, E_sub, E_const] at hp hm
  change |E _ _ - E (sites hn l) (fun I ↦ f (v.succAbove ∘ I))| ≤ _
  exact abs_le.mpr ⟨by linarith only [hm], by linarith only [hp]⟩

theorem ordered_abs (hn : 0 < n) (h : d ≤ n)
    (g : (Fin (N * d) → Fin n) → (Fin N → Signs d) → ℝ) (hg : ∀ I s, |g I s| ≤ C) :
    |E (iid (ordered h) N) (fun x ↦ g (partners x) (pattern ∘ x)) -
      E (sites hn (N * d)) (fun I ↦ E (iid (literals d) N) (g I))| ≤
        |ratio n d N - 1| * (2 * C) := by
  have hh := ordered_bound hn h (fun I s ↦ C + g I s) (b := 2 * C) (fun I s ↦
    ⟨by linarith only [(abs_le.mp (hg I s)).1], by linarith only [(abs_le.mp (hg I s)).2]⟩)
  simp only [E_add, E_const, add_sub_add_left_eq_sub] at hh
  exact hh

/-- Replacement of a sampled tail by cavity labels and of the ordered partners by fresh labels. -/
@[expose] def sampleError (n d N l : ℕ) (C : ℝ) :=
  l * (2 * C / (n + 1)) + |ratio n d N - 1| * (2 * C)

theorem sampleError_zero (d N l : ℕ) (C : ℝ) :
    Tendsto (fun n ↦ sampleError n d N l C) atTop (𝓝 0) := by
  have he := (tendsto_const_nhds (x := 2 * C)).div_atTop
    (tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right (b := (1 : ℝ)) zero_le_one)
      tendsto_natCast_atTop_atTop)
  have hh := (he.const_mul (l : ℝ)).add (((ratio_limit d N).sub_const 1).abs.mul_const (2 * C))
  rw [sub_self, abs_zero, zero_mul, mul_zero, add_zero] at hh
  exact hh

theorem replace_error (hn : 0 < n) (h : d ≤ n) (v : Fin (n + 1))
    (y : FormulaDraw n (d + 1) m) (r b : ℕ) (hb : b ≤ l) (N : ℕ)
    {f : Test (l + 1)} (hf : Controls C f) :
    |E (iid (ordered h) N) (fun x ↦ E (sites (Nat.succ_pos n) l) fun J ↦
        view (rebuild v y x) r (b + 1) (Fin.cons v J) f) -
      E (iid (literals d) N) (fun s ↦ E (sites hn (l + N * d)) fun J ↦
        view (bag y) r b J (pull l s f))| ≤ sampleError n d N l C := by
  let g := fun (I : Fin (N * d) → Fin n) s ↦ E (sites hn l) fun J ↦
    view (bag y) r b (Fin.append J I) (pull l s f)
  have hg (I s) : |g I s| ≤ C :=
    (abs_E _ _).trans (E_le fun _ _ ↦ view_pull_abs _ _ _ _ _ _ hf)
  have he := ordered_abs hn h g hg
  rw [E_comm (sites hn (N * d))] at he
  have hm (s) : E (sites hn (N * d)) (fun I ↦ g I s) =
      E (sites hn (l + N * d)) (fun J ↦ view (bag y) r b J (pull l s f)) := by
    unfold g sites
    rw [E_comm, E_iid_append (j := l)]
  simp only [hm] at he
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ he)
  rw [← E_sub]
  refine (abs_E _ _).trans (E_le fun x _ ↦ ?_)
  have ht := skip_abs hn v (l := l) (fun J ↦ view (rebuild v y x) r (b + 1)
    (Fin.cons v J) f) (fun _ ↦ view_abs _ _ _ _ hf)
  have hx (J : Fin l → Fin n) : Fin.cons v (skip v ∘ J) = prependRoot v J := rfl
  simp only [hx, view_rebuild v y x r hb] at ht
  exact ht

end

end

end Papers.arxiv_2611_05981.LocalLaw
