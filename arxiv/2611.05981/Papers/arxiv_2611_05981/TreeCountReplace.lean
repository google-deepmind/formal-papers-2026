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

public import Papers.arxiv_2611_05981.TreeCountSlice

/-!
# Exchange of a child subtree preserves the other clauses
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m k H L r s t d : ℕ} {F : Formula n m} {I K : Finset (Fin m)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {U V R P : Finset (Fin n)}
variable {c : Bool}

theorem outside_child (hv : v ∈ layer F I o r) (hj : j ∈ branches F I o r v)
    (hu : u ∈ (F j).vars.erase v) : v ∉ below F I o t (r + 1) u :=
  fun hh ↦ children_deeper (t := t) hv hj (mem_biUnion.mpr ⟨u, hu, hh⟩) (layer_near hv)

/-- Prior to imposing j, any one of its child subtrees can be replaced
by any sample from its conditional support. -/
theorem slice_replace (ha : ForestAt F I o H) (ht : r + 1 + t ≤ H)
    (hv : v ∈ layer F I o r) (hj : j ∈ branches F I o r v) (hu : u ∈ (F j).vars.erase v)
    (hk : K ⊆ branches F I o r v) (hn : j ∉ K)
    (hy : y ∈ slice F I o t r v x R K c) {z : Assignment n}
    (hz : z ∈ supportAt F I x (below F I o t (r + 1) u) R) :
    (fun i ↦ if i ∈ below F I o t (r + 1) u then z i else y i) ∈ slice F I o t r v x R K c := by
  have h := mem_slice.mp hy
  have hp := outside_child (t := t) hv hj hu
  refine mem_slice.mpr ⟨by simpa [hp] using h.bit, ?_, ?_⟩
  · intro a ha' w hw
    by_cases he : w = u
    · subst w
      exact supportAt_local hz fun i hi ↦ ite_eq_left hi
    refine supportAt_local (h.part a ha' w hw) ?_
    intro i hi
    exact ite_eq_right fun hi' ↦ he (below_unique ha ht (child_layer hv ha' hw)
      (child_layer hv hj hu) hi hi')
  · intro a ha'
    obtain ⟨w, hw⟩ := h.sat a ha'
    obtain ⟨hw, he⟩ := mem_sat.mp hw
    refine ⟨w, mem_sat.mpr ⟨hw, Eq.trans (ite_eq_right ?_) he⟩⟩
    intro h'
    have hne : w ≠ v := by rintro rfl; exact hp h'
    have e := children_unique ha ht hv hj (hk ha') (mem_biUnion.mpr ⟨u, hu, h'⟩)
      (mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hne, hw⟩, self_below _ _ _ _ _ _⟩)
    exact hn (e.symm ▸ ha')

theorem slice_ratio (ha : ForestAt F I o H) (ht : r + 1 + t ≤ H)
    (hx : Satisfies F I x) (hv : v ∈ layer F I o r) (hj : j ∈ branches F I o r v)
    (hu : u ∈ (F j).vars.erase v) (hk : K ⊆ branches F I o r v) (hn : j ∉ K) (c b : Bool) :
    (((slice F I o t r v x R K c).filter fun y ↦ y u = b).card : ℝ) =
      (slice F I o t r v x R K c).card * probAt F I x (below F I o t (r + 1) u) R u b := by
  let A := slice F I o t r v x R K c
  let V := below F I o t (r + 1) u
  have he := exchange_count (A := A) (V := V) (G := F) (J := I) (x := x) (P := R)
    (fun _ hy ↦ (mem_slice.mp hy).part j hj u hu)
    (fun _ hy _ hz ↦ slice_replace ha ht hv hj hu hk hn hy hz) (self_below _ _ _ _ _ _) b
  have hp : 0 < (supportAt F I x V R).card := card_pos.mpr ⟨x, extensions_self F I hx _ _⟩
  rw [probAt_eq hx, ← mul_div_assoc, eq_div_iff (Nat.cast_pos.mpr hp).ne']
  exact_mod_cast he

end

end

end Papers.arxiv_2611_05981.Reveal
