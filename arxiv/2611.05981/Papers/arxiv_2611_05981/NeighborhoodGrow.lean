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

public import Papers.arxiv_2611_05981.NeighborhoodSiblings
import Mathlib.Tactic.Linarith

/-!
# Reassembling the child requests at a vertex
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ} {b : ℕ} {H r t : ℕ} {o w : Fin n}
  {L M N : Ledger n k} {c : RandomClause n k}
variable {s : Signs k} {a : Fin s.1 → RowClause k z v}
variable {f : Multiset (RandomClause n k) → ℝ}

theorem cost_step (hj : j < k ^ 4) (t l : ℕ) :
    l + j * (k - 1) + j * (k - 1) * cost k t ≤ l + cost k (t + 1) := by
  have h := cost_succ hj t
  rw [mul_add, mul_one] at h
  omega

theorem Ready.pending (h : Ready L H (t + 1) v) : v ∈ L.pending H :=
  mem_pending.mpr ⟨h.1, by have := h.2.2; omega, h.2.1⟩

theorem Well.kids_ready (hw : Well L z o H) (hv : Ready L H (t + 1) v)
    (hc : RowClean z v L.seen a) (i) : Ready (Neighborhood.advance L s a) H t (kids a i) := by
  have hh := hw.new_child hv.1 hc (show kids a i ∈ children a from mem_image_of_mem _ (mem_univ i))
  refine ⟨hh.1, hh.2.2, ?_⟩
  rw [hh.2.1]
  have := hv.2.2
  omega

theorem after_children (hv : v ∉ L.done) (hj : s.1 < k ^ 4) (hc : RowClean z v L.seen a)
    (hm : Processed (advance L s a) M z o H (s.1 * (k - 1) * cost k t) (children a)) :
    Processed L M z o H (cost k (t + 1)) {v} := by
  refine ⟨hm.well, (advance_extends hv s a).trans hm.ext, ?_, hm.card.trans ?_⟩
  · rw [hm.pending, (advance_pending hc).1, sdiff_singleton_eq_erase]
  · rw [advance_card hc]
    exact cost_step hj _ _

/-- Estimate at a fixed sign list and any eligible assignment of labels. -/
theorem Simulates.children (hs : Simulates μ z o H b f t) (hu : 0 ≤ μ)
    (hw : Well L z o H) (hv : Ready L H (t + 1) v)
    (hb : L.seen.card + cost k (t + 1) ≤ b)
    {g : Sample k (t + 1) → ℝ} (hg : Pay g) {ε : ℝ} (he : 0 ≤ ε)
    (hd : ∀ M x, Processed L M z o H (cost k (t + 1)) {v} → Seal M z (t + 1) v x →
      g x ≤ value μ z f M + ε)
    (hj : s.1 < k ^ 4) (hc : RowClean z v L.seen a) :
    avg (iid (mass (active (k - 1)) μ t) (s.1 * (k - 1))) (fun x ↦ g (grow s x)) ≤
      remaining μ z (insert v L.done) (L.form + block (tag s a)) f +
        (ε + error k (t + 1) - 2 * loss k) := by
  have hsize : (advance L s a).seen.card + s.1 * (k - 1) * cost k t ≤ b := by
    rw [advance_card hc]
    exact (cost_step hj _ _).trans hb
  have hh := hs.many hu (hw.advance hv.pending hj hc) (kids a) (kids_inj hc)
    (hw.kids_ready hv hc) hsize (fun x ↦ g (grow s x)) (fun _ ↦ hg _) he
  refine (hh (fun M x hm hx ↦ hd M (grow s x)
    (after_children hv.2.1 hj hc hm) (seal_grow hm.ext hx))).trans ?_
  rw [value, advance_form hv.2.1, add_assoc]
  exact add_le_add le_rfl (by linarith only [error_succ hj t])

end

end

end Papers.arxiv_2611_05981.Neighborhood
