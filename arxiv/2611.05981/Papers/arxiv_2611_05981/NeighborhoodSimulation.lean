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

public import Papers.arxiv_2611_05981.NeighborhoodGrow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive comparison for a full neighborhood
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ} {b : ℕ} {H r t : ℕ} {o w : Fin n}
  {L M N : Ledger n k} {c : RandomClause n k}
variable {f : Multiset (RandomClause n k) → ℝ} {ε : ℝ}

/-- Induction on the remaining radius. The row comparison is uniform
in the explored history, even when the other requests have different heights. -/
theorem Scale.simulate (h : Scale n k b μ) (z : Assignment n) (o : Fin n) (H : ℕ)
    (hf : Pay f) (t : ℕ) : Simulates μ z o H b f t := by
  induction t with
  | zero => exact simulate_zero _ _ _ _ _ _
  | succ t ih =>
    intro L v hw hv hb g hg ε he hd
    let e := ε + error k (t + 1) - 2 * loss k
    have he' : 0 ≤ e := by
      have hr : 1 ≤ (cost k (t + 1) : ℝ) := by exact_mod_cast cost_pos k (t + 1)
      unfold e error
      linarith only [he, mul_le_mul_of_nonneg_right hr (loss_pos k).le]
    let G (s : Signs k) := avg (iid (mass (active (k - 1)) μ t) (s.1 * (k - 1)))
      fun x ↦ g (grow s x)
    have hG : Pay G := fun _ ↦
      ((tree_prob (active (k - 1)) h.pos t).tuple _).unit fun _ ↦ hg _
    let F (x : Cloud (Item k z v)) :=
      remaining μ z (insert v L.done) (L.form + block x) f
    have hF : Pay F := fun _ ↦ remaining_unit h.pos _ _ _ hf
    have ht := h.compare hv.2.1 hw.sub (by omega) hG hF he' (fun _ hj _ hc ↦
      ih.children h.pos hw hv hb hg he hd hj hc)
    rw [grow_avg (r := t) (S := active (k - 1)) h.pos hg, value, peel h.pos z v _ _ hf]
    refine ht.trans_eq ?_
    unfold e
    ring

/-- The root comparison only needs a payoff bound on completed trees,
where the remaining clauses avoid every interior vertex. -/
theorem Scale.root (h : Scale n k b μ) (z : Assignment n) (o : Fin n) (hf : Pay f)
    (hb : 1 + cost k H ≤ b) {g : Sample k H → ℝ} (hg : Pay g) (he : 0 ≤ ε)
    (hd : ∀ (L : Ledger n k) (x : Sample k H),
      Well L z o H → L.pending H = ∅ → L.seen.card ≤ b → Seal L z H o x →
        g x ≤ value μ z f L + ε) :
    avg (mass (active (k - 1)) μ H) g ≤ remaining μ z ∅ 0 f + ε + error k H := by
  have hr : Ready (start k o) H H o := by simp [Ready, start]
  have hs : (start k o).seen.card + cost k H ≤ b := by simpa [start] using hb
  have hv : value μ z f (start k o) = remaining μ z ∅ 0 f := by
    simp [value, start, Ledger.form]
  rw [← hv]
  refine h.simulate z o H hf H (start k o) o (well_start _ _ _ _) hr hs g hg ε he ?_
  intro L x hl hx
  refine hd L x hl.well ?_ (hl.card.trans hs) hx
  rw [hl.pending]
  ext u
  exact iff_of_false (fun h ↦ (mem_sdiff.mp h).2 (mem_pending.mp (mem_sdiff.mp h).1).1)
    (notMem_empty _)

end

end

end Papers.arxiv_2611_05981.Neighborhood
