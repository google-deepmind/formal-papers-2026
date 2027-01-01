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

public import Papers.arxiv_2611_05981.NeighborhoodRequest
import Mathlib.Tactic.Ring

/-!
# Sequential exposure below an independent tuple of children
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ} {b : ℕ} {H r t : ℕ} {o w : Fin n}
  {L M N : Ledger n k} {c : RandomClause n k}
variable {f : Multiset (RandomClause n k) → ℝ} {ε : ℝ}

theorem image_tail (p : Fin (j + 1) → Fin n) :
    univ.image p = {p 0} ∪ univ.image (fun i : Fin j ↦ p i.succ) := by
  ext v
  simp only [mem_image, mem_univ, true_and, mem_union, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨_, rfl⟩

theorem Processed.ready (h : Processed L M z o H b V) (hv : Ready L H t v)
    (hn : v ∉ V) : Ready M H t v :=
  ⟨h.ext.seen hv.1, h.fresh hv.1 hv.2.1 hn, by rw [h.ext.level _ hv.1, hv.2.2]⟩

/-- The child histories are independent under the tree law. The finite
formula can therefore inspect them one after another, each time including
every vertex discovered in the preceding subtrees in its collision test. -/
theorem Simulates.many (hs : Simulates μ z o H b f t) (hu : 0 ≤ μ)
    (hw : Well L z o H) (p : Fin j → Fin n) (hi : Function.Injective p)
    (hr : ∀ i, Ready L H t (p i)) (hb : L.seen.card + j * cost k t ≤ b)
    (g : (Fin j → Sample k t) → ℝ) (hg : Pay g) (he : 0 ≤ ε)
    (hd : ∀ M : Ledger n k, ∀ x : Fin j → Sample k t,
      Processed L M z o H (j * cost k t) (univ.image p) →
      (∀ i, Seal M z t (p i) (x i)) → g x ≤ value μ z f M + ε) :
    avg (iid (mass (active (k - 1)) μ t) j) g ≤ value μ z f L + ε + j * error k t := by
  have hp := tree_prob (active (k - 1)) hu t
  induction j generalizing L ε with
  | zero =>
    let x : Fin 0 → Sample k t := Fin.elim0
    have ho : Processed L L z o H (0 * cost k t) (univ.image p) := by
      simpa using Processed.empty hw
    have ha := hd L x ho (fun i ↦ Fin.elim0 i)
    rw [avg, tsum_eq_single x (fun i h ↦ (h (Subsingleton.elim i x)).elim)]
    simpa [iid] using ha
  | succ j ih =>
    rw [hp.cons hg]
    have hsize : L.seen.card + cost k t + j * cost k t ≤ b := by
      rw [Nat.succ_mul] at hb
      omega
    refine (hs L (p 0) hw (hr 0) (by omega) _
      (fun x ↦ (hp.tuple j).unit (hg.comp (Fin.cons x))) (ε + j * error k t)
      (add_nonneg he (mul_nonneg (Nat.cast_nonneg _) (error_nn _ _))) ?_).trans_eq ?_
    · intro M x hm hx
      let q (i : Fin j) := p i.succ
      have hq : Function.Injective q := hi.comp (Fin.succ_injective _)
      have hh (i : Fin j) : Ready M H t (q i) :=
        hm.ready (hr i.succ) (fun h ↦ Fin.succ_ne_zero i (hi (mem_singleton.mp h)))
      have hn := (Nat.add_le_add_right hm.card (j * cost k t)).trans hsize
      rw [← add_assoc]
      refine ih hm.well q hq hh hn (fun y ↦ g (Fin.cons x y)) (hg.comp (Fin.cons x)) he ?_
      intro N y hn hy
      refine hd N (Fin.cons x y) ?_ ?_
      · rw [image_tail, Nat.succ_mul, add_comm (j * cost k t)]
        exact hm.trans hn
      · intro i
        cases i using Fin.cases with
        | zero => exact hx.more hn.ext
        | succ i => exact hy i
    · rw [Nat.cast_succ]
      ring

end

end

end Papers.arxiv_2611_05981.Neighborhood
