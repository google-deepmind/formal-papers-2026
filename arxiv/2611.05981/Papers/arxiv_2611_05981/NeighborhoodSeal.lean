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

public import Papers.arxiv_2611_05981.NeighborhoodStep
public import Papers.arxiv_2611_05981.NeighborhoodBranch

/-!
# Recording an ordered tree in a partial exploration
-/

namespace Papers.arxiv_2611_05981.Neighborhood

public section

noncomputable section

open Real Finset SoftField TreeFlow Augmentation LocalRepair

variable {n k j : ℕ} {z : Assignment n} {v u : Fin n} {B V : Finset (Fin n)}
  {μ : ℝ} {b : ℕ} {H r t : ℕ} {o w : Fin n}
  {L M N : Ledger n k} {c : RandomClause n k}

/-- An ordered tree of active clauses of width k, stopped at height t. -/
abbrev Sample (k t : ℕ) := Tree (active (k - 1)) t

/-- A sampled tree has been read at v. Its boundary makes no claim
about the outgoing clauses at that depth. -/
@[expose] def Seal (L : Ledger n k) (z : Assignment n) :
    (t : ℕ) → Fin n → Sample k t → Prop
  | 0, _, _ => True
  | t + 1, v, x =>
    v ∈ L.done ∧ ∃ a : Fin x.1 → RowClause k z v,
      L.row v = bag (fun i ↦ pack (a i) (x.2 i).2.val) ∧
      ∀ i j, Seal L z t (child (a i) j) ((x.2 i).1 j)

theorem Seal.more {x : Sample k t} (h : Seal L z t v x) (he : Extends L M) :
    Seal M z t v x := by
  induction t generalizing v with
  | zero => trivial
  | succ t ih =>
    rw [Seal] at h ⊢
    obtain ⟨hv, a, ha, hx⟩ := h
    exact ⟨he.done hv, a, (he.row _ hv).trans ha, fun i j ↦ ih (hx i j)⟩

theorem seal_grow {s : Signs k} {a : Fin s.1 → RowClause k z v}
    {x : Fin (s.1 * (k - 1)) → Sample k t} (he : Extends (advance L s a) M)
    (hx : ∀ i, Seal M z t (kids a i) (x i)) :
    Seal M z (t + 1) v (grow s x) := by
  have hv : v ∈ (advance L s a).done := mem_insert_self _ _
  refine ⟨he.done hv, a, (he.row _ hv).trans (advance_row _ _ _), ?_⟩
  intro i j
  change Fin s.1 at i
  have hh := hx (finProdFinEquiv (i, j))
  rw [kids_pair a i j] at hh
  exact hh

/-- All requests in U have been processed, and any other requests
are still available. Upper bound C accounts for newly seen labels. -/
structure Processed (L M : Ledger n k) (z : Assignment n) (o : Fin n) (H C : ℕ)
    (U : Finset (Fin n)) : Prop where
  well : Well M z o H
  ext : Extends L M
  pending : M.pending H = L.pending H \ U
  card : M.seen.card ≤ L.seen.card + C

variable {C D : ℕ} {U : Finset (Fin n)}

theorem Processed.empty (h : Well L z o H) : Processed L L z o H 0 ∅ :=
  ⟨h, .refl _, by simp, by simp⟩

theorem Processed.trans (h : Processed L M z o H C U) (g : Processed M N z o H D V) :
    Processed L N z o H (C + D) (U ∪ V) := by
  refine ⟨g.well, h.ext.trans g.ext, ?_, g.card.trans ?_⟩
  · rw [g.pending, h.pending, sdiff_sdiff_left]
  · rw [← add_assoc]
    exact Nat.add_le_add_right h.card _

theorem Processed.fresh (h : Processed L M z o H C U) (hv : v ∈ L.seen)
    (hn : v ∉ L.done) (hu : v ∉ U) : v ∉ M.done := by
  intro hd
  have ht : L.level v < H := (h.ext.level v hv).symm.trans_lt (h.well.inside _ hd).2
  have hp : v ∈ M.pending H := h.pending.symm ▸
    mem_sdiff.mpr ⟨mem_pending.mpr ⟨hv, ht, hn⟩, hu⟩
  exact (mem_pending.mp hp).2.2 hd

end

end

end Papers.arxiv_2611_05981.Neighborhood
