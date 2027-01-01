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

public import Papers.arxiv_2611_05981.RepairLoop
public import Papers.arxiv_2611_05981.RepairCounting
import Mathlib.Tactic.Linarith

/-!
# Matched clauses and repair growth in Lemma 7.12

The initial set and deleted tree variables account for the variables
outside the retained forest. Every matched clause was unavailable for tree
repair at its insertion, and remains unavailable as the repair set grows.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

noncomputable section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

variable {s t : State F I x} {ρ : ℝ}

/-- Two additional invariants needed to bound the size at intermediate stages. -/
structure Accounts (s : State F I x) (W : Finset (Fin n)) (k : ℕ) : Prop where
  rest : ((s.U \ s.trees).card : ℝ) ≤ W.card + 4 * Real.log k ^ 6 * s.J.card
  stuck : ∀ j ∈ s.J, ¬∃ p, Fits s k j p

theorem accounts_initial : Accounts (initial F I x W) W k := by
  constructor <;> simp [initial, State.trees]

theorem Move.inclusion (hm : Move k s t) : s.U ⊆ t.U := by
  cases hm <;> exact subset_union_left

theorem Move.growth (hm : Move k s t) (h : Valid s W k) :
    (t.U.card : ℝ) ≤ s.U.card + max (Real.log k ^ 6) 2 := by
  cases hm with
  | tree _ hf => exact (attach_growth hf).trans (add_le_add le_rfl (le_max_left _ _))
  | pair hj _ he => exact (rematch_growth h hj he).trans (add_le_add le_rfl (le_max_right _ _))

theorem no_fit_mono (hu : s.U ⊆ t.U) {j : Fin m} (hn : ¬∃ p, Fits s k j p) :
    ¬∃ p, Fits t k j p := by
  rintro ⟨p, hp, hs, hd⟩
  exact hn ⟨p, hp, hs, hd.mono_right hu⟩

theorem Move.accounts (hm : Move k s t) (h : Valid s W k) (a : Accounts s W k)
    (hl : 1 ≤ Real.log k ^ 6) : Accounts t W k := by
  have hu := hm.inclusion
  cases hm with
  | tree _ hf =>
    refine ⟨?_, fun j hj ↦ no_fit_mono hu (a.stuck j hj)⟩
    rw [attach_rest hf]
    exact a.rest
  | @pair j N hj hn he =>
    constructor
    · refine (rematch_rest h hl hj he).trans ?_
      change _ ≤ _ + _ * ((insert j s.J).card : ℝ)
      rw [card_insert_of_notMem hj.2.2, Nat.cast_add, Nat.cast_one]
      linarith only [a.rest]
    · intro l hl
      rcases mem_insert.mp hl with rfl | hmem
      · exact no_fit_mono hu hn
      · exact no_fit_mono hu (a.stuck _ hmem)

/-- Bound the matching pool, also allowing the newly selected clause. -/
theorem pool_bound (hx : Satisfies F I x) (he : ((exceptional F I x).card : ℝ) ≤ ρ ^ 4 * n)
    {J : Finset (Fin m)} (hc : ∀ j ∈ J, sat (F j) x ⊆ s.U)
    (hn : ∀ j ∈ J, ¬∃ p, Fits s k j p) :
    (J.card : ℝ) ≤ ρ ^ 4 * n + (noTree F I x k s.U).card := by
  classical
  have hsub : J ⊆ exceptional F I x ∪ noTree F I x k s.U := by
    intro j hj
    rcases classify hx j with h | h | h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_union_left _ h, hc _ hj, hn _ hj⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_union_right _ h, hc _ hj, hn _ hj⟩)
    · exact mem_union_left _ h
  have h := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le _ _))
  rw [Nat.cast_add] at h
  exact h.trans (add_le_add he le_rfl)

theorem Valid.not_blocked (h : Valid s W k) (a : Accounts s W k) (hb : SizeBounds n k ρ)
    (hx : Satisfies F I x) (hs : SmallSets F I x k ρ)
    (he : ((exceptional F I x).card : ℝ) ≤ ρ ^ 4 * n) (hu : (s.U.card : ℝ) ≤ ρ * n)
    (hw : ∀ j, (F j).vars.card = k) {D : ℕ} {η : ℝ} (hg : FormulaRegular F k D ρ η) :
    ¬Blocked s k := by
  rintro ⟨j, hj, hn, hno⟩
  apply hno
  refine hg.pair_matching hb.hk hw (hb.augment hu (pool_bound hx he ?_ ?_) (hs.blocked _ hu))
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl'
    · exact hj.1
    · exact h.covered _ (mem_union_right _ hl')
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl'
    · exact hn
    · exact a.stuck l hl'

/-- Every reachable stage stays in the range of the small-set estimates. -/
theorem stage_bound (hb : SizeBounds n k ρ) (hx : Satisfies F I x)
    (hs : SmallSets F I x k ρ) (he : ((exceptional F I x).card : ℝ) ≤ ρ ^ 4 * n)
    (hw : 2 * (W.card : ℝ) ≤ ρ ^ 2 * n)
    (hm : Relation.ReflTransGen (Move k) (initial F I x W) s) :
    Valid s W k ∧ Accounts s W k ∧ (s.U.card : ℝ) < ρ * n / 4 := by
  induction hm with
  | refl => exact ⟨valid_initial, accounts_initial, hb.base hw⟩
  | @tail a b _ hm ih =>
    obtain ⟨hv, ha, hl⟩ := ih
    have hv' := hm.valid hv
    have ha' := hm.accounts hv ha hb.hl6
    have hu := hb.step hl (hm.growth hv)
    have hj := pool_bound hx he (fun j hj ↦ hv'.covered j (mem_union_right _ hj)) ha'.stuck
    exact ⟨hv', ha', (hv'.size hb hx hs he hw hu ha'.rest hj).2⟩

/-- Lemma 7.12 for every sound and complete choice of tree search. -/
theorem run_good {D : ℕ} {η : ℝ} {f : Search F I x} (hf : Searches k f)
    (hb : SizeBounds n k ρ) (hx : Satisfies F I x) (hwidth : ∀ j, (F j).vars.card = k)
    (hg : FormulaRegular F k D ρ η) (hs : SmallSets F I x k ρ)
    (he : ((exceptional F I x).card : ℝ) ≤ ρ ^ 4 * n) (hw : 2 * (W.card : ℝ) ≤ ρ ^ 2 * n) :
    ∃ U y, run f W = some (U, y) ∧ IsGoodRepair F I x W U y ρ := by
  obtain ⟨u, hr, _, hout⟩ := loop_spec hf (valid_initial (W := W)) (a := n + n / 2 + 1) (by omega)
  obtain ⟨hv, ha, hl⟩ := stage_bound hb hx hs he hw hr
  have hu : (u.U.card : ℝ) ≤ ρ * n := by linarith only [hl, Nat.cast_nonneg (α := ℝ) u.U.card]
  rcases hout with ⟨h, hd⟩ | ⟨_, h⟩
  · have hj := pool_bound hx he (fun j hj ↦ hv.covered j (mem_union_right _ hj)) ha.stuck
    refine ⟨u.U, target u, ?_, isGoodRepair_of_size (hv.repair hx hd) hb.hp hb.hr
      (hv.size hb hx hs he hw hu ha.rest hj).1⟩
    rw [run, h, Option.map_some]
  · exact (hv.not_blocked ha hb hx hs he hu hwidth hg h).elim

end

end

end Papers.arxiv_2611_05981.LocalRepair
