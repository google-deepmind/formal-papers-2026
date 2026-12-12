/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Unweighted.Transfer
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Papers.arxiv_2608_30945.Unweighted.Critical

/-!
# Criticality cost, potential, and cycle shifts (Defs. 4.10–4.11, Lemmas 4.12, 4.5)

Formalizes Definitions 4.10 and 4.11, Lemma 4.12, and the graph-theoretic part of Lemma 4.5 from
Section 4 of the paper:

* `criticalityCost`: Definition 4.10 (`crt_v(t)`, the number of secondary edges critical for
  assigning `v` to `t`), with `criticalityCost_lt_of_isCritical` (from Lemmas 4.13 and 4.14).
* `assignmentPotential`: Definition 4.11 (`Φ(σ) = ∑_{v ∈ V \ T} crt_v(σ(v))`), with
  `assignmentPotential_le` (`Φ(σ) ≤ |T| · |V \ T|`).
* `IsReassignmentCycle`, `shiftAlongCycle`: simple directed cycles of length at least two in the
  reassignment graph `R` and the assignment shifted along a cycle.
* `lemma_4_12`: `R` contains a simple directed cycle of length at least two
  (`lemma_4_12_exists_cycle`), and shifting along any such cycle preserves the Flow-Essential
  Assignment Condition while strictly decreasing `assignmentPotential` (`lemma_4_12_shift`).
* `lemma_4_5_removable`: deleting an edge that is non-critical for assigning every non-terminal `v`
  to `σ(v)` preserves the Flow-Essential Assignment Condition.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-! ### Definitions 4.10 and 4.11: Criticality cost and assignment potential -/

open Classical in
/-- The criticality cost `crt_v(t)` of assigning `v` to `t` with respect to the secondary edges
`e_{t'} = (p t', q t')` for `t' ∈ T` (Definition 4.10): the number of terminals `t' ∈ T` whose
secondary edge `(p t', q t')` is critical for assigning `v` to `t`. -/
@[expose] noncomputable def criticalityCost [DecidableEq V] (G : Digraph V) (T : Finset V)
    (p q : V → V) (v t : V) : ℕ :=
  (T.filter fun t' => IsCritical G T (p t') (q t') v t).card

/-- `crt_v(t) ≤ |T|`. -/
theorem criticalityCost_le_card [DecidableEq V] (G : Digraph V) (T : Finset V) (p q : V → V)
    (v t : V) : criticalityCost G T p q v t ≤ T.card := by
  classical
  exact Finset.card_filter_le T _

/-- If the secondary edge `e_{t_i} = (p t_i, q t_i)` is critical for assigning `v` to `t`, then
`crt_v(t_i) < crt_v(t)` (consequence of Lemmas 4.13 and 4.14). -/
theorem criticalityCost_lt_of_isCritical [Finite V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {p q : V → V} (hM : IsMatchingWithSecondary G T p q) {t_i v t : V} (hi : t_i ∈ T)
    (hcrit : IsCritical G T (p t_i) (q t_i) v t) :
    criticalityCost G T p q v t_i < criticalityCost G T p q v t := by
  classical
  unfold criticalityCost
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro t_j ht_j
    rw [Finset.mem_filter] at ht_j ⊢
    exact ⟨ht_j.left, lemma_4_14 hM hi ht_j.left hcrit ht_j.right⟩
  · intro heq
    have hmem : t_i ∈ T.filter fun t' => IsCritical G T (p t') (q t') v t :=
      Finset.mem_filter.mpr ⟨hi, hcrit⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact lemma_4_13 G T (hM.adj_matching t_i hi) (hM.secondary_ne t_i hi) hmem.right

/-- The assignment potential `Φ(σ) = ∑_{v ∈ V \ T} crt_v(σ(v))` (Definition 4.11). -/
@[expose] noncomputable def assignmentPotential [Fintype V] [DecidableEq V] (G : Digraph V)
    (T : Finset V) (p q : V → V) (σ : V → V) : ℕ :=
  ∑ v ∈ Finset.univ.filter (· ∉ T), criticalityCost G T p q v (σ v)

/-- `Φ(σ) ≤ |T| · |V \ T|` (used to bound the number of shifts in Lemma 4.5). -/
theorem assignmentPotential_le [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V)
    (p q σ : V → V) :
    assignmentPotential G T p q σ ≤ T.card * (Finset.univ.filter (· ∉ T)).card := by
  calc assignmentPotential G T p q σ
      ≤ ∑ _ ∈ Finset.univ.filter (· ∉ T), T.card :=
        Finset.sum_le_sum fun v _ => criticalityCost_le_card G T p q v (σ v)
    _ = (Finset.univ.filter (· ∉ T)).card * T.card := Finset.sum_const_nat fun _ _ => rfl
    _ = T.card * (Finset.univ.filter (· ∉ T)).card := Nat.mul_comm _ _

/-- Two assignments that agree on all non-terminals have the same potential. -/
theorem assignmentPotential_congr [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V)
    (p q : V → V) {σ₁ σ₂ : V → V} (heq : ∀ v, v ∉ T → σ₁ v = σ₂ v) :
    assignmentPotential G T p q σ₁ = assignmentPotential G T p q σ₂ :=
  Finset.sum_congr rfl fun v hv => by rw [heq v (Finset.mem_filter.mp hv).right]

/-- Two assignments that agree on all non-terminals are equivalent witnesses of the Flow-Essential
Assignment Condition. -/
theorem isFlowEssentialAssignment_congr [Fintype V] [DecidableEq V] {G : Digraph V}
    {T : Finset V} {c : V → ℕ} {σ₁ σ₂ : V → V} (heq : ∀ v, v ∉ T → σ₁ v = σ₂ v) :
    IsFlowEssentialAssignment G T c σ₁ ↔ IsFlowEssentialAssignment G T c σ₂ := by
  have hass : ∀ t, assignedTo T σ₁ t = assignedTo T σ₂ t := fun t => by
    ext v
    simp only [assignedTo, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hv, h⟩ => ⟨hv, (heq v hv).symm.trans h⟩, fun ⟨hv, h⟩ => ⟨hv, (heq v hv).trans h⟩⟩
  constructor
  · rintro ⟨hess, hcard⟩
    exact ⟨fun v hv => heq v hv ▸ hess v hv, fun t ht => (hass t) ▸ hcard t ht⟩
  · rintro ⟨hess, hcard⟩
    exact ⟨fun v hv => (heq v hv).symm ▸ hess v hv, fun t ht => (hass t).symm ▸ hcard t ht⟩

/-! ### Cyclic index arithmetic and simple cycles in the reassignment graph -/

/-- The cyclic successor `(i + 1) mod r` in `Fin r`. -/
@[expose] def nextIdx {r : ℕ} (i : Fin r) : Fin r :=
  ⟨(i.val + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The cyclic predecessor `(i + r - 1) mod r` in `Fin r`. -/
@[expose] def prevIdx {r : ℕ} (i : Fin r) : Fin r :=
  ⟨(i.val + r - 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- `nextIdx` is a left inverse of `prevIdx`. -/
theorem nextIdx_prevIdx {r : ℕ} (i : Fin r) : nextIdx (prevIdx i) = i := by
  apply Fin.ext
  dsimp only [nextIdx, prevIdx]
  by_cases hi : i.val = 0
  · have hr : 0 < r := Nat.zero_lt_of_lt i.isLt
    have h1 : (r - 1) % r = r - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hi, Nat.zero_add, h1, Nat.sub_add_cancel hr, Nat.mod_self]
  · have h1 : (i.val + r - 1) % r = i.val - 1 := by
      have hsub : i.val + r - 1 = i.val - 1 + r := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.isLt]

/-- `prevIdx` is a left inverse of `nextIdx`. -/
theorem prevIdx_nextIdx {r : ℕ} (i : Fin r) : prevIdx (nextIdx i) = i := by
  apply Fin.ext
  dsimp only [nextIdx, prevIdx]
  by_cases hi : i.val + 1 < r
  · rw [Nat.mod_eq_of_lt hi]
    have hsub : i.val + 1 + r - 1 = i.val + r := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have heq : i.val + 1 = r := by omega
    rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

/-- `nextIdx` is injective. -/
theorem nextIdx_injective {r : ℕ} : Function.Injective (@nextIdx r) :=
  Function.LeftInverse.injective prevIdx_nextIdx

/-- `prevIdx` is injective. -/
theorem prevIdx_injective {r : ℕ} : Function.Injective (@prevIdx r) :=
  Function.LeftInverse.injective nextIdx_prevIdx

/-- For `r ≥ 2`, `nextIdx` has no fixed points. -/
theorem nextIdx_ne_self {r : ℕ} (hr : 2 ≤ r) (i : Fin r) : nextIdx i ≠ i := by
  intro heq
  have hval : (i.val + 1) % r = i.val := congrArg Fin.val heq
  by_cases hi : i.val + 1 < r
  · rw [Nat.mod_eq_of_lt hi] at hval; omega
  · have heq' : i.val + 1 = r := by omega
    rw [heq', Nat.mod_self] at hval; omega

/-- A simple directed cycle `cycle 0 → cycle 1 → ⋯ → cycle (r - 1) → cycle 0` of length `r ≥ 2`
in the reassignment graph `R` whose incoming edge at `t ∈ T` is `σ (v t) → t` labelled by `v t`
(Section 4.1). -/
structure IsReassignmentCycle (T : Finset V) (σ v : V → V) {r : ℕ} (cycle : Fin r → V) :
    Prop where
  /-- The cycle has length at least two. -/
  length_ge_two : 2 ≤ r
  /-- Every vertex on the cycle is a terminal in `T`. -/
  mem : ∀ i : Fin r, cycle i ∈ T
  /-- The terminals on the cycle are pairwise distinct (simple cycle). -/
  injective : Function.Injective cycle
  /-- For each `i`, the edge `cycle i → cycle (nextIdx i)` is the incoming edge of
  `cycle (nextIdx i)` in `R`, that is, `σ (v (cycle (nextIdx i))) = cycle i`. -/
  edge_eq : ∀ i : Fin r, σ (v (cycle (nextIdx i))) = cycle i

/-- Equivalent backward form of the cycle edge relation: `σ (v (cycle i)) = cycle (prevIdx i)`. -/
theorem IsReassignmentCycle.pred_eq {T : Finset V} {σ v : V → V} {r : ℕ} {cycle : Fin r → V}
    (hcycle : IsReassignmentCycle T σ v cycle) (i : Fin r) :
    σ (v (cycle i)) = cycle (prevIdx i) := by
  have h := hcycle.edge_eq (prevIdx i)
  rwa [nextIdx_prevIdx] at h

/-- The vertices `v (cycle i)` labeling the edges of a simple reassignment cycle are pairwise
distinct, since each is assigned by `σ` to a different terminal. -/
theorem IsReassignmentCycle.labels_injective {T : Finset V} {σ v : V → V} {r : ℕ}
    {cycle : Fin r → V} (hcycle : IsReassignmentCycle T σ v cycle) :
    Function.Injective fun i : Fin r => v (cycle i) := by
  intro i j hij
  dsimp only at hij
  have hσ : cycle (prevIdx i) = cycle (prevIdx j) := by
    rw [← hcycle.pred_eq i, ← hcycle.pred_eq j, hij]
  exact prevIdx_injective (hcycle.injective hσ)

/-- The assignment obtained by shifting `σ` along the cycle `cycle` in the reassignment graph
(Section 4.1): each vertex `v (cycle i)` is reassigned to `cycle i`, and every other vertex keeps
its assignment under `σ`. -/
@[expose] def shiftAlongCycle [DecidableEq V] (σ v : V → V) {r : ℕ} (cycle : Fin r → V) (u : V) :
    V :=
  match (List.finRange r).find? fun i => v (cycle i) == u with
  | some i => cycle i
  | none => σ u

/-- Shifting along a simple reassignment cycle maps each labelled vertex `v (cycle i)` to
`cycle i`. -/
theorem shiftAlongCycle_apply_label [DecidableEq V] {T : Finset V} {σ v : V → V} {r : ℕ}
    {cycle : Fin r → V} (hcycle : IsReassignmentCycle T σ v cycle) (i : Fin r) :
    shiftAlongCycle σ v cycle (v (cycle i)) = cycle i := by
  unfold shiftAlongCycle
  cases hfind : (List.finRange r).find? (fun j => v (cycle j) == v (cycle i)) with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind i (List.mem_finRange i)
    simp only [beq_self_eq_true, not_true_eq_false] at hfalse
  | some j =>
    have hbeq : (v (cycle j) == v (cycle i)) = true :=
      List.find?_some (p := fun k => v (cycle k) == v (cycle i)) hfind
    have hj : v (cycle j) = v (cycle i) := beq_iff_eq.mp hbeq
    exact congrArg cycle (hcycle.labels_injective hj)

/-- Shifting along a cycle leaves every vertex outside `{v (cycle i) | i : Fin r}` unchanged. -/
theorem shiftAlongCycle_apply_of_not_label [DecidableEq V] {σ v : V → V} {r : ℕ}
    {cycle : Fin r → V} {u : V} (hnot : ∀ i : Fin r, v (cycle i) ≠ u) :
    shiftAlongCycle σ v cycle u = σ u := by
  unfold shiftAlongCycle
  have hnone : ((List.finRange r).find? fun j => v (cycle j) == u) = none := by
    refine List.find?_eq_none.mpr fun j _ => ?_
    simp only [beq_iff_eq]
    exact hnot j
  rw [hnone]

/-! ### Lemma 4.12, part 1: Existence of a simple directed cycle of length at least two -/

/-- Any endomorphism of a nonempty finite set `T` has a periodic point in `T`. -/
private theorem exists_periodic_point_of_endomorphism {T : Finset V} (hT : T.Nonempty)
    (pred : V → V) (hclosed : ∀ t ∈ T, pred t ∈ T) :
    ∃ x ∈ T, ∃ d, 0 < d ∧ pred^[d] x = x := by
  classical
  obtain ⟨t₀, ht₀⟩ := hT
  have hiter_mem : ∀ m, pred^[m] t₀ ∈ T := fun m => by
    induction m with
    | zero => exact ht₀
    | succ m ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih
  let f : Fin (T.card + 1) → {x // x ∈ T} := fun m => ⟨pred^[m.val] t₀, hiter_mem m.val⟩
  have hcard : Fintype.card {x // x ∈ T} < Fintype.card (Fin (T.card + 1)) := by
    simp only [Fintype.card_coe, Fintype.card_fin, Nat.lt_succ_self]
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hval_ne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
  · refine ⟨pred^[a.val] t₀, hiter_mem a.val, b.val - a.val, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    exact (congrArg Subtype.val hfab).symm
  · refine ⟨pred^[b.val] t₀, hiter_mem b.val, a.val - b.val, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hgt)]
    exact congrArg Subtype.val hfab

/-- Any fixed-point-free endomorphism of a nonempty finite set `T` admits a simple backward cycle
of length at least two. -/
private theorem exists_cycle_of_endomorphism {T : Finset V} (hT : T.Nonempty)
    (pred : V → V) (hclosed : ∀ t ∈ T, pred t ∈ T) (hno_fix : ∀ t ∈ T, pred t ≠ t) :
    ∃ (r : ℕ) (cycle : Fin r → V),
      2 ≤ r ∧ (∀ i, cycle i ∈ T) ∧ Function.Injective cycle ∧
      ∀ i, pred (cycle (nextIdx i)) = cycle i := by
  classical
  obtain ⟨x, hxT, hex⟩ := exists_periodic_point_of_endomorphism hT pred hclosed
  let r := Nat.find hex
  have hr_spec : 0 < r ∧ pred^[r] x = x := Nat.find_spec hex
  have hr_ge : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    have hfix : pred x = x := by simpa only [hr1, Function.iterate_one] using hr_spec.right
    exact hno_fix x hxT hfix
  have hiter_x_mem : ∀ m, pred^[m] x ∈ T := fun m => by
    induction m with
    | zero => exact hxT
    | succ m ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih
  have hiter_inj : ∀ i j, i < r → j < r → pred^[i] x = pred^[j] x → i = j := by
    intro i j hi hj hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hper : pred^[r - j + i] x = x := by
        rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply,
          Nat.sub_add_cancel (Nat.le_of_lt hj), hr_spec.right]
      exact Nat.find_min hex (by omega : r - j + i < r) ⟨by omega, hper⟩
    · have hper : pred^[r - i + j] x = x := by
        rw [Function.iterate_add_apply, ← hij, ← Function.iterate_add_apply,
          Nat.sub_add_cancel (Nat.le_of_lt hi), hr_spec.right]
      exact Nat.find_min hex (by omega : r - i + j < r) ⟨by omega, hper⟩
  let cycle : Fin r → V := fun i => pred^[r - 1 - i.val] x
  refine ⟨r, cycle, hr_ge, fun i => hiter_x_mem _, fun i j hij => ?_, fun i => ?_⟩
  · have hsub := hiter_inj (r - 1 - i.val) (r - 1 - j.val) (by omega) (by omega) hij
    exact Fin.ext (by omega)
  · dsimp only [cycle, nextIdx]
    rw [← Function.iterate_succ_apply' pred]
    by_cases hi : i.val + 1 < r
    · rw [Nat.mod_eq_of_lt hi]
      have hidx : (r - 1 - (i.val + 1)).succ = r - 1 - i.val := by omega
      rw [hidx]
    · have heq : i.val + 1 = r := by omega
      have hsucc : (r - 1).succ = r := by omega
      have hzero : r - 1 - i.val = 0 := by omega
      rw [heq, Nat.mod_self, Nat.sub_zero, hsucc, hr_spec.right, hzero,
        Function.iterate_zero_apply]

/-- **Lemma 4.12, part 1**: if `T` is nonempty and every secondary edge `e_t` is critical for
assigning `v t` to `σ (v t)`, then the reassignment graph `R` contains a simple directed cycle of
length at least two. -/
theorem lemma_4_12_exists_cycle [Finite V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {p q σ v : V → V} (hT : T.Nonempty) (hM : IsMatchingWithSecondary G T p q)
    (hcrit : ∀ t ∈ T, IsCritical G T (p t) (q t) (v t) (σ (v t))) :
    ∃ (r : ℕ) (cycle : Fin r → V), IsReassignmentCycle T σ v cycle := by
  have hclosed : ∀ t ∈ T, σ (v t) ∈ T := fun t ht => (hcrit t ht).left.mem
  have hno_fix : ∀ t ∈ T, σ (v t) ≠ t := fun t ht heq =>
    lemma_4_13 G T (hM.adj_matching t ht) (hM.secondary_ne t ht) (heq ▸ hcrit t ht)
  obtain ⟨r, cycle, hr, hmem, hinj, hedge⟩ :=
    exists_cycle_of_endomorphism hT (fun t => σ (v t)) hclosed hno_fix
  exact ⟨r, cycle, ⟨hr, hmem, hinj, hedge⟩⟩

/-! ### Lemma 4.12, part 2: Shifting along a simple cycle -/

/-- For a terminal `cycle i` on the cycle, shifting replaces `v (cycle (nextIdx i))` by
`v (cycle i)` in its assigned set. -/
private theorem assignedTo_shiftAlongCycle_of_mem [Fintype V] [DecidableEq V] {T : Finset V}
    {σ v : V → V} {r : ℕ} {cycle : Fin r → V} (hcycle : IsReassignmentCycle T σ v cycle)
    (hv_not_T : ∀ i : Fin r, v (cycle i) ∉ T) (i : Fin r) :
    assignedTo T (shiftAlongCycle σ v cycle) (cycle i) =
      insert (v (cycle i)) ((assignedTo T σ (cycle i)).erase (v (cycle (nextIdx i)))) := by
  ext u
  simp only [assignedTo, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter,
    Finset.mem_univ, true_and]
  by_cases hu : ∃ j : Fin r, v (cycle j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [shiftAlongCycle_apply_label hcycle j, hcycle.pred_eq j]
    constructor
    · rintro ⟨_, hcj⟩
      exact Or.inl (congrArg (fun k => v (cycle k)) (hcycle.injective hcj))
    · rintro (hjeq | ⟨hne, _, hcprev⟩)
      · exact ⟨hv_not_T j, congrArg cycle (hcycle.labels_injective hjeq)⟩
      · have hpji : prevIdx j = i := hcycle.injective hcprev
        have hji : j = nextIdx i := by rw [← hpji, nextIdx_prevIdx]
        exact absurd (congrArg (fun k => v (cycle k)) hji) hne
  · push Not at hu
    rw [shiftAlongCycle_apply_of_not_label hu]
    have h1 : u ≠ v (cycle i) := (hu i).symm
    have h2 : u ≠ v (cycle (nextIdx i)) := (hu (nextIdx i)).symm
    simp only [h1, h2, ne_eq, not_false_eq_true, true_and, false_or]

/-- For a terminal `t` off the cycle, shifting leaves its assigned set unchanged. -/
private theorem assignedTo_shiftAlongCycle_of_not_mem [Fintype V] [DecidableEq V] {T : Finset V}
    {σ v : V → V} {r : ℕ} {cycle : Fin r → V} (hcycle : IsReassignmentCycle T σ v cycle)
    {t : V} (ht : ∀ j : Fin r, cycle j ≠ t) :
    assignedTo T (shiftAlongCycle σ v cycle) t = assignedTo T σ t := by
  ext u
  simp only [assignedTo, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hu : ∃ j : Fin r, v (cycle j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [shiftAlongCycle_apply_label hcycle j, hcycle.pred_eq j]
    exact ⟨fun ⟨_, h⟩ => absurd h (ht j), fun ⟨_, h⟩ => absurd h (ht (prevIdx j))⟩
  · push Not at hu
    rw [shiftAlongCycle_apply_of_not_label hu]

/-- Shifting `σ` along a simple cycle in the reassignment graph leaves the number of vertices
assigned to every terminal `t ∈ T` unchanged. -/
private theorem card_assignedTo_shiftAlongCycle [Fintype V] [DecidableEq V] {T : Finset V}
    {σ v : V → V} {r : ℕ} {cycle : Fin r → V} (hcycle : IsReassignmentCycle T σ v cycle)
    (hv_not_T : ∀ i : Fin r, v (cycle i) ∉ T) (t : V) :
    (assignedTo T (shiftAlongCycle σ v cycle) t).card = (assignedTo T σ t).card := by
  by_cases ht : ∃ i : Fin r, cycle i = t
  · obtain ⟨i, rfl⟩ := ht
    have hu_out_mem : v (cycle (nextIdx i)) ∈ assignedTo T σ (cycle i) := by
      simp only [assignedTo, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hv_not_T (nextIdx i), hcycle.edge_eq i⟩
    have hu_in_not_mem :
        v (cycle i) ∉ (assignedTo T σ (cycle i)).erase (v (cycle (nextIdx i))) := by
      intro hmem
      have hσ : σ (v (cycle i)) = cycle i :=
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem)).right.right
      have hidx : prevIdx i = i := hcycle.injective ((hcycle.pred_eq i).symm.trans hσ)
      exact nextIdx_ne_self hcycle.length_ge_two i
        ((congrArg nextIdx hidx.symm).trans (nextIdx_prevIdx i))
    rw [assignedTo_shiftAlongCycle_of_mem hcycle hv_not_T i,
      Finset.card_insert_of_notMem hu_in_not_mem, Finset.card_erase_add_one hu_out_mem]
  · push Not at ht
    rw [assignedTo_shiftAlongCycle_of_not_mem hcycle ht]

/-- **Lemma 4.12, part 2**: shifting `σ` along any simple directed cycle `cycle` of length at least
two in the reassignment graph preserves the Flow-Essential Assignment Condition and strictly
decreases `assignmentPotential`. -/
theorem lemma_4_12_shift [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V} {c : V → ℕ}
    {p q σ v : V → V}
    (hassign : IsFlowEssentialAssignment G T c σ)
    (hM : IsMatchingWithSecondary G T p q)
    (hcrit : ∀ t ∈ T, IsCritical G T (p t) (q t) (v t) (σ (v t)))
    {r : ℕ} {cycle : Fin r → V} (hcycle : IsReassignmentCycle T σ v cycle) :
    IsFlowEssentialAssignment G T c (shiftAlongCycle σ v cycle) ∧
      assignmentPotential G T p q (shiftAlongCycle σ v cycle) <
        assignmentPotential G T p q σ := by
  have hv_not_T : ∀ i : Fin r, v (cycle i) ∉ T := fun i =>
    (hcrit (cycle i) (hcycle.mem i)).left.not_mem
  constructor
  · refine ⟨fun u hu => ?_, fun t ht => ?_⟩
    · by_cases hlbl : ∃ i : Fin r, v (cycle i) = u
      · obtain ⟨i, rfl⟩ := hlbl
        rw [shiftAlongCycle_apply_label hcycle i]
        exact lemma_4_9 G T (hcycle.mem i) (hM.adj_matching _ (hcycle.mem i))
          (hM.secondary_ne _ (hcycle.mem i)) (hcrit _ (hcycle.mem i))
      · push Not at hlbl
        rw [shiftAlongCycle_apply_of_not_label hlbl]
        exact hassign.left u hu
    · rw [card_assignedTo_shiftAlongCycle hcycle hv_not_T t]
      exact hassign.right t ht
  · refine Finset.sum_lt_sum (fun u _ => ?_) ?_
    · by_cases hlbl : ∃ i : Fin r, v (cycle i) = u
      · obtain ⟨i, rfl⟩ := hlbl
        rw [shiftAlongCycle_apply_label hcycle i]
        exact Nat.le_of_lt (criticalityCost_lt_of_isCritical hM (hcycle.mem i)
          (hcrit _ (hcycle.mem i)))
      · push Not at hlbl
        rw [shiftAlongCycle_apply_of_not_label hlbl]
    · let i₀ : Fin r := ⟨0, by have := hcycle.length_ge_two; omega⟩
      refine ⟨v (cycle i₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_not_T i₀⟩, ?_⟩
      rw [shiftAlongCycle_apply_label hcycle i₀]
      exact criticalityCost_lt_of_isCritical hM (hcycle.mem i₀) (hcrit _ (hcycle.mem i₀))

/-- **Lemma 4.12** (Cycle shift decreases the potential, Section 4.2): under a matching with
secondary edges where every secondary edge `e_t` is critical for assigning `v t` to `σ (v t)`,
the reassignment graph contains a simple directed cycle of length at least two, and shifting `σ`
along any such cycle preserves the Flow-Essential Assignment Condition and strictly decreases
`assignmentPotential`. -/
theorem lemma_4_12 [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V} {c : V → ℕ}
    {p q σ v : V → V}
    (hT : T.Nonempty)
    (hassign : IsFlowEssentialAssignment G T c σ)
    (hM : IsMatchingWithSecondary G T p q)
    (hcrit : ∀ t ∈ T, IsCritical G T (p t) (q t) (v t) (σ (v t))) :
    (∃ (r : ℕ) (cycle : Fin r → V), IsReassignmentCycle T σ v cycle) ∧
      ∀ (r : ℕ) (cycle : Fin r → V), IsReassignmentCycle T σ v cycle →
        IsFlowEssentialAssignment G T c (shiftAlongCycle σ v cycle) ∧
          assignmentPotential G T p q (shiftAlongCycle σ v cycle) <
            assignmentPotential G T p q σ :=
  ⟨lemma_4_12_exists_cycle hT hM hcrit,
   fun _ _ hcycle => lemma_4_12_shift hassign hM hcrit hcycle⟩

/-! ### Graph part of Lemma 4.5: Deleting a non-critical edge -/

/-- Graph part of the proof of **Lemma 4.5** (Section 4.2): if an edge `(a, b)` is not critical
for assigning any non-terminal `v ∉ T` to `σ v`, then deleting `(a, b)` preserves the
Flow-Essential Assignment Condition witnessed by `σ`. -/
theorem lemma_4_5_removable [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {c : V → ℕ} {σ : V → V} {a b : V}
    (hassign : IsFlowEssentialAssignment G T c σ)
    (hnc : ∀ v, v ∉ T → ¬IsCritical G T a b v (σ v)) :
    IsFlowEssentialAssignment (deleteEdge G a b) T c σ := by
  refine ⟨fun v hv => ?_, hassign.right⟩
  have hess : IsEssential G T (σ v) v := hassign.left v hv
  by_contra hnot
  exact hnc v hv ⟨hess, hnot⟩

end Papers.arxiv_2608_30945

end
