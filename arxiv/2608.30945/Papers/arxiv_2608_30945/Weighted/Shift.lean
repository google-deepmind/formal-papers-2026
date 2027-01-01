/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Unweighted.Hall
public import Papers.arxiv_2608_30945.Unweighted.Shift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card
import Papers.arxiv_2608_30945.Unweighted.Critical

/-!
# Split-assignment potential, cycle shift, and removable secondary edges (Def 5.3, Lemmas 5.4–5.5)

Formalization of Definition 5.3, Lemma 5.4, and the graph part of Lemma 5.5 of Section 5.2 of
arXiv:2608.30945v1, reusing `IsMatchingWithSecondary`, `criticalityCost`, `prevIdx`, `nextIdx`,
and Lemmas 4.9, 4.13, and 4.14 from `Unweighted/`:

* `exists_matchingWithSecondary`: when every pre-terminal has out-degree at least two, any
  pre-terminal matching saturating `T` extends to `IsMatchingWithSecondary G T p q`.
* `splitAssignmentPotential`: the weighted potential `Φ_frac(α)` of Definition 5.3.
* `IsWeightedReassignmentCycle`, `shiftSplitAlongCycle`: simple directed cycles of length at least
  two in the weighted reassignment graph `R` (where each terminal `t ∈ T` has incoming edge
  `s_of t → t` labeled by `v_of t`, allowing the same vertex to label multiple edges) and the
  unit-weight shift along a cycle.
* `lemma_5_4_exists_cycle`, `lemma_5_4_shift`, `lemma_5_4`: the reassignment graph contains a
  simple directed cycle of length at least two, and shifting one unit of weight along it yields a
  flow-essential split-assignment witness of strictly smaller potential.
* `exists_minPotential_splitAssignment`, `lemma_5_5_removable`: a minimum-potential
  flow-essential split-assignment witness leaves a secondary edge `(p t, q t)` (`t ∈ T`) that is
  not critical for any pair `(v, s)` with `α(v, s) > 0`, and deleting `(p t, q t)` keeps the
  witness valid.

## References

* M. T. Hajiaghayi, M. JafariRaviz, A. Kaviani, S. Mohammadkhani, *Breaking the Exponential
  Barrier: The First Polynomial-Time Algorithm for the Győri–Lovász Theorem*, arXiv:2608.30945v1.
-/

public section

namespace Papers.arxiv_2608_30945

open Finset

variable {V : Type*}

/-! ### Secondary edge choices from pre-terminal matchings -/

/-- When every pre-terminal has out-degree at least two, any pre-terminal matching `f` saturating
`T` extends to total functions `p q : V → V` satisfying `IsMatchingWithSecondary G T p q`. -/
theorem exists_matchingWithSecondary {G : Digraph V} {T : Finset V}
    {f : {u // u ∈ T} → V} (hf : IsPreTerminalMatching G T f)
    (hdeg : ∀ x ∈ preTerminals G T T, 2 ≤ outDegree G x) :
    ∃ p q : V → V, IsMatchingWithSecondary G T p q ∧ ∀ u : {u // u ∈ T}, p u.1 = f u := by
  classical
  have hex : ∀ u : {u // u ∈ T}, ∃ w, G.Adj (f u) w ∧ w ≠ u.1 := fun u => by
    have hlt : 1 < ({w | G.Adj (f u) w} : Set V).ncard :=
      Nat.lt_of_lt_of_le (by decide) (hdeg (f u) (hf.mem_preTerminals u))
    have hnt : ({w | G.Adj (f u) w} : Set V).Nontrivial :=
      (Set.one_lt_ncard (Set.finite_of_ncard_pos (by omega))).mp hlt
    exact hnt.exists_ne u.1
  choose q_sub hq_adj hq_ne using hex
  let p : V → V := fun x => if h : x ∈ T then f ⟨x, h⟩ else x
  let q : V → V := fun x => if h : x ∈ T then q_sub ⟨x, h⟩ else x
  have hp_eq : ∀ u : {u // u ∈ T}, p u.1 = f u := fun u => by
    simp only [p, dite_eq_left_of_eq_true (eq_true u.2)]
  have hq_eq : ∀ u : {u // u ∈ T}, q u.1 = q_sub u := fun u => by
    simp only [q, dite_eq_left_of_eq_true (eq_true u.2)]
  refine ⟨p, q, ⟨?_, ?_, ?_, ?_⟩, hp_eq⟩
  · intro a ha b hb hab
    rw [hp_eq ⟨a, ha⟩, hp_eq ⟨b, hb⟩] at hab
    exact congrArg Subtype.val (hf.injective hab)
  · intro t ht
    rw [hp_eq ⟨t, ht⟩]
    exact hf.adj ⟨t, ht⟩
  · intro t ht
    rw [hp_eq ⟨t, ht⟩, hq_eq ⟨t, ht⟩]
    exact hq_adj ⟨t, ht⟩
  · intro t ht
    rw [hq_eq ⟨t, ht⟩]
    exact hq_ne ⟨t, ht⟩

/-! ### Definition 5.3: Split-assignment potential -/

/-- **Definition 5.3** (Section 5.2, Split-assignment potential): for a criticality cost
`crt : V → V → ℕ` and a split-assignment `α`, its potential is
`Φ_frac(α) = ∑_{v ∈ V \ T} ∑_{t ∈ T} α(v, t) * crt_v(t)`. -/
@[expose] def splitAssignmentPotential [Fintype V] [DecidableEq V]
    (T : Finset V) (crt : V → V → ℕ) (α : V → V → ℕ) : ℕ :=
  ∑ v ∈ (Finset.univ : Finset V).filter (· ∉ T), ∑ t ∈ T, α v t * crt v t

/-! ### Simple cycles in the weighted reassignment graph -/

/-- A simple directed cycle `cycle 0 → cycle 1 → ⋯ → cycle (r - 1) → cycle 0` of length `r ≥ 2`
in the weighted reassignment graph `R` whose incoming edge at `t ∈ T` is `s_of t → t`
(Lemma 5.4). -/
structure IsWeightedReassignmentCycle (T : Finset V) (s_of : V → V) {r : ℕ}
    (cycle : Fin r → V) : Prop where
  /-- The cycle has length at least two. -/
  length_ge_two : 2 ≤ r
  /-- Every vertex on the cycle is a terminal in `T`. -/
  mem : ∀ i : Fin r, cycle i ∈ T
  /-- The terminals on the cycle are pairwise distinct (simple cycle). -/
  injective : Function.Injective cycle
  /-- For each `i`, the edge `cycle i → cycle (nextIdx i)` is the incoming edge of
  `cycle (nextIdx i)` in `R`, that is, `s_of (cycle (nextIdx i)) = cycle i`. -/
  edge_eq : ∀ i : Fin r, s_of (cycle (nextIdx i)) = cycle i

/-- Equivalent backward form of the cycle edge relation: `s_of (cycle i) = cycle (prevIdx i)`. -/
theorem IsWeightedReassignmentCycle.pred_eq {T : Finset V} {s_of : V → V} {r : ℕ}
    {cycle : Fin r → V} (hcycle : IsWeightedReassignmentCycle T s_of cycle) (i : Fin r) :
    s_of (cycle i) = cycle (prevIdx i) := by
  have h := hcycle.edge_eq (prevIdx i)
  rw [nextIdx_prevIdx] at h
  exact h

/-- `prevIdx` is bijective on `Fin r`. -/
private theorem prevIdx_bijective {r : ℕ} : Function.Bijective (prevIdx (r := r)) :=
  ⟨prevIdx_injective, fun i => ⟨nextIdx i, prevIdx_nextIdx i⟩⟩

/-- Every endofunction on a finite type has a repeated iterate `pred^[a] x₀ = pred^[b] x₀` with
`a < b`. -/
private theorem exists_repeat_iterate {α : Type*} [Finite α] (pred : α → α) (x₀ : α) :
    ∃ b : ℕ, ∃ a < b, pred^[a] x₀ = pred^[b] x₀ := by
  have : Fintype α := Fintype.ofFinite α
  let f : Fin (Fintype.card α + 1) → α := fun i => pred^[i.1] x₀
  have hlt : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt_ij | hgt_ij
  · exact ⟨j.1, i.1, hlt_ij, hfeq⟩
  · exact ⟨i.1, j.1, hgt_ij, hfeq.symm⟩

/-- Any fixed-point-free endomorphism of a nonempty finset `T` admits a simple cycle of length at
least two in the `nextIdx` orientation. -/
private theorem exists_weighted_cycle_of_endomorphism {T : Finset V} (hT : T.Nonempty)
    (pred : V → V) (hclosed : ∀ t ∈ T, pred t ∈ T) (hno_fix : ∀ t ∈ T, pred t ≠ t) :
    ∃ (r : ℕ) (cycle : Fin r → V), IsWeightedReassignmentCycle T pred cycle := by
  classical
  let predSub : {x // x ∈ T} → {x // x ∈ T} := fun x => ⟨pred x.1, hclosed x.1 x.2⟩
  let x₀ : {x // x ∈ T} := ⟨hT.choose, hT.choose_spec⟩
  have hex_rep := exists_repeat_iterate predSub x₀
  let b : ℕ := Nat.find hex_rep
  have hb_min : ∀ b' < b, ∀ a' < b', predSub^[a'] x₀ ≠ predSub^[b'] x₀ := fun b' hb' a' ha' hEq =>
    Nat.find_min hex_rep hb' ⟨a', ha', hEq⟩
  obtain ⟨a, hab, hloop⟩ := Nat.find_spec hex_rep
  let r : ℕ := b - a
  have hr_pos : 0 < r := Nat.sub_pos_of_lt hab
  let u : Fin r → {x // x ∈ T} := fun j => predSub^[a + (r - 1 - j.1)] x₀
  have hstep : ∀ i : Fin r, predSub (u (nextIdx i)) = u i := fun i => by
    dsimp only [u, nextIdx]
    rw [← Function.iterate_succ_apply' predSub, Nat.succ_eq_add_one]
    by_cases hi : i.1 + 1 < r
    · rw [Nat.mod_eq_of_lt hi]
      have h1 : a + (r - 1 - (i.1 + 1)) + 1 = a + (r - 1 - i.1) := by omega
      rw [h1]
    · have heq : i.1 + 1 = r := by omega
      rw [heq, Nat.mod_self]
      have h1 : a + (r - 1 - 0) + 1 = b := by omega
      have h2 : a + (r - 1 - i.1) = a := by omega
      rw [h1, h2, hloop]
  have hu_inj : Function.Injective u := fun i j hij => by
    by_contra hne
    have hval_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne (show a + (r - 1 - i.1) ≠ a + (r - 1 - j.1) by omega) with hlt | hgt
    · exact hb_min (a + (r - 1 - j.1)) (by omega) (a + (r - 1 - i.1)) hlt hij
    · exact hb_min (a + (r - 1 - i.1)) (by omega) (a + (r - 1 - j.1)) hgt hij.symm
  have hr_ge : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    let i0 : Fin r := ⟨0, hr_pos⟩
    have hn0 : nextIdx i0 = i0 := Fin.ext (by dsimp only [nextIdx, i0]; rw [hr1])
    have hfix := congrArg Subtype.val (hstep i0)
    rw [hn0] at hfix
    exact hno_fix (u i0).1 (u i0).2 hfix
  exact ⟨r, fun i => (u i).1, hr_ge, fun i => (u i).2,
    fun i j hij => hu_inj (Subtype.ext hij), fun i => congrArg Subtype.val (hstep i)⟩

/-- **Lemma 5.4, part 1 (existence of a cycle)**: if `T` is nonempty and every secondary edge
`(p t, q t)` (`t ∈ T`) is critical for assigning `v_of t` to `s_of t`, then the reassignment
graph `R` contains a simple directed cycle of length at least two. -/
theorem lemma_5_4_exists_cycle [Finite V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {p q v_of s_of : V → V} (hT : T.Nonempty) (hM : IsMatchingWithSecondary G T p q)
    (hcrit : ∀ t ∈ T, IsCritical G T (p t) (q t) (v_of t) (s_of t)) :
    ∃ (r : ℕ) (cycle : Fin r → V), IsWeightedReassignmentCycle T s_of cycle := by
  have hclosed : ∀ t ∈ T, s_of t ∈ T := fun t ht => (hcrit t ht).left.mem
  have hno_fix : ∀ t ∈ T, s_of t ≠ t := fun t ht heq =>
    lemma_4_13 G T (hM.adj_matching t ht) (hM.secondary_ne t ht) (heq ▸ hcrit t ht)
  exact exists_weighted_cycle_of_endomorphism hT s_of hclosed hno_fix

/-! ### Cycle shift of a split-assignment -/

/-- Unit increment at `(v, t)` produced by shifting along `cycle` with edge labels
`v_of (cycle j)`. -/
private def cycleInc [DecidableEq V] (v_of : V → V) {r : ℕ} (cycle : Fin r → V) (v t : V) : ℕ :=
  ∑ j : Fin r, if v = v_of (cycle j) ∧ t = cycle j then 1 else 0

/-- Unit decrement at `(v, t)` produced by shifting along `cycle` with edge labels
`v_of (cycle j)`. -/
private def cycleDec [DecidableEq V] (v_of : V → V) {r : ℕ} (cycle : Fin r → V) (v t : V) : ℕ :=
  ∑ j : Fin r, if v = v_of (cycle j) ∧ t = cycle (prevIdx j) then 1 else 0

/-- The split-assignment obtained by shifting one unit of weight along `cycle` (Lemma 5.4):
for each `j : Fin r`, decreases `α(v_of (cycle j), cycle (prevIdx j))` by `1` and increases
`α(v_of (cycle j), cycle j)` by `1`. -/
def shiftSplitAlongCycle [DecidableEq V] (α : V → V → ℕ) (v_of : V → V)
    {r : ℕ} (cycle : Fin r → V) (v t : V) : ℕ :=
  α v t + cycleInc v_of cycle v t - cycleDec v_of cycle v t

/-- Every entry decremented by `cycleDec` is decremented by at most `1`, and is positive in `α`,
so `cycleDec ≤ α`. -/
private theorem cycleDec_le_alpha [DecidableEq V] {T : Finset V} {α : V → V → ℕ}
    {v_of s_of : V → V} {r : ℕ} {cycle : Fin r → V}
    (hcycle : IsWeightedReassignmentCycle T s_of cycle)
    (hpos : ∀ t ∈ T, 0 < α (v_of t) (s_of t)) (v t : V) :
    cycleDec v_of cycle v t ≤ α v t := by
  by_cases hex : ∃ j : Fin r, v = v_of (cycle j) ∧ t = cycle (prevIdx j)
  · obtain ⟨j₀, hv, ht⟩ := hex
    have hsum : cycleDec v_of cycle v t = 1 := by
      unfold cycleDec
      rw [Finset.sum_eq_single j₀]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hv, ht⟩)]
      · intro j _ hne
        have hnot : ¬ (v = v_of (cycle j) ∧ t = cycle (prevIdx j)) := fun ⟨_, htj⟩ =>
          hne (prevIdx_injective (hcycle.injective (htj.symm.trans ht)))
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hsum, hv, ht, ← hcycle.pred_eq j₀]
    exact hpos (cycle j₀) (hcycle.mem j₀)
  · have hsum : cycleDec v_of cycle v t = 0 := by
      unfold cycleDec
      refine Finset.sum_eq_zero fun j _ =>
        ite_eq_right_of_eq_false _ _ (eq_false fun h => hex ⟨j, h⟩)
    rw [hsum]
    exact Nat.zero_le _

/-- Conservation identity for `shiftSplitAlongCycle`: `α' v t + dec v t = α v t + inc v t`. -/
private theorem shiftSplit_add_dec [DecidableEq V] {T : Finset V} {α : V → V → ℕ}
    {v_of s_of : V → V} {r : ℕ} {cycle : Fin r → V}
    (hcycle : IsWeightedReassignmentCycle T s_of cycle)
    (hpos : ∀ t ∈ T, 0 < α (v_of t) (s_of t)) (v t : V) :
    shiftSplitAlongCycle α v_of cycle v t + cycleDec v_of cycle v t =
      α v t + cycleInc v_of cycle v t := by
  have hle := cycleDec_le_alpha hcycle hpos v t
  unfold shiftSplitAlongCycle
  omega

/-- Weighted sum of `cycleInc` over `(V \ T) × T` collapses to the sum along the cycle. -/
private theorem sum_cycleInc_mul [Fintype V] [DecidableEq V] {T : Finset V} {v_of : V → V}
    {r : ℕ} (cycle : Fin r → V) (hmem : ∀ j, cycle j ∈ T) (hv_not_T : ∀ j, v_of (cycle j) ∉ T)
    (f : V → V → ℕ) :
    ∑ v ∈ (Finset.univ : Finset V).filter (· ∉ T), ∑ t ∈ T, cycleInc v_of cycle v t * f v t =
      ∑ j : Fin r, f (v_of (cycle j)) (cycle j) := by
  simp only [cycleInc, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  have hinner : ∀ v ∈ (Finset.univ : Finset V).filter (· ∉ T),
      ∑ t ∈ T, ∑ j : Fin r, (if v = v_of (cycle j) ∧ t = cycle j then f v t else 0) =
        ∑ j : Fin r, ∑ t ∈ T, (if v = v_of (cycle j) ∧ t = cycle j then f v t else 0) :=
    fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hv_mem : v_of (cycle j) ∈ (Finset.univ : Finset V).filter (· ∉ T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_not_T j⟩
  rw [Finset.sum_eq_single (v_of (cycle j))]
  · rw [Finset.sum_eq_single (cycle j)]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩)]
    · intro t _ hne; rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.right)]
    · intro h; exact absurd (hmem j) h
  · intro v _ hne
    exact Finset.sum_eq_zero fun t _ =>
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.left)
  · intro h; exact absurd hv_mem h

/-- Weighted sum of `cycleDec` over `(V \ T) × T` collapses to the sum along the cycle. -/
private theorem sum_cycleDec_mul [Fintype V] [DecidableEq V] {T : Finset V} {v_of : V → V}
    {r : ℕ} (cycle : Fin r → V) (hmem : ∀ j, cycle j ∈ T) (hv_not_T : ∀ j, v_of (cycle j) ∉ T)
    (f : V → V → ℕ) :
    ∑ v ∈ (Finset.univ : Finset V).filter (· ∉ T), ∑ t ∈ T, cycleDec v_of cycle v t * f v t =
      ∑ j : Fin r, f (v_of (cycle j)) (cycle (prevIdx j)) := by
  simp only [cycleDec, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  have hinner : ∀ v ∈ (Finset.univ : Finset V).filter (· ∉ T),
      ∑ t ∈ T, ∑ j : Fin r, (if v = v_of (cycle j) ∧ t = cycle (prevIdx j) then f v t else 0) =
        ∑ j : Fin r, ∑ t ∈ T, (if v = v_of (cycle j) ∧ t = cycle (prevIdx j) then f v t else 0) :=
    fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hv_mem : v_of (cycle j) ∈ (Finset.univ : Finset V).filter (· ∉ T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_not_T j⟩
  rw [Finset.sum_eq_single (v_of (cycle j))]
  · rw [Finset.sum_eq_single (cycle (prevIdx j))]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩)]
    · intro t _ hne; rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.right)]
    · intro h; exact absurd (hmem (prevIdx j)) h
  · intro v _ hne
    exact Finset.sum_eq_zero fun t _ =>
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.left)
  · intro h; exact absurd hv_mem h

/-- Row-sum balance: each non-terminal sends the same total weight after `shiftSplitAlongCycle`. -/
private theorem shiftSplit_row_sum [DecidableEq V] {T : Finset V} {α : V → V → ℕ}
    {v_of s_of : V → V} {r : ℕ} {cycle : Fin r → V}
    (hcycle : IsWeightedReassignmentCycle T s_of cycle)
    (hpos : ∀ t ∈ T, 0 < α (v_of t) (s_of t)) (v : V) :
    ∑ t ∈ T, shiftSplitAlongCycle α v_of cycle v t = ∑ t ∈ T, α v t := by
  have hsum_eq : (∑ t ∈ T, shiftSplitAlongCycle α v_of cycle v t) +
      (∑ t ∈ T, cycleDec v_of cycle v t) =
      (∑ t ∈ T, α v t) + (∑ t ∈ T, cycleInc v_of cycle v t) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => shiftSplit_add_dec hcycle hpos v t
  have hinc_row : ∑ t ∈ T, cycleInc v_of cycle v t =
      ∑ j : Fin r, if v = v_of (cycle j) then 1 else 0 := by
    unfold cycleInc; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (cycle j)]
    · simp only [and_true]
    · intro t _ hne; exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.right)
    · intro h; exact absurd (hcycle.mem j) h
  have hdec_row : ∑ t ∈ T, cycleDec v_of cycle v t =
      ∑ j : Fin r, if v = v_of (cycle j) then 1 else 0 := by
    unfold cycleDec; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (cycle (prevIdx j))]
    · simp only [and_true]
    · intro t _ hne; exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.right)
    · intro h; exact absurd (hcycle.mem (prevIdx j)) h
  rw [hinc_row, hdec_row] at hsum_eq
  omega

/-- Column-sum balance: each terminal receives the same total weight after
`shiftSplitAlongCycle`. -/
private theorem shiftSplit_col_sum [Fintype V] [DecidableEq V] {T : Finset V} {α : V → V → ℕ}
    {v_of s_of : V → V} {r : ℕ} {cycle : Fin r → V}
    (hcycle : IsWeightedReassignmentCycle T s_of cycle)
    (hv_not_T : ∀ j, v_of (cycle j) ∉ T)
    (hpos : ∀ t ∈ T, 0 < α (v_of t) (s_of t)) (t : V) :
    ∑ v ∈ (Finset.univ : Finset V).filter (· ∉ T), shiftSplitAlongCycle α v_of cycle v t =
      ∑ v ∈ (Finset.univ : Finset V).filter (· ∉ T), α v t := by
  have hsum_eq :
      (∑ v ∈ (Finset.univ : Finset V).filter (· ∉ T), shiftSplitAlongCycle α v_of cycle v t) +
        (∑ v ∈ (Finset.univ : Finset V).filter (· ∉ T), cycleDec v_of cycle v t) =
      (∑ v ∈ (Finset.univ : Finset V).filter (· ∉ T), α v t) +
        (∑ v ∈ (Finset.univ : Finset V).filter (· ∉ T), cycleInc v_of cycle v t) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => shiftSplit_add_dec hcycle hpos v t
  have hinc_col : ∑ v ∈ (Finset.univ : Finset V).filter (· ∉ T), cycleInc v_of cycle v t =
      ∑ j : Fin r, if t = cycle j then 1 else 0 := by
    unfold cycleInc; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (v_of (cycle j))]
    · simp only [true_and]
    · intro v _ hne; exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.left)
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (v_of (cycle j)), hv_not_T j⟩) h
  have hdec_col : ∑ v ∈ (Finset.univ : Finset V).filter (· ∉ T), cycleDec v_of cycle v t =
      ∑ j : Fin r, if t = cycle j then 1 else 0 := by
    unfold cycleDec; rw [Finset.sum_comm]
    calc
      ∑ j : Fin r, ∑ v ∈ (Finset.univ : Finset V).filter (· ∉ T),
          (if v = v_of (cycle j) ∧ t = cycle (prevIdx j) then 1 else 0)
          = ∑ j : Fin r, if t = cycle (prevIdx j) then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single (v_of (cycle j))]
            · simp only [true_and]
            · intro v _ hne; exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.left)
            · intro h
              exact absurd
                (Finset.mem_filter.mpr ⟨Finset.mem_univ (v_of (cycle j)), hv_not_T j⟩) h
      _ = ∑ j : Fin r, if t = cycle j then 1 else 0 :=
          Fintype.sum_bijective prevIdx prevIdx_bijective _ _ (fun _ => rfl)
  rw [hinc_col, hdec_col] at hsum_eq
  omega

/-- Shifting along `cycle` preserves the Flow-Essential Split-Assignment witness condition. -/
private theorem shiftSplit_isWitness [Fintype V] [DecidableEq V] {G : Digraph V} {T : Finset V}
    {c w : V → ℕ} {α : V → V → ℕ} {p q v_of s_of : V → V} {r : ℕ} {cycle : Fin r → V}
    (hM : IsMatchingWithSecondary G T p q) (hα : IsSplitAssignmentWitness G T c w α)
    (hpos : ∀ t ∈ T, 0 < α (v_of t) (s_of t))
    (hcrit : ∀ t ∈ T, IsCritical G T (p t) (q t) (v_of t) (s_of t))
    (hcycle : IsWeightedReassignmentCycle T s_of cycle) :
    IsSplitAssignmentWitness G T c w (shiftSplitAlongCycle α v_of cycle) := by
  have hv_not_T : ∀ j, v_of (cycle j) ∉ T := fun j =>
    (hcrit (cycle j) (hcycle.mem j)).left.not_mem
  refine ⟨fun v hv => ?_, fun v hv t ht hgt => ?_, fun t ht => ?_⟩
  · rw [shiftSplit_row_sum hcycle hpos v, hα.isSplitAssignment v hv]
  · have hsum := shiftSplit_add_dec hcycle hpos v t
    by_cases hαpos : 0 < α v t
    · exact hα.isEssential v hv t ht hαpos
    · have hinc_pos : 0 < cycleInc v_of cycle v t := by omega
      have hex : ∃ j : Fin r, v = v_of (cycle j) ∧ t = cycle j := by
        by_contra hno
        have hzero : cycleInc v_of cycle v t = 0 := by
          unfold cycleInc
          refine Finset.sum_eq_zero fun j _ =>
            ite_eq_right_of_eq_false _ _ (eq_false fun h => hno ⟨j, h⟩)
        omega
      obtain ⟨j, rfl, rfl⟩ := hex
      exact lemma_4_9 G T (hcycle.mem j) (hM.adj_matching _ (hcycle.mem j))
        (hM.secondary_ne _ (hcycle.mem j)) (hcrit _ (hcycle.mem j))
  · rw [shiftSplit_col_sum hcycle hv_not_T hpos t]
    exact hα.sum_le t ht

/-! ### Lemma 5.4: Cycle shift decreases the weighted potential -/

/-- **Lemma 5.4, part 2 (potential decrease)**: shifting a split-assignment witness `α` by one
unit along any simple directed cycle `cycle` in the reassignment graph yields a valid witness of
strictly smaller potential. -/
theorem lemma_5_4_shift [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) (c w : V → ℕ)
    (α : V → V → ℕ) {p q v_of s_of : V → V} {r : ℕ} {cycle : Fin r → V}
    (hM : IsMatchingWithSecondary G T p q) (hα : IsSplitAssignmentWitness G T c w α)
    (hpos : ∀ t ∈ T, 0 < α (v_of t) (s_of t))
    (hcrit : ∀ t ∈ T, IsCritical G T (p t) (q t) (v_of t) (s_of t))
    (hcycle : IsWeightedReassignmentCycle T s_of cycle) :
    IsSplitAssignmentWitness G T c w (shiftSplitAlongCycle α v_of cycle) ∧
      splitAssignmentPotential T (criticalityCost G T p q) (shiftSplitAlongCycle α v_of cycle) <
        splitAssignmentPotential T (criticalityCost G T p q) α := by
  have hv_not_T : ∀ j, v_of (cycle j) ∉ T := fun j =>
    (hcrit (cycle j) (hcycle.mem j)).left.not_mem
  have hα' := shiftSplit_isWitness hM hα hpos hcrit hcycle
  let crt := criticalityCost G T p q
  have hpot_eq :
      splitAssignmentPotential T crt (shiftSplitAlongCycle α v_of cycle) +
        ∑ j : Fin r, crt (v_of (cycle j)) (cycle (prevIdx j)) =
      splitAssignmentPotential T crt α + ∑ j : Fin r, crt (v_of (cycle j)) (cycle j) := by
    rw [← sum_cycleDec_mul cycle hcycle.mem hv_not_T crt,
      ← sum_cycleInc_mul cycle hcycle.mem hv_not_T crt]
    unfold splitAssignmentPotential
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by
      rw [← add_mul, ← add_mul, shiftSplit_add_dec hcycle hpos v t]
  have hcrt_lt : ∀ j : Fin r,
      crt (v_of (cycle j)) (cycle j) < crt (v_of (cycle j)) (cycle (prevIdx j)) := fun j => by
    rw [← hcycle.pred_eq j]
    exact criticalityCost_lt_of_isCritical hM (hcycle.mem j) (hcrit (cycle j) (hcycle.mem j))
  have hsum_lt : ∑ j : Fin r, crt (v_of (cycle j)) (cycle j) <
      ∑ j : Fin r, crt (v_of (cycle j)) (cycle (prevIdx j)) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, by have := hcycle.length_ge_two; omega⟩, Finset.mem_univ _⟩
      fun j _ => hcrt_lt j
  exact ⟨hα', by dsimp only [crt] at hpot_eq hsum_lt; omega⟩

/-- **Lemma 5.4** (Section 5.2, Cycle shift decreases the weighted potential):
Given a nonempty terminal set `T`, a matching with secondary edges `M = {(p t, t), (p t, q t)}`,
a flow-essential split-assignment witness `α`, and for every `t ∈ T` a pair `(v_of t, s_of t)`
with `α(v_of t, s_of t) > 0` and `(p t, q t)` critical for assigning `v_of t` to `s_of t`, the
reassignment graph `R` contains a simple directed cycle of length at least two, and shifting one
unit of weight along it produces a flow-essential split-assignment witness `α'` with
`Φ_frac(α') < Φ_frac(α)`. -/
theorem lemma_5_4 [Fintype V] [DecidableEq V] (G : Digraph V) (T : Finset V) (c w : V → ℕ)
    (α : V → V → ℕ) {p q v_of s_of : V → V}
    (hT : T.Nonempty) (hM : IsMatchingWithSecondary G T p q)
    (hα : IsSplitAssignmentWitness G T c w α)
    (hpos : ∀ t ∈ T, 0 < α (v_of t) (s_of t))
    (hcrit : ∀ t ∈ T, IsCritical G T (p t) (q t) (v_of t) (s_of t)) :
    ∃ (r : ℕ) (cycle : Fin r → V), IsWeightedReassignmentCycle T s_of cycle ∧
      IsSplitAssignmentWitness G T c w (shiftSplitAlongCycle α v_of cycle) ∧
      splitAssignmentPotential T (criticalityCost G T p q) (shiftSplitAlongCycle α v_of cycle) <
        splitAssignmentPotential T (criticalityCost G T p q) α := by
  obtain ⟨r, cycle, hcycle⟩ := lemma_5_4_exists_cycle hT hM hcrit
  obtain ⟨hα', hlt⟩ := lemma_5_4_shift G T c w α hM hα hpos hcrit hcycle
  exact ⟨r, cycle, hcycle, hα', hlt⟩

/-! ### Lemma 5.5 (graph part): A minimum-potential witness yields a removable secondary edge -/

/-- Existence of a minimum-potential flow-essential split-assignment witness whenever the
Flow-Essential Split-Assignment Condition holds. -/
theorem exists_minPotential_splitAssignment [Fintype V] [DecidableEq V]
    {G : Digraph V} {T : Finset V} {c w : V → ℕ} (crt : V → V → ℕ)
    (hcond : SatisfiesSplitAssignmentCondition G T c w) :
    ∃ α : V → V → ℕ, IsSplitAssignmentWitness G T c w α ∧
      ∀ α', IsSplitAssignmentWitness G T c w α' →
        splitAssignmentPotential T crt α ≤ splitAssignmentPotential T crt α' := by
  classical
  have hex : ∃ m : ℕ, ∃ α, IsSplitAssignmentWitness G T c w α ∧
      splitAssignmentPotential T crt α = m := by
    obtain ⟨α, hα⟩ := hcond
    exact ⟨splitAssignmentPotential T crt α, α, hα, rfl⟩
  obtain ⟨α, hα, hm⟩ := Nat.find_spec hex
  refine ⟨α, hα, fun α' hα' => ?_⟩
  rw [hm]
  exact Nat.find_min' hex ⟨α', hα', rfl⟩

/-- **Lemma 5.5 (graph part)**: Let `α` be a flow-essential split-assignment witness minimizing
the potential `Φ_frac` for the criticality cost of a matching with secondary edges
`IsMatchingWithSecondary G T p q`, where `T` is nonempty. Then there is a terminal `t ∈ T` whose
secondary edge `e_t = (p t, q t)` is not critical for any pair `(v, s)` with `v ∉ T`, `s ∈ T`,
and `α(v, s) > 0`; moreover, `α` remains a valid witness in `G ∖ e_t`. -/
theorem lemma_5_5_removable [Fintype V] [DecidableEq V]
    (G : Digraph V) (T : Finset V) (c w : V → ℕ) (α : V → V → ℕ) {p q : V → V}
    (hT : T.Nonempty) (hM : IsMatchingWithSecondary G T p q)
    (hα : IsSplitAssignmentWitness G T c w α)
    (hmin : ∀ α', IsSplitAssignmentWitness G T c w α' →
      splitAssignmentPotential T (criticalityCost G T p q) α ≤
        splitAssignmentPotential T (criticalityCost G T p q) α') :
    ∃ t ∈ T,
      (∀ v, v ∉ T → ∀ s ∈ T, 0 < α v s → ¬ IsCritical G T (p t) (q t) v s) ∧
      IsSplitAssignmentWitness (deleteEdge G (p t) (q t)) T c w α := by
  have hex_nc : ∃ t ∈ T,
      ∀ v, v ∉ T → ∀ s ∈ T, 0 < α v s → ¬ IsCritical G T (p t) (q t) v s := by
    by_contra hall
    push Not at hall
    have hchoose : ∀ t : V, ∃ v s : V,
        t ∈ T → 0 < α v s ∧ IsCritical G T (p t) (q t) v s := fun t => by
      by_cases ht : t ∈ T
      · obtain ⟨v, _, s, _, hpos, hcrit⟩ := hall t ht
        exact ⟨v, s, fun _ => ⟨hpos, hcrit⟩⟩
      · exact ⟨t, t, fun h => absurd h ht⟩
    choose v_of s_of hspec using hchoose
    obtain ⟨_, _, _, hα', hlt⟩ := lemma_5_4 G T c w α hT hM hα
      (fun t ht => (hspec t ht).left) (fun t ht => (hspec t ht).right)
    have hle := hmin _ hα'
    omega
  obtain ⟨t, ht, hnc⟩ := hex_nc
  refine ⟨t, ht, hnc, hα.isSplitAssignment, ?_, hα.sum_le⟩
  intro v hv s hs hpos
  have hess := hα.isEssential v hv s hs hpos
  by_contra hnot
  exact hnc v hv s hs hpos ⟨hess, hnot⟩

end Papers.arxiv_2608_30945

end
