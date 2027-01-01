/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow
public import Papers.arxiv_2608_30945.Basic.Network
public import Papers.arxiv_2608_30945.Flow.MinCostBellmanFord
import Mathlib.Algebra.Order.Group.Int

/-!
# Cost networks, residual matrices, and complementary slackness

This file defines `MaxFlow.costNetwork` (embedding a capacity and cost matrix into cslib-frontier's
`CostNetwork (Fin N) ℤ`), proves shape and entry lemmas for `MaxFlow.admissible` and the phase
update `MaxFlow.combinePhaseRes`, and translates complementary slackness and negative-cycle absence
between cslib-frontier's `CostNetwork.Flow` and the matrix residual equation.

## Main definitions

* `MaxFlow.costNetwork`: the `CostNetwork (Fin cap.length) ℤ` for `(cap, cost, s, t, val)`.
* `MaxFlow.NoAntiparallel`: no pair of antiparallel arcs has positive capacity.
* `MaxFlow.combinePhaseRes`: the matrix update `res - A + A'` of `costPhase`.

## Main results

* `MaxFlow.compSlackness_iff_res`: complementary slackness expressed on the residual matrix.
* `MaxFlow.hasNoNegCycle_of_isMinCost`: a minimum-cost flow's residual matrix has no negative
  cycles.
-/

public section

namespace Papers.arxiv_2608_30945.MaxFlow

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Cost network and non-antiparallel capacities -/

/-- The minimum-cost flow network on `Fin cap.length` with capacities `entry cap`, costs
`entry cost`, balance `val` at `s`, `-val` at `t`, and `0` elsewhere. -/
@[expose] def costNetwork (cap cost : List (List ℕ)) (s t : Fin cap.length) (val : ℤ) :
    CostNetwork (Fin cap.length) ℤ :=
  CostNetwork.ofNetwork (network cap s t) (fun u w => (entry cost u w : ℤ)) val

/-- No pair of antiparallel arcs (and in particular no self-loop) has positive capacity. -/
@[expose] def NoAntiparallel (cap : List (List ℕ)) : Prop :=
  ∀ u w : Fin cap.length, entry cap u w = 0 ∨ entry cap w u = 0

/-- The entrywise update `res - A + A'` performed by `costPhase`. -/
@[expose] def combinePhaseRes (res A A' : List (List ℕ)) : List (List ℕ) :=
  List.zipWith (fun r p => List.zipWith (fun x y => x - y.1 + y.2) r (p.1.zip p.2))
    res (A.zip A')

/-! ### Matrix shape and entry lemmas for `admissible` and `combinePhaseRes` -/

private theorem entry_eq_getElem {a : List (List ℕ)} (ha : IsSquare a) {u w : ℕ}
    (hu : u < a.length) (hw : w < a.length) :
    entry a u w = a[u][w]'(by rw [ha a[u] (List.getElem_mem hu)]; exact hw) := by
  have hrow : a[u].length = a.length := ha a[u] (List.getElem_mem hu)
  have hw' : w < a[u].length := by rw [hrow]; exact hw
  simp only [entry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some,
    List.getElem?_eq_getElem hw']

/-- `admissible` preserves the row count of `res`. -/
theorem length_admissible (cap cost res : List (List ℕ)) (d : List (Option ℤ)) :
    (admissible cap cost res d).length = res.length := by
  simp [admissible]

/-- `admissible` preserves squareness of `res`. -/
theorem isSquare_admissible {cap cost res : List (List ℕ)} (hres : IsSquare res)
    (d : List (Option ℤ)) : IsSquare (admissible cap cost res d) := by
  intro row hrow
  rw [length_admissible]
  unfold admissible at hrow
  rw [List.mem_iff_getElem] at hrow
  obtain ⟨u, hu, rfl⟩ := hrow
  simp only [List.length_mapIdx] at hu
  rw [List.getElem_mapIdx]
  simp [hres _ (List.getElem_mem hu)]

/-- Entry `(u, w)` of `admissible cap cost res d` for in-bounds indices of a square matrix. -/
theorem entry_admissible {cap cost res : List (List ℕ)} (hres : IsSquare res)
    (d : List (Option ℤ)) {u w : ℕ} (hu : u < res.length) (hw : w < res.length) :
    entry (admissible cap cost res d) u w =
      match d.getD u none, d.getD w none with
      | some du, some dw => if dw = du + resCost cap cost u w then entry res u w else 0
      | _, _ => 0 := by
  have hsqA := isSquare_admissible (cap := cap) (cost := cost) hres d
  have hlenA : (admissible cap cost res d).length = res.length := length_admissible ..
  rw [entry_eq_getElem hsqA (hlenA.symm ▸ hu) (hlenA.symm ▸ hw), entry_eq_getElem hres hu hw]
  simp only [admissible, List.getElem_mapIdx]
  rfl

/-- Every entry of the admissible network is bounded above by the corresponding residual entry. -/
theorem entry_admissible_le {cap cost res : List (List ℕ)} (hres : IsSquare res)
    (d : List (Option ℤ)) {u w : ℕ} (hu : u < res.length) (hw : w < res.length) :
    entry (admissible cap cost res d) u w ≤ entry res u w := by
  rw [entry_admissible hres d hu hw]
  cases d.getD u none <;> cases d.getD w none <;> try exact Nat.zero_le _
  dsimp only
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-- `combinePhaseRes` preserves the row count when `A` and `A'` match `res`. -/
theorem length_combinePhaseRes {res A A' : List (List ℕ)}
    (hA : A.length = res.length) (hA' : A'.length = res.length) :
    (combinePhaseRes res A A').length = res.length := by
  simp [combinePhaseRes, hA, hA']

/-- `combinePhaseRes` preserves squareness when `res`, `A`, and `A'` are square of equal size. -/
theorem isSquare_combinePhaseRes {res A A' : List (List ℕ)}
    (hres : IsSquare res) (hA_sq : IsSquare A) (hA'_sq : IsSquare A')
    (hA : A.length = res.length) (hA' : A'.length = res.length) :
    IsSquare (combinePhaseRes res A A') := by
  intro row hrow
  rw [length_combinePhaseRes hA hA']
  unfold combinePhaseRes at hrow
  rw [List.mem_iff_getElem] at hrow
  obtain ⟨u, hu, rfl⟩ := hrow
  simp only [List.length_zipWith, List.length_zip, hA, hA', min_self] at hu
  rw [List.getElem_zipWith]
  simp only [List.getElem_zip, List.length_zipWith, List.length_zip]
  have hr : res[u].length = res.length := hres _ (List.getElem_mem hu)
  have huA : u < A.length := by omega
  have huA' : u < A'.length := by omega
  have ha : A[u].length = res.length := by rw [hA_sq _ (List.getElem_mem huA), hA]
  have ha' : A'[u].length = res.length := by rw [hA'_sq _ (List.getElem_mem huA'), hA']
  simp [hr, ha, ha']

/-- Entry `(u, w)` of `combinePhaseRes res A A'` is `entry res u w - entry A u w + entry A' u w`. -/
theorem entry_combinePhaseRes {res A A' : List (List ℕ)}
    (hres : IsSquare res) (hA_sq : IsSquare A) (hA'_sq : IsSquare A')
    (hA : A.length = res.length) (hA' : A'.length = res.length)
    {u w : ℕ} (hu : u < res.length) (hw : w < res.length) :
    entry (combinePhaseRes res A A') u w =
      entry res u w - entry A u w + entry A' u w := by
  have hsqC := isSquare_combinePhaseRes hres hA_sq hA'_sq hA hA'
  have hlenC := length_combinePhaseRes hA hA'
  rw [entry_eq_getElem hsqC (hlenC.symm ▸ hu) (hlenC.symm ▸ hw),
    entry_eq_getElem hres hu hw,
    entry_eq_getElem hA_sq (hA.symm ▸ hu) (hA.symm ▸ hw),
    entry_eq_getElem hA'_sq (hA'.symm ▸ hu) (hA'.symm ▸ hw)]
  simp [combinePhaseRes]

/-! ### Residual equations, complementary slackness, and negative cycles -/

/-- Under `NoAntiparallel`, an arc with positive forward capacity carries zero reverse flow. -/
theorem flow_rev_eq_zero_of_pos_cap {cap cost : List (List ℕ)}
    {s t : Fin cap.length} {val : ℤ} (hno : NoAntiparallel cap)
    (f : (costNetwork cap cost s t val).Flow) {u w : Fin cap.length}
    (hpos : 0 < entry cap u w) : f w u = 0 := by
  have hzero : entry cap w u = 0 := by
    rcases hno u w with h | h <;> omega
  have hle : f w u ≤ entry cap w u := f.le_cap w u
  omega

/-- Forward residual capacity on an arc with positive capacity equals `cap u w - f u w`. -/
theorem entry_res_of_pos_cap {cap cost res : List (List ℕ)}
    {s t : Fin cap.length} {val : ℤ} (hno : NoAntiparallel cap)
    (f : (costNetwork cap cost s t val).Flow)
    (hres : ∀ u w : Fin cap.length, entry res u w + f u w = entry cap u w + f w u)
    {u w : Fin cap.length} (hpos : 0 < entry cap u w) :
    entry res u w = entry cap u w - f u w := by
  have hrev := flow_rev_eq_zero_of_pos_cap hno f hpos
  have heq := hres u w
  have hle : f u w ≤ entry cap u w := f.le_cap u w
  omega

/-- Backward residual capacity on an arc with zero forward capacity equals `f w u`. -/
theorem entry_res_of_zero_cap {cap cost res : List (List ℕ)}
    {s t : Fin cap.length} {val : ℤ}
    (f : (costNetwork cap cost s t val).Flow)
    (hres : ∀ u w : Fin cap.length, entry res u w + f u w = entry cap u w + f w u)
    {u w : Fin cap.length} (hzero : entry cap u w = 0) :
    entry res u w = f w u := by
  have hle : f u w ≤ entry cap u w := f.le_cap u w
  have heq := hres u w
  omega

/-- Residual costs are antisymmetric on positive-capacity residual arcs. -/
theorem resCost_neg_of_pos_res {cap cost res : List (List ℕ)}
    {s t : Fin cap.length} {val : ℤ} (hno : NoAntiparallel cap)
    (f : (costNetwork cap cost s t val).Flow)
    (hres : ∀ u w : Fin cap.length, entry res u w + f u w = entry cap u w + f w u)
    {u w : Fin cap.length} (hpos : 0 < entry res u w) :
    resCost cap cost w u = -resCost cap cost u w := by
  unfold resCost
  by_cases hcap : 0 < entry cap u w
  · have hzero : entry cap w u = 0 := by rcases hno u w with h | h <;> omega
    simp [hcap, hzero]
  · have hzero : entry cap u w = 0 := by omega
    have hrev : entry res u w = f w u := entry_res_of_zero_cap f hres hzero
    have hle : f w u ≤ entry cap w u := f.le_cap w u
    have hcap_wu : 0 < entry cap w u := by omega
    simp [hzero, hcap_wu]

/-- Complementary slackness for `f` on `costNetwork cap cost s t val` is equivalent to the
potential inequality `π w ≤ π u + resCost cap cost u w` on every positive-capacity residual arc
`(u, w)`. -/
theorem compSlackness_iff_res {cap cost res : List (List ℕ)}
    {s t : Fin cap.length} {val : ℤ} (hno : NoAntiparallel cap)
    (f : (costNetwork cap cost s t val).Flow)
    (hres : ∀ u w : Fin cap.length, entry res u w + f u w = entry cap u w + f w u)
    (π : Fin cap.length → ℤ) :
    (costNetwork cap cost s t val).CompSlackness f π ↔
      ∀ u w : Fin cap.length, 0 < entry res u w → π w ≤ π u + resCost cap cost u w := by
  constructor
  · rintro ⟨hfwd, hbwd⟩ u w hpos
    unfold resCost
    by_cases hcap : 0 < entry cap u w
    · simp only [hcap, ↓reduceIte]
      have hres_eq := entry_res_of_pos_cap hno f hres hcap
      have h := hfwd u w (by dsimp only [costNetwork, CostNetwork.ofNetwork, network]; omega)
      dsimp only [costNetwork, CostNetwork.ofNetwork] at h
      omega
    · have hzero : entry cap u w = 0 := by omega
      simp only [hcap, ↓reduceIte]
      have hres_eq := entry_res_of_zero_cap f hres hzero
      have h := hbwd w u (by omega)
      dsimp only [costNetwork, CostNetwork.ofNetwork] at h
      omega
  · intro hpot
    refine ⟨fun u w hlt => ?_, fun u w hpos_f => ?_⟩
    · dsimp only [costNetwork, CostNetwork.ofNetwork, network] at hlt ⊢
      have hcap : 0 < entry cap u w := by omega
      have hres_eq := entry_res_of_pos_cap hno f hres hcap
      have h := hpot u w (by omega)
      unfold resCost at h
      simp only [hcap, ↓reduceIte] at h
      omega
    · dsimp only [costNetwork, CostNetwork.ofNetwork]
      have hle : f u w ≤ entry cap u w := f.le_cap u w
      have hcap : 0 < entry cap u w := by omega
      have hzero : entry cap w u = 0 := by rcases hno u w with h | h <;> omega
      have hres_eq := entry_res_of_zero_cap f hres hzero
      have h := hpot w u (by omega)
      unfold resCost at h
      have hnot : ¬ (0 < entry cap w u) := by omega
      simp only [hnot, ↓reduceIte] at h
      omega

/-- The residual matrix of a minimum-cost flow has no negative cycles. -/
theorem hasNoNegCycle_of_isMinCost {cap cost res : List (List ℕ)}
    {s t : Fin cap.length} {val : ℤ} (hno : NoAntiparallel cap)
    (hres_len : res.length = cap.length)
    (f : (costNetwork cap cost s t val).Flow) (hf : f.IsMinCost)
    (hres : ∀ u w : Fin cap.length, entry res u w + f u w = entry cap u w + f w u) :
    HasNoNegCycle cap cost res := by
  obtain ⟨π, hcs⟩ := (CostNetwork.isMinCost_iff_exists_compSlackness f).mp hf
  have hpot := (compSlackness_iff_res hno f hres π).mp hcs
  let π' : ℕ → ℤ := fun v => if h : v < cap.length then π ⟨v, h⟩ else 0
  apply hasNoNegCycle_of_potential (π := π')
  intro u w hu hw hpos
  have hu' : u < cap.length := hres_len ▸ hu
  have hw' : w < cap.length := hres_len ▸ hw
  simp only [π', hu', hw', ↓reduceDIte]
  exact hpot ⟨u, hu'⟩ ⟨w, hw'⟩ hpos

end Papers.arxiv_2608_30945.MaxFlow

end
