/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Flow.MinCostNetwork
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Primal-dual phase lemma for minimum-cost flow

This file proves the phase invariant of the primal-dual minimum-cost flow algorithm
([AhujaMagnantiOrlin1993], Section 9.8).

Given a residual matrix `res` of a minimum-cost flow `f` of value `val`, let `d` be the
Bellman–Ford distances from `s` (`MaxFlow.distances`), `A` the admissible residual matrix
(`MaxFlow.admissible`), and `A'` the residual matrix of any maximum flow `g` on `A`. Then the
updated residual matrix `combinePhaseRes res A A'` (which is `costPhase` when `A'` is
`maxFlowResidual A s t`) is the residual matrix of a minimum-cost flow `f'` of value
`val + g.value`, and either no `s`–`t` residual walk remains or the shortest `s`–`t` residual path
cost strictly increases by at least `1`.

## Main definitions

* `MaxFlow.PhaseResult`: bundled conclusion of one primal-dual phase.

## Main results

* `MaxFlow.phase_correct`: the primal-dual phase lemma for any maximum-flow residual matrix `A'`
  of the admissible network.

## References

* [AhujaMagnantiOrlin1993] R. K. Ahuja, T. L. Magnanti, J. B. Orlin, *Network Flows: Theory,
  Algorithms, and Applications*, Prentice Hall, 1993.
-/

public section

namespace Papers.arxiv_2608_30945.MaxFlow

open Cslib.Algorithms.Lean.MaxFlow

/-- Bundled outcome of one primal-dual phase on `res` producing `res'`. -/
structure PhaseResult (cap cost res res' : List (List ℕ)) (s t : Fin cap.length) : Prop where
  /-- The updated residual matrix has the same number of rows as `cap`. -/
  length_eq : res'.length = cap.length
  /-- The updated residual matrix is square. -/
  isSquare : IsSquare res'
  /-- There exists a minimum-cost flow `f'` whose residual matrix is `res'`. -/
  exists_flow : ∃ (val' : ℤ) (f' : (costNetwork cap cost s t val').Flow),
    f'.IsMinCost ∧
      ∀ u w : Fin cap.length, entry res' u w + f' u w = entry cap u w + f' w u
  /-- If `t` was unreachable in `res`, it remains unreachable in `res'`. -/
  none_preserved :
    (distances cap cost res s).getD t none = none →
      (distances cap cost res' s).getD t none = none
  /-- If `t` had distance `dt` in `res`, then in `res'` either `t` is unreachable or its distance
  is at least `dt + 1`. -/
  dist_progress :
    ∀ dt : ℤ, (distances cap cost res s).getD t none = some dt →
      (distances cap cost res' s).getD t none = none ∨
        ∃ dt' : ℤ, (distances cap cost res' s).getD t none = some dt' ∧ dt + 1 ≤ dt'

/-! ### Combining `f` with an admissible flow `g` -/

private theorem netOut_sink_eq_neg_value {V : Type*} [Fintype V]
    {N : Network V} (g : N.Flow) (hst : N.s ≠ N.t) :
    g.netOut N.t = -g.value := by
  classical
  have htot : ∑ x : V, g.netOut x = 0 := by
    simp only [Network.Flow.netOut, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr Finset.sum_comm
  have hsum : ∑ x : V, g.netOut x = g.netOut N.s + g.netOut N.t :=
    Fintype.sum_eq_add N.s N.t hst fun x hx => g.netOut_eq_zero hx.left hx.right
  have hval : g.netOut N.s = g.value := rfl
  omega

/-- Raw combined arc flow obtained by adding `g` to `f` on positive-capacity arcs. -/
private def combinedFlowFun {cap cost A : List (List ℕ)} {s t : Fin cap.length} {val : ℤ}
    (hA_len : A.length = cap.length)
    (f : (costNetwork cap cost s t val).Flow)
    (g : (network A (s.cast hA_len.symm) (t.cast hA_len.symm)).Flow)
    (u w : Fin cap.length) : ℕ :=
  if 0 < entry cap u w then
    f u w + g (u.cast hA_len.symm) (w.cast hA_len.symm) -
      g (w.cast hA_len.symm) (u.cast hA_len.symm)
  else 0

/-- Net flow difference of `combinedFlowFun` equals the sum of those of `f` and `g`. -/
private theorem combinedFlowFun_sub_eq {cap cost res A : List (List ℕ)}
    {s t : Fin cap.length} {val : ℤ}
    (hno : NoAntiparallel cap) (hres_len : res.length = cap.length) (hres_sq : IsSquare res)
    (f : (costNetwork cap cost s t val).Flow)
    (hres : ∀ u w : Fin cap.length, entry res u w + f u w = entry cap u w + f w u)
    (hA_eq : A = admissible cap cost res (distances cap cost res s))
    (hA_len : A.length = cap.length)
    (g : (network A (s.cast hA_len.symm) (t.cast hA_len.symm)).Flow) (u w : Fin cap.length) :
    (combinedFlowFun hA_len f g u w : ℤ) - (combinedFlowFun hA_len f g w u : ℤ) =
      ((f u w : ℤ) - (f w u : ℤ)) +
        ((g (u.cast hA_len.symm) (w.cast hA_len.symm) : ℤ) -
          (g (w.cast hA_len.symm) (u.cast hA_len.symm) : ℤ)) := by
  have hu_r : u.val < res.length := by rw [hres_len]; exact u.isLt
  have hw_r : w.val < res.length := by rw [hres_len]; exact w.isLt
  have hAle_uw : entry A u w ≤ entry res u w := by
    rw [hA_eq]
    exact entry_admissible_le hres_sq _ hu_r hw_r
  have hAle_wu : entry A w u ≤ entry res w u := by
    rw [hA_eq]
    exact entry_admissible_le hres_sq _ hw_r hu_r
  have hg_uw : g (u.cast hA_len.symm) (w.cast hA_len.symm) ≤ entry A u w :=
    g.le_cap (u.cast hA_len.symm) (w.cast hA_len.symm)
  have hg_wu : g (w.cast hA_len.symm) (u.cast hA_len.symm) ≤ entry A w u :=
    g.le_cap (w.cast hA_len.symm) (u.cast hA_len.symm)
  unfold combinedFlowFun
  by_cases huw : 0 < entry cap u w
  · have hwu_zero : entry cap w u = 0 := by rcases hno u w with h | h <;> omega
    have hnot_wu : ¬ (0 < entry cap w u) := by omega
    have hf_wu : f w u = 0 := flow_rev_eq_zero_of_pos_cap hno f huw
    have hres_wu : entry res w u = f u w := entry_res_of_zero_cap f hres hwu_zero
    simp only [huw, hnot_wu, ↓reduceIte, Nat.cast_zero, sub_zero, hf_wu]
    omega
  · by_cases hwu : 0 < entry cap w u
    · have huw_zero : entry cap u w = 0 := by omega
      have hf_uw : f u w = 0 := flow_rev_eq_zero_of_pos_cap hno f hwu
      have hres_uw : entry res u w = f w u := entry_res_of_zero_cap f hres huw_zero
      simp only [huw, hwu, ↓reduceIte, Nat.cast_zero, zero_sub, hf_uw]
      omega
    · have huw_zero : entry cap u w = 0 := by omega
      have hwu_zero : entry cap w u = 0 := by omega
      have hf_uw : f u w ≤ entry cap u w := f.le_cap u w
      have hf_wu : f w u ≤ entry cap w u := f.le_cap w u
      have hres_uw := entry_res_of_zero_cap f hres huw_zero
      have hres_wu := entry_res_of_zero_cap f hres hwu_zero
      simp only [huw, hwu, ↓reduceIte, Nat.cast_zero, sub_self]
      omega

/-- Combined flow `f'` of value `val + g.value` on `costNetwork cap cost s t (val + g.value)`. -/
private def combinedFlow {cap cost res A : List (List ℕ)}
    {s t : Fin cap.length} {val : ℤ}
    (hno : NoAntiparallel cap) (hst : s ≠ t)
    (hres_len : res.length = cap.length) (hres_sq : IsSquare res)
    (f : (costNetwork cap cost s t val).Flow)
    (hres : ∀ u w : Fin cap.length, entry res u w + f u w = entry cap u w + f w u)
    (hA_eq : A = admissible cap cost res (distances cap cost res s))
    (hA_len : A.length = cap.length)
    (g : (network A (s.cast hA_len.symm) (t.cast hA_len.symm)).Flow) :
    (costNetwork cap cost s t (val + g.value)).Flow where
  toFun := combinedFlowFun hA_len f g
  le_cap u w := by
    dsimp only [costNetwork, CostNetwork.ofNetwork, network, combinedFlowFun]
    split_ifs with hcap
    · have hg_le : g (u.cast hA_len.symm) (w.cast hA_len.symm) ≤ entry A u w :=
        g.le_cap (u.cast hA_len.symm) (w.cast hA_len.symm)
      have hA_le : entry A u w ≤ entry res u w := by
        rw [hA_eq]
        exact entry_admissible_le hres_sq _ (by rw [hres_len]; exact u.isLt)
          (by rw [hres_len]; exact w.isLt)
      have hres_eq := entry_res_of_pos_cap hno f hres hcap
      have hle_f : f u w ≤ entry cap u w := f.le_cap u w
      omega
    · exact Nat.zero_le _
  balance_eq v := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun w _ =>
        combinedFlowFun_sub_eq hno hres_len hres_sq f hres hA_eq hA_len g v w,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, f.balance_eq v]
    have hg_sum :
        (∑ w : Fin cap.length,
          ((g (v.cast hA_len.symm) (w.cast hA_len.symm) : ℤ) -
            (g (w.cast hA_len.symm) (v.cast hA_len.symm) : ℤ))) =
        g.netOut (v.cast hA_len.symm) := by
      rw [g.netOut_eq_sum_sub (v.cast hA_len.symm)]
      exact Equiv.sum_comp (finCongr hA_len.symm) fun w =>
        (g (v.cast hA_len.symm) w : ℤ) - (g w (v.cast hA_len.symm) : ℤ)
    rw [hg_sum]
    have hst' : s.cast hA_len.symm ≠ t.cast hA_len.symm := fun h =>
      hst (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h))
    by_cases hvs : v = s
    · subst hvs
      have hval : g.netOut (v.cast hA_len.symm) = g.value := rfl
      rw [hval]
      simp [costNetwork, CostNetwork.ofNetwork, network, hst]
    · by_cases hvt : v = t
      · subst hvt
        have hsink : g.netOut (v.cast hA_len.symm) = -g.value := netOut_sink_eq_neg_value g hst'
        rw [hsink]
        simp only [costNetwork, CostNetwork.ofNetwork, network, hvs, ↓reduceIte, zero_sub]
        ring
      · have hvs' : v.cast hA_len.symm ≠ s.cast hA_len.symm := fun h =>
          hvs (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h))
        have hvt' : v.cast hA_len.symm ≠ t.cast hA_len.symm := fun h =>
          hvt (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h))
        rw [g.netOut_eq_zero hvs' hvt']
        simp [costNetwork, CostNetwork.ofNetwork, network, hvs, hvt]

private theorem combinedFlow_residual_eq {cap cost res A A' : List (List ℕ)}
    {s t : Fin cap.length} {val : ℤ}
    (hno : NoAntiparallel cap) (hst : s ≠ t)
    (hres_len : res.length = cap.length) (hres_sq : IsSquare res)
    (f : (costNetwork cap cost s t val).Flow)
    (hres : ∀ u w : Fin cap.length, entry res u w + f u w = entry cap u w + f w u)
    (hA_eq : A = admissible cap cost res (distances cap cost res s))
    (hA_len : A.length = cap.length)
    (hA'_len : A'.length = A.length) (hA'_sq : IsSquare A')
    (g : (network A (s.cast hA_len.symm) (t.cast hA_len.symm)).Flow)
    (hA' : ∀ u w : Fin A.length, entry A' u w + g u w = entry A u w + g w u)
    (u w : Fin cap.length) :
    let f' := combinedFlow hno hst hres_len hres_sq f hres hA_eq hA_len g
    entry (combinePhaseRes res A A') u w + f' u w = entry cap u w + f' w u := by
  intro f'
  have hA_sq : IsSquare A := hA_eq ▸ isSquare_admissible hres_sq _
  have hA_rlen : A.length = res.length := hA_len.trans hres_len.symm
  have hA'_rlen : A'.length = res.length := hA'_len.trans hA_rlen
  have hu_r : u.val < res.length := by rw [hres_len]; exact u.isLt
  have hw_r : w.val < res.length := by rw [hres_len]; exact w.isLt
  have hent := entry_combinePhaseRes hres_sq hA_sq hA'_sq hA_rlen hA'_rlen hu_r hw_r
  have hAle_uw : entry A u w ≤ entry res u w := by
    rw [hA_eq]
    exact entry_admissible_le hres_sq _ hu_r hw_r
  have hA'_uw : entry A' u w + g (u.cast hA_len.symm) (w.cast hA_len.symm) =
      entry A u w + g (w.cast hA_len.symm) (u.cast hA_len.symm) := by
    simpa only [Fin.val_cast] using hA' (u.cast hA_len.symm) (w.cast hA_len.symm)
  have hres_uw := hres u w
  have hdiff := combinedFlowFun_sub_eq hno hres_len hres_sq f hres hA_eq hA_len g u w
  have hf'_uw : f' u w = combinedFlowFun hA_len f g u w := rfl
  have hf'_wu : f' w u = combinedFlowFun hA_len f g w u := rfl
  omega

/-! ### Optimality and shortest-path progress after a phase -/

/-- No arc of `combinePhaseRes res A A'` crosses from a vertex reached by `d` to an unreached
vertex. -/
private theorem not_pos_res'_some_none {cap cost res A A' : List (List ℕ)}
    {s t : Fin cap.length}
    (hres_len : res.length = cap.length) (hres_sq : IsSquare res)
    (hnc : HasNoNegCycle cap cost res)
    (hA_eq : A = admissible cap cost res (distances cap cost res s))
    (hA_len : A.length = cap.length)
    (hA'_len : A'.length = A.length) (hA'_sq : IsSquare A')
    (g : (network A (s.cast hA_len.symm) (t.cast hA_len.symm)).Flow)
    (hA' : ∀ u w : Fin A.length, entry A' u w + g u w = entry A u w + g w u)
    {u w : Fin cap.length} {du : ℤ}
    (hu : (distances cap cost res s).getD u none = some du)
    (hw : (distances cap cost res s).getD w none = none) :
    entry (combinePhaseRes res A A') u w = 0 := by
  have hA_sq : IsSquare A := hA_eq ▸ isSquare_admissible hres_sq _
  have hA_rlen : A.length = res.length := hA_len.trans hres_len.symm
  have hA'_rlen : A'.length = res.length := hA'_len.trans hA_rlen
  have hu_r : u.val < res.length := by rw [hres_len]; exact u.isLt
  have hw_r : w.val < res.length := by rw [hres_len]; exact w.isLt
  rw [entry_combinePhaseRes hres_sq hA_sq hA'_sq hA_rlen hA'_rlen hu_r hw_r]
  have hA_uw : entry A u w = 0 := by
    rw [hA_eq, entry_admissible hres_sq _ hu_r hw_r, hu, hw]
  have hA_wu : entry A w u = 0 := by
    rw [hA_eq, entry_admissible hres_sq _ hw_r hu_r, hw]
  have hg_wu : g (w.cast hA_len.symm) (u.cast hA_len.symm) = 0 := by
    have hle : g (w.cast hA_len.symm) (u.cast hA_len.symm) ≤ entry A w u :=
      g.le_cap (w.cast hA_len.symm) (u.cast hA_len.symm)
    omega
  have hA'_uw : entry A' u w = 0 := by
    have heq : entry A' u w + g (u.cast hA_len.symm) (w.cast hA_len.symm) =
        entry A u w + g (w.cast hA_len.symm) (u.cast hA_len.symm) := by
      simpa only [Fin.val_cast] using hA' (u.cast hA_len.symm) (w.cast hA_len.symm)
    omega
  have hres_uw : entry res u w = 0 := by
    by_contra hne
    obtain ⟨dw, hdw, _⟩ := distances_triangle hnc hu hw_r (by omega)
    rw [hw] at hdw; cases hdw
  omega

/-- Potential inequality between two reached vertices on a positive residual arc of `res'`. -/
private theorem dist_triangle_res' {cap cost res A A' : List (List ℕ)}
    {s t : Fin cap.length} {val : ℤ}
    (hno : NoAntiparallel cap) (hres_len : res.length = cap.length) (hres_sq : IsSquare res)
    (f : (costNetwork cap cost s t val).Flow)
    (hres : ∀ u w : Fin cap.length, entry res u w + f u w = entry cap u w + f w u)
    (hnc : HasNoNegCycle cap cost res)
    (hA_eq : A = admissible cap cost res (distances cap cost res s))
    (hA_len : A.length = cap.length)
    (hA'_len : A'.length = A.length) (hA'_sq : IsSquare A')
    (g : (network A (s.cast hA_len.symm) (t.cast hA_len.symm)).Flow)
    (hA' : ∀ u w : Fin A.length, entry A' u w + g u w = entry A u w + g w u)
    {u w : Fin cap.length} {du dw : ℤ}
    (hu : (distances cap cost res s).getD u none = some du)
    (hw : (distances cap cost res s).getD w none = some dw)
    (hpos : 0 < entry (combinePhaseRes res A A') u w) :
    dw ≤ du + resCost cap cost u w := by
  have hA_sq : IsSquare A := hA_eq ▸ isSquare_admissible hres_sq _
  have hA_rlen : A.length = res.length := hA_len.trans hres_len.symm
  have hA'_rlen : A'.length = res.length := hA'_len.trans hA_rlen
  have hu_r : u.val < res.length := by rw [hres_len]; exact u.isLt
  have hw_r : w.val < res.length := by rw [hres_len]; exact w.isLt
  have hent := entry_combinePhaseRes hres_sq hA_sq hA'_sq hA_rlen hA'_rlen hu_r hw_r
  by_cases hres_pos : 0 < entry res u w
  · obtain ⟨dw', hdw', hle⟩ := distances_triangle hnc hu hw_r hres_pos
    have : dw' = dw := Option.some.inj (hdw'.symm.trans hw)
    omega
  · have hA_uw : entry A u w ≤ entry res u w := by
      rw [hA_eq]
      exact entry_admissible_le hres_sq _ hu_r hw_r
    have hA'_eq : entry A' u w + g (u.cast hA_len.symm) (w.cast hA_len.symm) =
        entry A u w + g (w.cast hA_len.symm) (u.cast hA_len.symm) := by
      simpa only [Fin.val_cast] using hA' (u.cast hA_len.symm) (w.cast hA_len.symm)
    have hg_wu_le : g (w.cast hA_len.symm) (u.cast hA_len.symm) ≤ entry A w u :=
      g.le_cap (w.cast hA_len.symm) (u.cast hA_len.symm)
    have hA_wu_eq : entry A w u =
        if du = dw + resCost cap cost w u then entry res w u else 0 := by
      rw [hA_eq, entry_admissible hres_sq _ hw_r hu_r, hw, hu]
    have htight : du = dw + resCost cap cost w u := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hA_wu_eq
      omega
    have hres_wu_pos : 0 < entry res w u := by
      simp only [htight, ↓reduceIte] at hA_wu_eq
      omega
    have hneg := resCost_neg_of_pos_res hno f hres hres_wu_pos
    omega

/-- Upper bound for shifting unreached potentials above all reached distances. -/
private theorem abs_bound_le_shift {cap cost : List (List ℕ)} (d : List (Option ℤ))
    (π : Fin cap.length → ℤ) {u w : Fin cap.length} {dw : ℤ} (hw : d.getD w none = some dw) :
    dw - π u - resCost cap cost u w ≤
      (∑ x : Fin cap.length, |(d.getD x none).getD 0|) +
      (∑ x : Fin cap.length, |π x|) +
      (∑ x : Fin cap.length, ∑ y : Fin cap.length, |resCost cap cost x y|) := by
  have h1 : |dw| ≤ ∑ x : Fin cap.length, |(d.getD x none).getD 0| := by
    have hle := Finset.single_le_sum (f := fun x : Fin cap.length => |(d.getD x none).getD 0|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ w)
    rw [hw] at hle
    exact hle
  have h2 : |π u| ≤ ∑ x : Fin cap.length, |π x| :=
    Finset.single_le_sum (f := fun x : Fin cap.length => |π x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ u)
  have h3 : |resCost cap cost u w| ≤
      ∑ x : Fin cap.length, ∑ y : Fin cap.length, |resCost cap cost x y| :=
    le_trans
      (Finset.single_le_sum (f := fun y : Fin cap.length => |resCost cap cost u y|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ w))
      (Finset.single_le_sum
        (f := fun x : Fin cap.length => ∑ y : Fin cap.length, |resCost cap cost x y|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u))
  have habs1 : dw ≤ |dw| := le_abs_self dw
  have habs2 : -π u ≤ |π u| := neg_le_abs (π u)
  have habs3 : -resCost cap cost u w ≤ |resCost cap cost u w| := neg_le_abs _
  omega

/-- Outgoing residual entries from a vertex `u` unreached by `distances` are unchanged by a
phase. -/
private theorem entry_combinePhaseRes_of_none {cap cost res A A' : List (List ℕ)}
    {s t : Fin cap.length}
    (hres_len : res.length = cap.length) (hres_sq : IsSquare res)
    (hA_eq : A = admissible cap cost res (distances cap cost res s))
    (hA_len : A.length = cap.length) (hA'_len : A'.length = A.length) (hA'_sq : IsSquare A')
    (g : (network A (s.cast hA_len.symm) (t.cast hA_len.symm)).Flow)
    (hA' : ∀ u w : Fin A.length, entry A' u w + g u w = entry A u w + g w u)
    {u w : Fin cap.length} (hu : (distances cap cost res s).getD u none = none) :
    entry (combinePhaseRes res A A') u w = entry res u w := by
  have hA_sq : IsSquare A := hA_eq ▸ isSquare_admissible hres_sq _
  have hA_rlen : A.length = res.length := hA_len.trans hres_len.symm
  have hA'_rlen : A'.length = res.length := hA'_len.trans hA_rlen
  have hu_r : u.val < res.length := hres_len.symm ▸ u.isLt
  have hw_r : w.val < res.length := hres_len.symm ▸ w.isLt
  have hent := entry_combinePhaseRes hres_sq hA_sq hA'_sq hA_rlen hA'_rlen hu_r hw_r
  have hA_uw : entry A u w = 0 := by rw [hA_eq, entry_admissible hres_sq _ hu_r hw_r, hu]
  have hA_wu : entry A w u = 0 := by
    rw [hA_eq, entry_admissible hres_sq _ hw_r hu_r, hu]
    cases (distances cap cost res s).getD w none <;> rfl
  have hg_wu : g (w.cast hA_len.symm) (u.cast hA_len.symm) ≤ entry A w u :=
    g.le_cap (w.cast hA_len.symm) (u.cast hA_len.symm)
  have hA'_eq : entry A' u w + g (u.cast hA_len.symm) (w.cast hA_len.symm) =
      entry A u w + g (w.cast hA_len.symm) (u.cast hA_len.symm) := by
    simpa only [Fin.val_cast] using hA' (u.cast hA_len.symm) (w.cast hA_len.symm)
  omega

/-- Construct the extended complementary-slackness potential `π'` on `res'` from `distances` on
reached vertices and a shifted potential `π + K` on unreached vertices. -/
private theorem exists_potential_after_phase {cap cost res A A' : List (List ℕ)}
    {s t : Fin cap.length} {val : ℤ}
    (hno : NoAntiparallel cap) (hres_len : res.length = cap.length) (hres_sq : IsSquare res)
    (f : (costNetwork cap cost s t val).Flow) (hf_min : f.IsMinCost)
    (hres : ∀ u w : Fin cap.length, entry res u w + f u w = entry cap u w + f w u)
    (hA_eq : A = admissible cap cost res (distances cap cost res s))
    (hA_len : A.length = cap.length)
    (hA'_len : A'.length = A.length) (hA'_sq : IsSquare A')
    (g : (network A (s.cast hA_len.symm) (t.cast hA_len.symm)).Flow)
    (hA' : ∀ u w : Fin A.length, entry A' u w + g u w = entry A u w + g w u) :
    ∃ π' : Fin cap.length → ℤ,
      (∀ v : Fin cap.length, ∀ dv : ℤ,
        (distances cap cost res s).getD v none = some dv → π' v = dv) ∧
      (∀ u w : Fin cap.length, 0 < entry (combinePhaseRes res A A') u w →
        π' w ≤ π' u + resCost cap cost u w) := by
  have hnc := hasNoNegCycle_of_isMinCost hno hres_len f hf_min hres
  obtain ⟨π, hcs⟩ := (CostNetwork.isMinCost_iff_exists_compSlackness f).mp hf_min
  have hpot := (compSlackness_iff_res hno f hres π).mp hcs
  let d := distances cap cost res s
  let K : ℤ :=
    (∑ x : Fin cap.length, |(d.getD x none).getD 0|) +
    (∑ x : Fin cap.length, |π x|) +
    (∑ x : Fin cap.length, ∑ y : Fin cap.length, |resCost cap cost x y|)
  let π' : Fin cap.length → ℤ := fun v =>
    match d.getD v none with
    | some dv => dv
    | none => π v + K
  refine ⟨π', fun v dv hdv => by simp only [π', d, hdv], fun u w hpos => ?_⟩
  cases hu : d.getD u none with
  | some du =>
    cases hw : d.getD w none with
    | none =>
      have hzero := not_pos_res'_some_none hres_len hres_sq hnc hA_eq hA_len hA'_len hA'_sq
        g hA' hu hw; omega
    | some dw =>
      simp only [π', hu, hw]
      exact dist_triangle_res' hno hres_len hres_sq f hres hnc hA_eq hA_len hA'_len hA'_sq
        g hA' hu hw hpos
  | none =>
    have hent := entry_combinePhaseRes_of_none hres_len hres_sq hA_eq hA_len hA'_len hA'_sq
      g hA' (w := w) hu
    cases hw : d.getD w none with
    | none => simp only [π', hu, hw]; have h := hpot u w (by omega); omega
    | some dw =>
      simp only [π', hu, hw]
      have hbd := abs_bound_le_shift (cost := cost) d π (u := u) hw; dsimp only [K]; omega

/-- Every vertex on a residual walk from `s` in `res'` was already reached from `s` in `res`. -/
private theorem isSome_of_mem_resWalk_res' {cap cost res A A' : List (List ℕ)}
    {s t : Fin cap.length}
    (hres_len : res.length = cap.length) (hres_sq : IsSquare res)
    (hnc : HasNoNegCycle cap cost res)
    (hA_eq : A = admissible cap cost res (distances cap cost res s))
    (hA_len : A.length = cap.length)
    (hA'_len : A'.length = A.length) (hA'_sq : IsSquare A')
    (g : (network A (s.cast hA_len.symm) (t.cast hA_len.symm)).Flow)
    (hA' : ∀ u w : Fin A.length, entry A' u w + g u w = entry A u w + g w u)
    {v : ℕ} {p : List ℕ} (hp : IsResWalk (combinePhaseRes res A A') s v p) :
    ∀ x ∈ p, ∃ dx : ℤ, (distances cap cost res s).getD x none = some dx := by
  have hA_rlen : A.length = res.length := hA_len.trans hres_len.symm
  have hA'_rlen : A'.length = res.length := hA'_len.trans hA_rlen
  have hC_len : (combinePhaseRes res A A').length = cap.length :=
    (length_combinePhaseRes hA_rlen hA'_rlen).trans hres_len
  induction hn : p.length using Nat.strong_induction_on generalizing v p with
  | _ n ih =>
    by_cases hlen : p.length ≤ 1
    · obtain ⟨rfl, rfl⟩ := hp.eq_singleton_of_length_le_one hlen
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨0, distances_self hnc (hres_len.symm ▸ s.isLt)⟩
    · obtain ⟨q, u, rfl, hq, harc, hqlen⟩ := hp.split_snoc (by omega)
      have hq_reach := ih q.length (by omega) hq rfl
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hq_reach x hx
      · obtain ⟨du, hdu⟩ := hq_reach u (List.mem_of_getLast? hq.last_eq)
        have hu_lt : u < cap.length := hC_len ▸ hq.lt_length u (List.mem_of_getLast? hq.last_eq)
        have hx_lt : x < cap.length := hC_len ▸ hp.lt_length x (List.mem_of_getLast? hp.last_eq)
        cases hdx : (distances cap cost res s).getD x none with
        | some dx => exact ⟨dx, rfl⟩
        | none =>
          have hzero := not_pos_res'_some_none hres_len hres_sq hnc hA_eq hA_len hA'_len hA'_sq
            g hA' (u := ⟨u, hu_lt⟩) (w := ⟨x, hx_lt⟩) hdu hdx
          dsimp only at hzero
          omega

/-- Nonnegative reduced-cost telescoping bound along a walk `p`. -/
private theorem potential_le_resWalkCost_of_mem {cap cost res : List (List ℕ)} {π : ℕ → ℤ}
    {u v : ℕ} {p : List ℕ} (hp : IsResWalk res u v p)
    (hnonneg : ∀ e ∈ pathArcs p, 0 ≤ resCost cap cost e.1 e.2 + π e.1 - π e.2) :
    π v - π u ≤ resWalkCost cap cost p := by
  induction hn : p.length using Nat.strong_induction_on generalizing v p with
  | _ n ih =>
    by_cases hlen : p.length ≤ 1
    · obtain ⟨rfl, rfl⟩ := hp.eq_singleton_of_length_le_one hlen
      rw [resWalkCost_singleton, sub_self]
    · obtain ⟨q, w, rfl, hq, _, hqlen⟩ := hp.split_snoc (by omega)
      have harcs := pathArcs_append_singleton (y := v) hq.ne_nil hq.last_eq
      have hsub := ih q.length (by omega) hq
        (fun e he => hnonneg e (harcs ▸ List.mem_append_left _ he)) rfl
      have hlast := hnonneg (w, v) (harcs ▸ List.mem_append_right _ (List.mem_singleton_self _))
      dsimp only at hlast
      rw [resWalkCost_snoc cap cost hq.ne_nil hq.last_eq]
      omega

/-- Telescoping reduced-cost lower bound: if every arc on `p` has nonnegative reduced cost and at
least one arc has reduced cost at least `1`, then `π v - π u + 1 ≤ resWalkCost cap cost p`. -/
private theorem potential_add_one_le_resWalkCost {cap cost res : List (List ℕ)} {π : ℕ → ℤ}
    {u v : ℕ} {p : List ℕ} (hp : IsResWalk res u v p)
    (hnonneg : ∀ e ∈ pathArcs p, 0 ≤ resCost cap cost e.1 e.2 + π e.1 - π e.2)
    (hstrict : ∃ e ∈ pathArcs p, 1 ≤ resCost cap cost e.1 e.2 + π e.1 - π e.2) :
    π v - π u + 1 ≤ resWalkCost cap cost p := by
  induction hn : p.length using Nat.strong_induction_on generalizing v p with
  | _ n ih =>
    by_cases hlen : p.length ≤ 1
    · obtain ⟨_, rfl⟩ := hp.eq_singleton_of_length_le_one hlen
      obtain ⟨_, he, _⟩ := hstrict
      simp at he
    · obtain ⟨q, w, rfl, hq, _, hqlen⟩ := hp.split_snoc (by omega)
      have harcs := pathArcs_append_singleton (y := v) hq.ne_nil hq.last_eq
      have hq_nonneg : ∀ e ∈ pathArcs q, 0 ≤ resCost cap cost e.1 e.2 + π e.1 - π e.2 :=
        fun e he => hnonneg e (harcs ▸ List.mem_append_left _ he)
      have hlast_nonneg : 0 ≤ resCost cap cost w v + π w - π v :=
        hnonneg (w, v) (harcs ▸ List.mem_append_right _ (List.mem_singleton_self _))
      rw [resWalkCost_snoc cap cost hq.ne_nil hq.last_eq]
      obtain ⟨e, he, hge1⟩ := hstrict
      rw [harcs, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · have hsub := ih q.length (by omega) hq hq_nonneg ⟨e, he, hge1⟩ rfl
        omega
      · have hbase := potential_le_resWalkCost_of_mem hq hq_nonneg
        dsimp only at hge1
        omega

private theorem mem_pathArcs_map_val {N : ℕ} (l : List (Fin N)) (e : Fin N × Fin N)
    (he : e ∈ pathArcs l) : (e.1.val, e.2.val) ∈ pathArcs (l.map Fin.val) := by
  induction l with
  | nil => simp at he
  | cons a rest ih =>
    cases rest with
    | nil => simp at he
    | cons b rest' =>
      simp only [pathArcs_cons_cons, List.mem_cons] at he
      simp only [List.map_cons, pathArcs_cons_cons, List.mem_cons]
      rcases he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr (ih he)

/-- Lift a `ℕ` walk with vertices `< N` to a `ReflTransGen` reachability on `Fin N`. -/
private theorem reflTransGen_of_nat_walk {N : ℕ} {r : Fin N → Fin N → Prop}
    {s t : Fin N} {p : List ℕ} (hs : p.head? = some s.val) (ht : p.getLast? = some t.val)
    (hlt : ∀ x ∈ p, x < N)
    (hstep : ∀ e ∈ pathArcs p, ∀ (hu : e.1 < N) (hw : e.2 < N), r ⟨e.1, hu⟩ ⟨e.2, hw⟩) :
    Relation.ReflTransGen r s t := by
  let pFin : List (Fin N) := p.pmap (fun x hx => ⟨x, hx⟩) hlt
  have hp_map : pFin.map Fin.val = p := by simp only [pFin, List.map_pmap, List.pmap_eq_map,
    List.map_id']
  have hhead : pFin.head? = some s := by
    rw [← hp_map, List.head?_map] at hs
    cases hpFin : pFin.head? with
    | none => simp [hpFin] at hs
    | some a =>
      simp only [hpFin, Option.map_some, Option.some.injEq] at hs
      exact congrArg some (Fin.ext hs)
  have hlast : pFin.getLast? = some t := by
    rw [← hp_map, List.getLast?_map] at ht
    cases hpFin : pFin.getLast? with
    | none => simp [hpFin] at ht
    | some a =>
      simp only [hpFin, Option.map_some, Option.some.injEq] at ht
      exact congrArg some (Fin.ext ht)
  apply reflTransGen_of_pathArcs hhead hlast
  intro e he
  exact hstep (e.1.val, e.2.val) (hp_map ▸ mem_pathArcs_map_val pFin e he) e.1.isLt e.2.isLt

/-- If every arc of a residual `s`–`t` walk in `res'` is tight for `d`, then the walk is a
residual `s`–`t` walk in `A'`, contradicting maximality of `g` on `A`. -/
private theorem exists_nontight_arc_on_walk {cap cost res A A' : List (List ℕ)}
    {s t : Fin cap.length}
    (hst : s ≠ t) (hres_len : res.length = cap.length) (hres_sq : IsSquare res)
    (hA_eq : A = admissible cap cost res (distances cap cost res s))
    (hA_len : A.length = cap.length)
    (hA'_len : A'.length = A.length) (hA'_sq : IsSquare A')
    (g : (network A (s.cast hA_len.symm) (t.cast hA_len.symm)).Flow) (hg_max : g.IsMaxFlow)
    (hA' : ∀ u w : Fin A.length, entry A' u w + g u w = entry A u w + g w u)
    {p : List ℕ} (hp : IsResWalk (combinePhaseRes res A A') s t p) :
    ∃ e ∈ pathArcs p, ∀ du dw : ℤ,
      (distances cap cost res s).getD e.1 none = some du →
      (distances cap cost res s).getD e.2 none = some dw →
      dw ≠ du + resCost cap cost e.1 e.2 := by
  by_contra hall
  push Not at hall
  have hA_sq : IsSquare A := hA_eq ▸ isSquare_admissible hres_sq _
  have hA_rlen : A.length = res.length := hA_len.trans hres_len.symm
  have hA'_rlen : A'.length = res.length := hA'_len.trans hA_rlen
  have hC_len : (combinePhaseRes res A A').length = A.length :=
    (length_combinePhaseRes hA_rlen hA'_rlen).trans hA_rlen.symm
  have hfin_reach : g.ResReachable (s.cast hA_len.symm) (t.cast hA_len.symm) := by
    apply reflTransGen_of_nat_walk (s := s.cast hA_len.symm) (t := t.cast hA_len.symm)
      hp.head_eq hp.last_eq (fun x hx => hC_len ▸ hp.lt_length x hx)
    intro e he hu_A hw_A
    obtain ⟨du, dw, hdu, hdw, htight⟩ := hall e he
    have hA_eq_res : entry A e.1 e.2 = entry res e.1 e.2 := by
      rw [hA_eq, entry_admissible hres_sq _ (hA_rlen ▸ hu_A) (hA_rlen ▸ hw_A), hdu, hdw]
      simp only [htight, ↓reduceIte]
    have hC_eq : entry (combinePhaseRes res A A') e.1 e.2 = entry A' e.1 e.2 := by
      rw [entry_combinePhaseRes hres_sq hA_sq hA'_sq hA_rlen hA'_rlen
        (hA_rlen ▸ hu_A) (hA_rlen ▸ hw_A), hA_eq_res, Nat.sub_self, Nat.zero_add]
    have hpos_A' : 0 < entry A' e.1 e.2 := hC_eq ▸ hp.pos_res e he
    have hA'_eq := hA' ⟨e.1, hu_A⟩ ⟨e.2, hw_A⟩
    dsimp only at hA'_eq
    have hg_le : g ⟨e.1, hu_A⟩ ⟨e.2, hw_A⟩ ≤ entry A e.1 e.2 := g.le_cap ⟨e.1, hu_A⟩ ⟨e.2, hw_A⟩
    unfold Network.Flow.resCap
    dsimp only [network]
    omega
  have hst' : s.cast hA_len.symm ≠ t.cast hA_len.symm := fun h =>
    hst (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h))
  have hno_aug := (g.isMaxFlow_iff_not_exists_augmentingPath hst').mp hg_max
  exact hno_aug ((g.exists_augmentingPath_iff_resReachable).mpr hfin_reach)

/-- On any `s`–`t` residual walk `p` in `res'`, at least one arc has strictly positive reduced
cost with respect to `π'`. -/
private theorem exists_strict_reducedCost_arc {cap cost res A A' : List (List ℕ)}
    {s t : Fin cap.length}
    (hst : s ≠ t) (hres_len : res.length = cap.length) (hres_sq : IsSquare res)
    (hnc : HasNoNegCycle cap cost res)
    (hA_eq : A = admissible cap cost res (distances cap cost res s))
    (hA_len : A.length = cap.length) (hA'_len : A'.length = A.length) (hA'_sq : IsSquare A')
    (g : (network A (s.cast hA_len.symm) (t.cast hA_len.symm)).Flow) (hg_max : g.IsMaxFlow)
    (hA' : ∀ u w : Fin A.length, entry A' u w + g u w = entry A u w + g w u)
    {π' : Fin cap.length → ℤ}
    (hπ'_eq : ∀ v : Fin cap.length, ∀ dv : ℤ,
      (distances cap cost res s).getD v none = some dv → π' v = dv)
    {p : List ℕ} (hp : IsResWalk (combinePhaseRes res A A') s t p)
    (hnonneg : ∀ e ∈ pathArcs p,
      0 ≤ resCost cap cost e.1 e.2 + (if h : e.1 < cap.length then π' ⟨e.1, h⟩ else 0) -
        (if h : e.2 < cap.length then π' ⟨e.2, h⟩ else 0)) :
    ∃ e ∈ pathArcs p,
      1 ≤ resCost cap cost e.1 e.2 + (if h : e.1 < cap.length then π' ⟨e.1, h⟩ else 0) -
        (if h : e.2 < cap.length then π' ⟨e.2, h⟩ else 0) := by
  have hres'_len : (combinePhaseRes res A A').length = cap.length :=
    (length_combinePhaseRes (hA_len.trans hres_len.symm)
      (hA'_len.trans (hA_len.trans hres_len.symm))).trans hres_len
  obtain ⟨e, he, hnt⟩ := exists_nontight_arc_on_walk hst hres_len hres_sq hA_eq hA_len
    hA'_len hA'_sq g hg_max hA' hp
  have hreach_p := isSome_of_mem_resWalk_res' hres_len hres_sq hnc hA_eq hA_len hA'_len
    hA'_sq g hA' hp
  obtain ⟨du, hdu⟩ := hreach_p e.1 (fst_mem_of_mem_pathArcs he)
  obtain ⟨dw, hdw⟩ := hreach_p e.2 (snd_mem_of_mem_pathArcs he)
  have h1 : e.1 < cap.length := hres'_len ▸ hp.lt_length e.1 (fst_mem_of_mem_pathArcs he)
  have h2 : e.2 < cap.length := hres'_len ▸ hp.lt_length e.2 (snd_mem_of_mem_pathArcs he)
  have hne := hnt du dw hdu hdw
  have hge := hnonneg e he
  refine ⟨e, he, ?_⟩
  simp only [h1, h2, ↓reduceDIte] at hge ⊢
  have hπ1 := hπ'_eq ⟨e.1, h1⟩ du hdu
  have hπ2 := hπ'_eq ⟨e.2, h2⟩ dw hdw
  omega

/-- Distance strictly increases (or `t` becomes unreachable) after one phase. -/
private theorem dist_progress_after_phase {cap cost res A A' : List (List ℕ)}
    {s t : Fin cap.length}
    (hst : s ≠ t) (hres_len : res.length = cap.length) (hres_sq : IsSquare res)
    (hnc : HasNoNegCycle cap cost res)
    (hA_eq : A = admissible cap cost res (distances cap cost res s))
    (hA_len : A.length = cap.length)
    (hA'_len : A'.length = A.length) (hA'_sq : IsSquare A')
    (g : (network A (s.cast hA_len.symm) (t.cast hA_len.symm)).Flow) (hg_max : g.IsMaxFlow)
    (hA' : ∀ u w : Fin A.length, entry A' u w + g u w = entry A u w + g w u)
    {π' : Fin cap.length → ℤ}
    (hπ'_eq : ∀ v : Fin cap.length, ∀ dv : ℤ,
      (distances cap cost res s).getD v none = some dv → π' v = dv)
    (hπ'_pot : ∀ u w : Fin cap.length, 0 < entry (combinePhaseRes res A A') u w →
      π' w ≤ π' u + resCost cap cost u w)
    {dt : ℤ} (hdt : (distances cap cost res s).getD t none = some dt) :
    (distances cap cost (combinePhaseRes res A A') s).getD t none = none ∨
      ∃ dt' : ℤ,
        (distances cap cost (combinePhaseRes res A A') s).getD t none = some dt' ∧
          dt + 1 ≤ dt' := by
  have hres'_len : (combinePhaseRes res A A').length = cap.length :=
    (length_combinePhaseRes (hA_len.trans hres_len.symm)
      (hA'_len.trans (hA_len.trans hres_len.symm))).trans hres_len
  cases hdt' : (distances cap cost (combinePhaseRes res A A') s).getD t none with
  | none => exact Or.inl rfl
  | some dt' =>
    refine Or.inr ⟨dt', rfl, ?_⟩
    obtain ⟨p, hp, hcost⟩ := distances_sound cap cost (combinePhaseRes res A A') s t dt' hdt'
    let πNat : ℕ → ℤ := fun x => if h : x < cap.length then π' ⟨x, h⟩ else 0
    have hnonneg : ∀ e ∈ pathArcs p, 0 ≤ resCost cap cost e.1 e.2 + πNat e.1 - πNat e.2 :=
      fun e he => by
        have h1 : e.1 < cap.length := hres'_len ▸ hp.lt_length e.1 (fst_mem_of_mem_pathArcs he)
        have h2 : e.2 < cap.length := hres'_len ▸ hp.lt_length e.2 (snd_mem_of_mem_pathArcs he)
        simp only [πNat, h1, h2, ↓reduceDIte]
        have hpot := hπ'_pot ⟨e.1, h1⟩ ⟨e.2, h2⟩ (hp.pos_res e he)
        dsimp only at hpot; omega
    have hstrict := exists_strict_reducedCost_arc hst hres_len hres_sq hnc hA_eq hA_len
      hA'_len hA'_sq g hg_max hA' hπ'_eq hp hnonneg
    have hbound := potential_add_one_le_resWalkCost hp hnonneg hstrict
    have hπs : πNat s = 0 := by
      simp only [πNat, s.isLt, ↓reduceDIte]
      exact hπ'_eq s 0 (distances_self hnc (hres_len.symm ▸ s.isLt))
    have hπt : πNat t = dt := by simp only [πNat, t.isLt, ↓reduceDIte]; exact hπ'_eq t dt hdt
    omega

/-- **Primal-dual phase lemma** ([AhujaMagnantiOrlin1993], Section 9.8): if `res` is the residual
matrix of a minimum-cost flow `f` of value `val`, `A` is the admissible matrix for `distances`,
and `A'` is the residual matrix of a maximum flow `g` on `A`, then `combinePhaseRes res A A'`
is the residual matrix of a minimum-cost flow `f'` of value `val + g.value`, and either no `s`–`t`
residual walk remains or the shortest `s`–`t` residual path cost increases by at least `1`. -/
theorem phase_correct {cap cost res A' : List (List ℕ)}
    {s t : Fin cap.length} {val : ℤ}
    (hno : NoAntiparallel cap) (hst : s ≠ t)
    (hres_len : res.length = cap.length) (hres_sq : IsSquare res)
    (f : (costNetwork cap cost s t val).Flow) (hf_min : f.IsMinCost)
    (hres : ∀ u w : Fin cap.length, entry res u w + f u w = entry cap u w + f w u)
    (hA'_len : A'.length = (admissible cap cost res (distances cap cost res s)).length)
    (hA'_sq : IsSquare A')
    (g : (network (admissible cap cost res (distances cap cost res s))
      (s.cast ((length_admissible cap cost res _).trans hres_len).symm)
      (t.cast ((length_admissible cap cost res _).trans hres_len).symm)).Flow)
    (hg_max : g.IsMaxFlow)
    (hA' : ∀ u w : Fin (admissible cap cost res (distances cap cost res s)).length,
      entry A' u w + g u w =
        entry (admissible cap cost res (distances cap cost res s)) u w + g w u) :
    PhaseResult cap cost res
      (combinePhaseRes res (admissible cap cost res (distances cap cost res s)) A') s t := by
  set A := admissible cap cost res (distances cap cost res s) with hA_eq
  have hA_len : A.length = cap.length := (length_admissible cap cost res _).trans hres_len
  have hA_sq : IsSquare A := isSquare_admissible hres_sq _
  have hA_rlen : A.length = res.length := length_admissible cap cost res _
  have hA'_rlen : A'.length = res.length := hA'_len.trans hA_rlen
  have hnc := hasNoNegCycle_of_isMinCost hno hres_len f hf_min hres
  have hres'_len : (combinePhaseRes res A A').length = cap.length :=
    (length_combinePhaseRes hA_rlen hA'_rlen).trans hres_len
  have hres'_sq : IsSquare (combinePhaseRes res A A') :=
    isSquare_combinePhaseRes hres_sq hA_sq hA'_sq hA_rlen hA'_rlen
  let f' := combinedFlow hno hst hres_len hres_sq f hres hA_eq hA_len g
  have hres' : ∀ u w : Fin cap.length,
      entry (combinePhaseRes res A A') u w + f' u w = entry cap u w + f' w u :=
    combinedFlow_residual_eq hno hst hres_len hres_sq f hres hA_eq hA_len hA'_len hA'_sq g hA'
  obtain ⟨π', hπ'_eq, hπ'_pot⟩ := exists_potential_after_phase hno hres_len hres_sq f hf_min hres
    hA_eq hA_len hA'_len hA'_sq g hA'
  have hf'_min : f'.IsMinCost :=
    CostNetwork.isMinCost_of_compSlackness ((compSlackness_iff_res hno f' hres' π').mpr hπ'_pot)
  have hnc' : HasNoNegCycle cap cost (combinePhaseRes res A A') :=
    hasNoNegCycle_of_isMinCost hno hres'_len f' hf'_min hres'
  refine ⟨hres'_len, hres'_sq, ⟨val + g.value, f', hf'_min, hres'⟩, ?_, fun dt hdt =>
    dist_progress_after_phase hst hres_len hres_sq hnc hA_eq hA_len hA'_len hA'_sq g hg_max hA'
      hπ'_eq hπ'_pot hdt⟩
  intro hnone
  rw [distances_eq_none_iff hnc']
  rintro ⟨p, hp⟩
  obtain ⟨dt, hdt⟩ := isSome_of_mem_resWalk_res' hres_len hres_sq hnc hA_eq hA_len hA'_len
    hA'_sq g hA' hp t (List.mem_of_getLast? hp.last_eq)
  rw [hnone] at hdt
  cases hdt

end Papers.arxiv_2608_30945.MaxFlow

end
