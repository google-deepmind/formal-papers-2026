/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Algorithm.GLPartition
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Cycle finding and list-shift updates

Supporting results for `Algorithm.GLState.shiftAssignment` (Algorithm 3 of Section 4.1):

* `CycleSpec` and `cycleFrom_spec`: for an endomap `pred` on a nonempty duplicate-free list `ts`,
  `GLState.cycleFrom pred (pred^[ts.length] (ts.headD 0)) ts.length` produces a nonempty
  duplicate-free directed cycle inside `ts` on which `pred` acts as a bijection.
* `length_foldl_set`, `getD_set_ne`, `getD_set_self`, `getD_foldl_set_of_ne`,
  `getD_foldl_set_of_mem`: pointwise specification of updating an assignment list along a cycle
  with `List.foldl`.
-/

public section

namespace Papers.arxiv_2608_30945

section CycleFrom

/-- Specification of the cycle returned by `Algorithm.GLState.cycleFrom` for a map `pred` on a
finite terminal list `ts`. -/
structure CycleSpec (pred : ℕ → ℕ) (ts C : List ℕ) : Prop where
  /-- The cycle is nonempty. -/
  ne_nil : C ≠ []
  /-- The vertices on the cycle are pairwise distinct. -/
  nodup : C.Nodup
  /-- Every vertex on the cycle lies in `ts`. -/
  mem_ts : ∀ t ∈ C, t ∈ ts
  /-- `pred` maps the cycle into itself. -/
  pred_mem : ∀ t ∈ C, pred t ∈ C
  /-- `pred` is surjective on the cycle. -/
  pred_surj : ∀ t ∈ C, ∃ t' ∈ C, pred t' = t
  /-- `pred` is injective on the cycle. -/
  pred_inj : ∀ t₁ ∈ C, ∀ t₂ ∈ C, pred t₁ = pred t₂ → t₁ = t₂

/-- Iterating an endomap `pred` closed on `ts` keeps every orbit element in `ts`. -/
private theorem iterate_mem_of_closed {pred : ℕ → ℕ} {ts : List ℕ}
    (hclosed : ∀ t ∈ ts, pred t ∈ ts) {t₀ : ℕ} (ht₀ : t₀ ∈ ts) :
    ∀ m : ℕ, pred^[m] t₀ ∈ ts
  | 0 => ht₀
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact hclosed _ (iterate_mem_of_closed hclosed ht₀ m)

/-- By the pigeonhole principle, `x = pred^[|ts|] (ts.headD 0)` lies on a cycle of length at most
`|ts|`. -/
private theorem exists_return_lt_length {pred : ℕ → ℕ} {ts : List ℕ}
    (hnd : ts.Nodup) (hne : ts ≠ []) (hclosed : ∀ t ∈ ts, pred t ∈ ts) :
    let k := ts.length
    let x := pred^[k] (ts.headD 0)
    ∃ j < k, pred^[j + 1] x = x := by
  intro k x
  have ht₀ : ts.headD 0 ∈ ts := by
    obtain ⟨a, rest, heq⟩ := List.exists_cons_of_ne_nil hne
    rw [heq]; exact List.mem_cons_self
  let f : Fin (k + 1) → {t // t ∈ ts.toFinset} := fun i =>
    ⟨pred^[i.1] (ts.headD 0), List.mem_toFinset.mpr (iterate_mem_of_closed hclosed ht₀ i.1)⟩
  have hlt : Fintype.card {t // t ∈ ts.toFinset} < Fintype.card (Fin (k + 1)) := by
    rw [Fintype.card_coe, List.toFinset_card_of_nodup hnd, Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hval : pred^[i.1] (ts.headD 0) = pred^[j.1] (ts.headD 0) := congrArg Subtype.val heq
  have hne_nat : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  suffices h : ∀ a b : ℕ, a < b → b ≤ k → pred^[a] (ts.headD 0) = pred^[b] (ts.headD 0) →
      ∃ r < k, pred^[r + 1] x = x by
    rcases Nat.lt_or_gt_of_ne hne_nat with hlt' | hgt'
    · exact h i.1 j.1 hlt' (Nat.le_of_lt_succ j.2) hval
    · exact h j.1 i.1 hgt' (Nat.le_of_lt_succ i.2) hval.symm
  intro a b hab hbk hEq
  refine ⟨b - a - 1, by omega, ?_⟩
  have h1 : b - a - 1 + 1 = b - a := by omega
  have h2 : k = (k - a) + a := by omega
  have h3 : b - a + k = (k - a) + b := by omega
  dsimp only [x]
  rw [h1, ← Function.iterate_add_apply, h3, Function.iterate_add_apply, ← hEq,
    ← Function.iterate_add_apply, ← h2]

/-- Extracts the minimal positive return period `len ≤ ts.length` of `x = pred^[k] (ts.headD 0)`
and expresses `cycleFrom` as the `len`-element orbit starting at `x`. -/
private theorem cycleFrom_params {pred : ℕ → ℕ} {ts : List ℕ}
    (hnd : ts.Nodup) (hne : ts ≠ []) (hclosed : ∀ t ∈ ts, pred t ∈ ts) :
    let k := ts.length
    let x := pred^[k] (ts.headD 0)
    ∃ len, 1 ≤ len ∧ len ≤ k ∧ pred^[len] x = x ∧
      (∀ m, 0 < m → m < len → pred^[m] x ≠ x) ∧
      Algorithm.GLState.cycleFrom pred x k = (List.range len).map fun j => pred^[j] x := by
  intro k x
  obtain ⟨j₁, hj₁_lt, hj₁_eq⟩ := exists_return_lt_length hnd hne hclosed
  have hsome : ((List.range k).find? fun j => decide (pred^[j + 1] x = x)).isSome := by
    rw [List.find?_isSome]
    exact ⟨j₁, List.mem_range.mpr hj₁_lt, decide_eq_true hj₁_eq⟩
  obtain ⟨j₀, hj₀⟩ := Option.isSome_iff_exists.mp hsome
  have hj₀_lt : j₀ < k := List.mem_range.mp (List.mem_of_find?_eq_some hj₀)
  have hj₀_eq : pred^[j₀ + 1] x = x :=
    decide_eq_true_iff.mp (List.find?_some (p := fun j => decide (pred^[j + 1] x = x)) hj₀)
  have hj₀_min : ∀ m, 0 < m → m < j₀ + 1 → pred^[m] x ≠ x := by
    intro m hmpos hmlt hEq
    obtain ⟨_, l₁, l₂, hl, hprev⟩ := List.find?_eq_some_iff_append.mp hj₀
    have hlen_l₁ : l₁.length = j₀ := by
      have hget : (List.range k)[l₁.length]'(by
          rw [hl, List.length_append, List.length_cons]; omega) = j₀ := by
        simp only [hl, List.getElem_append_right (Nat.le_refl l₁.length), Nat.sub_self,
          List.getElem_cons_zero]
      rwa [List.getElem_range] at hget
    have hm_in_l₁ : m - 1 ∈ l₁ := by
      have hidx : m - 1 < l₁.length := by omega
      have hget : (List.range k)[m - 1]'(by rw [List.length_range]; omega) = l₁[m - 1]'hidx := by
        simp only [hl, List.getElem_append_left hidx]
      rw [List.getElem_range] at hget
      rw [hget]
      exact List.getElem_mem hidx
    have hfalse := hprev (m - 1) hm_in_l₁
    have hsub : m - 1 + 1 = m := by omega
    rw [hsub, decide_eq_true hEq] at hfalse
    exact Bool.false_ne_true hfalse
  refine ⟨j₀ + 1, by omega, by omega, hj₀_eq, hj₀_min, ?_⟩
  unfold Algorithm.GLState.cycleFrom
  simp only [hj₀, Option.map_some, Option.getD_some]

/-- An orbit of minimal positive return period `len` has no duplicate vertices. -/
private theorem nodup_orbit_of_minimal_period {pred : ℕ → ℕ} {x len : ℕ}
    (hper : pred^[len] x = x) (hmin : ∀ m, 0 < m → m < len → pred^[m] x ≠ x) :
    ((List.range len).map fun j => pred^[j] x).Nodup := by
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro a ha b hb hab
  rw [List.mem_range] at ha hb
  by_contra hne_ab
  suffices h : ∀ u v, u < v → v < len → pred^[u] x ≠ pred^[v] x by
    rcases Nat.lt_or_gt_of_ne hne_ab with hlt | hgt
    · exact h a b hlt hb hab
    · exact h b a hgt ha hab.symm
  intro u v huv hv hEq
  have hstep : pred^[len - v + u] x = x := by
    rw [Function.iterate_add_apply, hEq, ← Function.iterate_add_apply]
    have hsum : len - v + v = len := by omega
    rw [hsum, hper]
  exact hmin (len - v + u) (by omega) (by omega) hstep

/-- On a periodic orbit of period `len ≥ 1`, `pred` maps the orbit bijectively onto itself. -/
private theorem orbit_pred_bijective {pred : ℕ → ℕ} {x len : ℕ}
    (hlen1 : 1 ≤ len) (hper : pred^[len] x = x) :
    let C := (List.range len).map fun j => pred^[j] x
    (∀ t ∈ C, pred t ∈ C) ∧
      (∀ t ∈ C, ∃ t' ∈ C, pred t' = t) ∧
      (∀ t₁ ∈ C, ∀ t₂ ∈ C, pred t₁ = pred t₂ → t₁ = t₂) := by
  intro C
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    rw [List.mem_range] at hj
    rw [← Function.iterate_succ_apply' pred j x, List.mem_map]
    by_cases hlt : j + 1 < len
    · exact ⟨j + 1, List.mem_range.mpr hlt, rfl⟩
    · have heq : j.succ = len := by omega
      exact ⟨0, List.mem_range.mpr (by omega), by rw [heq, hper]; rfl⟩
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    rw [List.mem_range] at hj
    cases j with
    | zero =>
      refine ⟨pred^[len - 1] x,
        List.mem_map.mpr ⟨len - 1, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
      rw [← Function.iterate_succ_apply' pred (len - 1) x]
      have h1 : (len - 1).succ = len := by omega
      rw [h1, hper]; rfl
    | succ m =>
      refine ⟨pred^[m] x, List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
      rw [← Function.iterate_succ_apply' pred m x]
  · intro t₁ ht₁ t₂ ht₂ hpred
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht₁
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ht₂
    have hcancel : ∀ m, pred^[len - 1] (pred (pred^[m] x)) = pred^[m] x := by
      intro m
      rw [← Function.iterate_succ_apply' pred m x, ← Function.iterate_add_apply]
      have h1 : len - 1 + (m + 1) = m + len := by omega
      rw [h1, Function.iterate_add_apply, hper]
    rw [← hcancel a, ← hcancel b, hpred]

/-- `Algorithm.GLState.cycleFrom` starting from `pred^[k] (ts.headD 0)` produces a valid directed
cycle inside `ts`. -/
theorem cycleFrom_spec {pred : ℕ → ℕ} {ts : List ℕ}
    (hnd : ts.Nodup) (hne : ts ≠ []) (hclosed : ∀ t ∈ ts, pred t ∈ ts) :
    CycleSpec pred ts
      (Algorithm.GLState.cycleFrom pred (pred^[ts.length] (ts.headD 0)) ts.length) := by
  set k := ts.length
  set x := pred^[k] (ts.headD 0)
  have ht₀ : ts.headD 0 ∈ ts := by
    obtain ⟨a, rest, heq⟩ := List.exists_cons_of_ne_nil hne
    rw [heq]; exact List.mem_cons_self
  have hx_mem : x ∈ ts := iterate_mem_of_closed hclosed ht₀ k
  obtain ⟨len, hlen1, _, hper, hmin, hC⟩ := cycleFrom_params hnd hne hclosed
  obtain ⟨hmem, hsurj, hinj⟩ := orbit_pred_bijective hlen1 hper
  rw [hC]
  refine ⟨?_, nodup_orbit_of_minimal_period hper hmin, ?_, hmem, hsurj, hinj⟩
  · intro hnil
    have hlen0 : ((List.range len).map fun j => pred^[j] x).length = 0 := by rw [hnil]; rfl
    rw [List.length_map, List.length_range] at hlen0
    omega
  · intro t ht
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact iterate_mem_of_closed hclosed hx_mem j

end CycleFrom

section FoldlUpdate

/-- `foldl` of `List.set` preserves list length. -/
theorem length_foldl_set (C : List ℕ) (label : ℕ → ℕ) (σ : List ℕ) :
    (C.foldl (fun σ t => σ.set (label t) t) σ).length = σ.length := by
  induction C generalizing σ with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, List.length_set]

/-- `List.set` at index `i` leaves every index `v ≠ i` unchanged under `getD`. -/
theorem getD_set_ne (σ : List ℕ) {i v val : ℕ} (hne : i ≠ v) :
    (σ.set i val).getD v 0 = σ.getD v 0 := by
  by_cases hv : v < σ.length
  · have hv' : v < (σ.set i val).length := by rw [List.length_set]; exact hv
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hv', List.getElem?_eq_getElem hv, Option.getD_some, Option.getD_some,
      List.getElem_set_ne hne]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [List.length_set]; exact Nat.le_of_not_lt hv),
      List.getElem?_eq_none (Nat.le_of_not_lt hv)]

/-- `List.set` at an in-bounds index `i` sets entry `i` to `val` under `getD`. -/
theorem getD_set_self (σ : List ℕ) {i val : ℕ} (hi : i < σ.length) :
    (σ.set i val).getD i 0 = val := by
  have hi' : i < (σ.set i val).length := by rw [List.length_set]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
    List.getElem_set_self]

/-- Indices outside `label '' C` are unchanged by `foldl (fun σ t => σ.set (label t) t)`. -/
theorem getD_foldl_set_of_ne (C : List ℕ) (label : ℕ → ℕ) (σ : List ℕ) {v : ℕ}
    (hne : ∀ t ∈ C, label t ≠ v) :
    (C.foldl (fun σ t => σ.set (label t) t) σ).getD v 0 = σ.getD v 0 := by
  induction C generalizing σ with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ fun t ht => hne t (List.mem_cons_of_mem a ht),
      getD_set_ne σ (hne a List.mem_cons_self)]

/-- For a duplicate-free list `C` on which `label` is injective and in-bounds, `foldl` updates
entry `label t` to `t` for every `t ∈ C`. -/
theorem getD_foldl_set_of_mem (C : List ℕ) (label : ℕ → ℕ) (σ : List ℕ)
    (hnd : C.Nodup) (hlt : ∀ t ∈ C, label t < σ.length)
    (hinj : ∀ t₁ ∈ C, ∀ t₂ ∈ C, label t₁ = label t₂ → t₁ = t₂) {t : ℕ} (ht : t ∈ C) :
    (C.foldl (fun σ t => σ.set (label t) t) σ).getD (label t) 0 = t := by
  induction C generalizing σ with
  | nil => simp only [List.not_mem_nil] at ht
  | cons a rest ih =>
    obtain ⟨ha_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ht with rfl | hrest
    · rw [getD_foldl_set_of_ne rest label _ fun b hb hEq =>
        ha_not (hinj b (List.mem_cons_of_mem t hb) t List.mem_cons_self hEq ▸ hb)]
      exact getD_set_self σ (hlt t List.mem_cons_self)
    · exact ih _ hnd_rest
        (fun b hb => by rw [List.length_set]; exact hlt b (List.mem_cons_of_mem a hb))
        (fun b₁ hb₁ b₂ hb₂ =>
          hinj b₁ (List.mem_cons_of_mem a hb₁) b₂ (List.mem_cons_of_mem a hb₂))
        hrest

end FoldlUpdate

end Papers.arxiv_2608_30945

end
