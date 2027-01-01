module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.PortClusterHoles

/-!
# Lower bounds on cluster boundaries via coordinate lines
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open Filter Topology Finset MeasureTheory Asymptotics

/-! Lower bounds on the boundary of a cluster by counting coordinate lines. -/

/-- Canonical coordinate line `(setCoord x i 0, i)` through `x` in direction `i`. -/
def lineOf {d : ℕ} (x : Site d) (i : Fin d) : Site d × Fin d :=
  (setCoord x i 0, i)

/-- Every coordinate line intersecting a finite set `K` contributes at least 2 distinct
boundary bonds to `∂K`. -/
theorem two_mul_lines_le_card_boundaryBonds {d : ℕ} (K : Finset (Site d))
    (L : Finset (Site d × Fin d))
    (hL : ∀ p ∈ L, ∃ x ∈ K, lineOf x p.2 = p) :
    2 * L.card ≤ (boundaryBonds K).card := by
  classical
  let coords (p : Site d × Fin d) : Finset ℤ :=
    (K.filter (fun x => setCoord x p.2 0 = p.1)).image (fun x => x p.2)
  have hne_of : ∀ p ∈ L, (coords p).Nonempty := by
    intro p hp
    rcases hL p hp with ⟨x, hxK, hxL⟩
    have h1 : setCoord x p.2 0 = p.1 := congrArg Prod.fst hxL
    exact ⟨x p.2, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxK, h1⟩, rfl⟩⟩
  have hp0 : ∀ p ∈ L, p.1 p.2 = 0 := by
    intro p hp
    rcases hL p hp with ⟨x, _, hxL⟩
    have h1 : setCoord x p.2 0 = p.1 := congrArg Prod.fst hxL
    rw [← h1, setCoord_self]
  let f : (Site d × Fin d) × Bool → Bond d := fun q =>
    if hq : (coords q.1).Nonempty then
      if q.2 then (setCoord q.1.1 q.1.2 ((coords q.1).max' hq), q.1.2)
      else (setCoord q.1.1 q.1.2 ((coords q.1).min' hq - 1), q.1.2)
    else (0, q.1.2)
  have hmaps : ∀ q ∈ L ×ˢ (Finset.univ : Finset Bool), f q ∈ boundaryBonds K := by
    rintro ⟨p, b⟩ hq
    have hp : p ∈ L := (Finset.mem_product.mp hq).1
    have hne := hne_of p hp
    have hbase : setCoord p.1 p.2 0 = p.1 := by
      funext j
      by_cases h : j = p.2
      · subst h; simp [setCoord, hp0 p hp]
      · simp [setCoord, h]
    cases b
    · simp only [f, hne, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      set m := (coords p).min' hne
      have hm : m ∈ coords p := Finset.min'_mem _ hne
      rcases Finset.mem_image.mp hm with ⟨x, hx, hxm⟩
      rcases Finset.mem_filter.mp hx with ⟨hxK, hx1⟩
      have hxEq : setCoord p.1 p.2 m = x := by
        funext j
        by_cases h : j = p.2
        · subst h; simp [setCoord, hxm]
        · rw [setCoord_ne _ _ h, ← hx1, setCoord_ne _ _ h]
      have hhi : bondHi (setCoord p.1 p.2 (m - 1), p.2) ∈ K := by
        simp only [bondHi, setCoord_add_unitVec, sub_add_cancel, hxEq]
        exact hxK
      have hlo : bondLo (setCoord p.1 p.2 (m - 1), p.2) ∉ K := by
        intro hmem
        simp only [bondLo] at hmem
        have hm1 : m - 1 ∈ coords p := by
          refine Finset.mem_image.mpr ⟨setCoord p.1 p.2 (m - 1),
            Finset.mem_filter.mpr ⟨hmem, by rw [setCoord_setCoord, hbase]⟩,
            by simp⟩
        have := Finset.min'_le _ _ hm1
        omega
      exact (mem_boundaryBonds_iff K _).mpr (Or.inr ⟨hlo, hhi⟩)
    · simp only [f, hne, ↓reduceDIte, ↓reduceIte]
      set m := (coords p).max' hne
      have hm : m ∈ coords p := Finset.max'_mem _ hne
      rcases Finset.mem_image.mp hm with ⟨x, hx, hxm⟩
      rcases Finset.mem_filter.mp hx with ⟨hxK, hx1⟩
      have hxEq : setCoord p.1 p.2 m = x := by
        funext j
        by_cases h : j = p.2
        · subst h; simp [setCoord, hxm]
        · rw [setCoord_ne _ _ h, ← hx1, setCoord_ne _ _ h]
      have hlo : bondLo (setCoord p.1 p.2 m, p.2) ∈ K := by
        simp only [bondLo, hxEq]
        exact hxK
      have hhi : bondHi (setCoord p.1 p.2 m, p.2) ∉ K := by
        intro hmem
        simp only [bondHi, setCoord_add_unitVec] at hmem
        have hm1 : m + 1 ∈ coords p := by
          refine Finset.mem_image.mpr ⟨setCoord p.1 p.2 (m + 1),
            Finset.mem_filter.mpr ⟨hmem, by rw [setCoord_setCoord, hbase]⟩,
            by simp⟩
        have := Finset.le_max' _ _ hm1
        omega
      exact (mem_boundaryBonds_iff K _).mpr (Or.inl ⟨hlo, hhi⟩)
  have hinj : Set.InjOn f (↑(L ×ˢ (Finset.univ : Finset Bool)) : Set _) := by
    rintro ⟨p₁, b₁⟩ h1 ⟨p₂, b₂⟩ h2 heq
    have hp₁ : p₁ ∈ L := (Finset.mem_product.mp h1).1
    have hp₂ : p₂ ∈ L := (Finset.mem_product.mp h2).1
    have hne₁ := hne_of p₁ hp₁
    have hline : ∀ p ∈ L, ∀ b : Bool, lineOf (f (p, b)).1 (f (p, b)).2 = p := by
      intro p hp b
      have hne := hne_of p hp
      have hbase : setCoord p.1 p.2 0 = p.1 := by
        funext j
        by_cases h : j = p.2
        · subst h; simp [setCoord, hp0 p hp]
        · simp [setCoord, h]
      cases b <;> simp [f, hne, lineOf, setCoord_setCoord, hbase]
    have hpEq : p₁ = p₂ := by
      rw [← hline p₁ hp₁ b₁, heq, hline p₂ hp₂ b₂]
    subst p₂
    have hminle : (coords p₁).min' hne₁ ≤ (coords p₁).max' hne₁ :=
      Finset.min'_le _ _ (Finset.max'_mem _ hne₁)
    cases b₁ <;> cases b₂
    · rfl
    · have heq1 := congrArg Prod.fst heq
      simp only [f, hne₁, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at heq1
      have hc := congrFun heq1 p₁.2
      simp only [setCoord_self] at hc
      omega
    · have heq1 := congrArg Prod.fst heq
      simp only [f, hne₁, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at heq1
      have hc := congrFun heq1 p₁.2
      simp only [setCoord_self] at hc
      omega
    · rfl
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm] at hcard
  exact hcard

/-- First boundary bond along the positive `e₀` axis lies at distance `< |∂K̂|`. -/
theorem first_axis_boundary_bond {d : ℕ} (hd : 2 ≤ d) {K : Finset (Site d)}
    (h0 : (0 : Site d) ∈ K) :
    ∃ t : ℕ, t < (boundaryBonds K).card ∧
      (setCoord 0 (axis0 hd) (t : ℤ), axis0 hd) ∈ boundaryBonds K := by
  classical
  let i0 := axis0 hd
  let i1 := axis1 hd
  let ray (t : ℕ) : Site d := setCoord 0 i0 (t : ℤ)
  have hray0 : ray 0 = 0 := by
    funext j; by_cases h : j = i0 <;> simp [ray, setCoord, h]
  have hex : ∃ t : ℕ, ray t ∉ K := by
    refine ⟨boundOf K + 1, fun hm => ?_⟩
    have := coord_natAbs_le_boundOf hm i0
    simp only [ray, setCoord_self] at this
    omega
  let tStar := Nat.find hex
  have htPos : 0 < tStar := by
    by_contra hle
    have ht0 : tStar = 0 := by omega
    have hs : ray tStar ∉ K := Nat.find_spec hex
    rw [ht0, hray0] at hs
    exact hs h0
  let t0 := tStar - 1
  have hall : ∀ t ≤ t0, ray t ∈ K := by
    intro t ht
    by_contra hnot
    exact Nat.find_min hex (show t < tStar by omega) hnot
  have hout : ray (t0 + 1) ∉ K := by
    have hEq : t0 + 1 = tStar := by omega
    rw [hEq]
    exact Nat.find_spec hex
  have hbd : (ray t0, i0) ∈ boundaryBonds K := by
    refine (mem_boundaryBonds_iff K _).mpr (Or.inl ⟨hall t0 le_rfl, ?_⟩)
    simp only [bondHi, ray, setCoord_add_unitVec]
    simpa [ray, Nat.cast_add, Nat.cast_one] using hout
  -- Bound `t0` using lines parallel to `e₁`.
  let L : Finset (Site d × Fin d) := (Finset.range (t0 + 1)).image (fun t => lineOf (ray t) i1)
  have hL_inj : Function.Injective (fun t : ℕ => lineOf (ray t) i1) := by
    intro a b hab
    have h1 := congrFun (congrArg Prod.fst hab) i0
    change (a : ℤ) = (b : ℤ) at h1
    exact Nat.cast_injective h1
  have hL_card : L.card = t0 + 1 := by
    unfold L
    rw [Finset.card_image_of_injective _ hL_inj, Finset.card_range]
  have h2L : 2 * L.card ≤ (boundaryBonds K).card := by
    refine two_mul_lines_le_card_boundaryBonds K L fun p hp => ?_
    rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
    exact ⟨ray t, hall t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)), rfl⟩
  refine ⟨t0, ?_, hbd⟩
  rw [hL_card] at h2L
  omega

private lemma exists_exit_of_reflTransGen {α : Type*} {R : α → α → Prop} {T : Set α}
    {a b : α} (h : Relation.ReflTransGen R a b) (ha : a ∈ T) :
    b ∉ T → ∃ u v, u ∈ T ∧ v ∉ T ∧ R u v := by
  induction h with
  | refl =>
    intro hb
    exact absurd ha hb
  | @tail c d _ hcd ih =>
    intro hd
    by_cases hc : c ∈ T
    · exact ⟨c, d, hc, hd, hcd⟩
    · exact ih hc

/-- Every finite connected lattice set `K` with `|K| ≥ 3` contains a connected triple
`a ~ b ~ c` with `a ≠ c`. -/
theorem exists_connected_triple {d : ℕ} {K : Finset (Site d)}
    (hKconn : ∀ a ∈ K, ∀ b ∈ K, ConnectedIn (K : Set (Site d)) a b)
    (hcard : 3 ≤ K.card) :
    ∃ a b c : Site d, a ∈ K ∧ b ∈ K ∧ c ∈ K ∧ LatticeAdj a b ∧ LatticeAdj b c ∧ a ≠ c := by
  rcases Finset.card_pos.mp (by omega : 0 < K.card) with ⟨r, hr⟩
  have herase1 : (K.erase r).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hr]; omega
  rcases herase1 with ⟨y, hy⟩
  have hyK : y ∈ K := Finset.mem_of_mem_erase hy
  have hyr : y ≠ r := Finset.ne_of_mem_erase hy
  rcases exists_exit_of_reflTransGen (T := ({r} : Set (Site d))) (hKconn r hr y hyK).2
    rfl (by simpa using hyr) with ⟨u₀, x₁, hu₀, hx₁r, _, hx₁K, hrx₁⟩
  rw [Set.mem_singleton_iff] at hu₀
  subst u₀
  have hx₁_ne_r : x₁ ≠ r := by simpa using hx₁r
  have herase2 : ((K.erase r).erase x₁).Nonempty := by
    rw [← Finset.card_pos,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx₁_ne_r, hx₁K⟩),
      Finset.card_erase_of_mem hr]
    omega
  rcases herase2 with ⟨z, hz⟩
  have hz_ne_x₁ : z ≠ x₁ := Finset.ne_of_mem_erase hz
  have hz' := Finset.mem_of_mem_erase hz
  have hz_ne_r : z ≠ r := Finset.ne_of_mem_erase hz'
  have hzK : z ∈ K := Finset.mem_of_mem_erase hz'
  have hz_notMem : z ∉ ({r, x₁} : Set (Site d)) := by simp [hz_ne_r, hz_ne_x₁]
  rcases exists_exit_of_reflTransGen (T := ({r, x₁} : Set (Site d))) (hKconn r hr z hzK).2
    (Set.mem_insert _ _) hz_notMem with ⟨u, v, hu, hv, _, hvK, huv⟩
  rcases Set.mem_insert_iff.mp hu with hur | hux
  · subst u
    refine ⟨v, r, x₁, hvK, hr, hx₁K, huv.symm, hrx₁, ?_⟩
    intro heq
    exact hv (by rw [heq]; exact Set.mem_insert_of_mem _ rfl)
  · rw [Set.mem_singleton_iff.mp hux] at huv
    refine ⟨r, x₁, v, hr, hx₁K, hvK, hrx₁, huv, ?_⟩
    intro heq
    exact hv (by rw [← heq]; exact Set.mem_insert _ _)

/-- A straight or bent connected triple `{a, b, c}` in `ℤ^d` (`d ≥ 2`) meets at least
`3d - 2` distinct coordinate lines. -/
theorem triple_lines_card {d : ℕ} (hd : 2 ≤ d) {a b c : Site d}
    (hab : LatticeAdj a b) (hbc : LatticeAdj b c) (hac : a ≠ c) :
    3 * d - 2 ≤ ((({a, b, c} : Finset (Site d)) ×ˢ (Finset.univ : Finset (Fin d))).image
      (fun p => lineOf p.1 p.2)).card := by
  classical
  set T : Finset (Site d) := {a, b, c}
  let Lk (k : Fin d) : Finset (Site d) := T.image (fun x => setCoord x k 0)
  have hbiUnion : (T ×ˢ (Finset.univ : Finset (Fin d))).image (fun p => lineOf p.1 p.2) =
      (Finset.univ : Finset (Fin d)).biUnion (fun k => (Lk k).image (fun base => (base, k))) := by
    ext ⟨base, k⟩
    simp [Prod.exists, lineOf, Lk]
  have hdisj : (↑(Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint
      (fun k => (Lk k).image (fun base => (base, k))) := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
    exact hne (congrArg Prod.snd hEq).symm
  rw [hbiUnion, Finset.card_biUnion hdisj]
  have hcard_k : ∀ k : Fin d, ((Lk k).image (fun base => (base, k))).card = (Lk k).card := by
    intro k
    exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  simp_rw [hcard_k]
  rcases hab.symm with ⟨s₁, haEq⟩
  rcases hbc with ⟨s₂, hcEq⟩
  have hmem_a : ∀ k, setCoord a k 0 ∈ Lk k := fun k =>
    Finset.mem_image.mpr ⟨a, by simp [T], rfl⟩
  have hmem_b : ∀ k, setCoord b k 0 ∈ Lk k := fun k =>
    Finset.mem_image.mpr ⟨b, by simp [T], rfl⟩
  have hmem_c : ∀ k, setCoord c k 0 ∈ Lk k := fun k =>
    Finset.mem_image.mpr ⟨c, by simp [T], rfl⟩
  have hcoord_step : ∀ (x : Site d) (s : Step d),
      stepSite x s s.1 = x s.1 + (if s.2 then 1 else -1) ∧
      ∀ j, j ≠ s.1 → stepSite x s j = x j := by
    intro x s
    rcases s with ⟨i, fl⟩
    constructor
    · cases fl <;> simp [stepSite, stepDelta]
    · intro j hj
      cases fl <;> simp [stepSite, stepDelta, unitVec_ne hj]
  by_cases hi : s₁.1 = s₂.1
  · -- Straight triple: `1 + 3(d - 1) = 3d - 2` lines.
    have hb_ne : s₁.2 ≠ s₂.2 := by
      intro hfl
      have hsEq : s₁ = s₂ := Prod.ext hi hfl
      exact hac (haEq.trans (hsEq ▸ hcEq.symm))
    have hge : ∀ k : Fin d, (if k = s₁.1 then 1 else 3) ≤ (Lk k).card := by
      intro k
      by_cases hk : k = s₁.1
      · rw [ite_eq_left hk]
        exact Finset.one_le_card.mpr ⟨_, hmem_b k⟩
      · rw [ite_eq_right hk]
        have hab' : setCoord a k 0 ≠ setCoord b k 0 := by
          intro h
          have hv := congrFun h s₁.1
          rw [setCoord_ne _ _ (Ne.symm hk), setCoord_ne _ _ (Ne.symm hk), haEq,
            (hcoord_step b s₁).1] at hv
          cases hfl : s₁.2 <;> simp [hfl] at hv
        have hbc' : setCoord b k 0 ≠ setCoord c k 0 := by
          intro h
          have hv := congrFun h s₂.1
          rw [setCoord_ne _ _ (by rw [← hi]; exact Ne.symm hk),
            setCoord_ne _ _ (by rw [← hi]; exact Ne.symm hk), hcEq,
            (hcoord_step b s₂).1] at hv
          cases hfl : s₂.2 <;> simp [hfl] at hv
        have hac' : setCoord a k 0 ≠ setCoord c k 0 := by
          intro h
          have hv := congrFun h s₁.1
          rw [setCoord_ne _ _ (Ne.symm hk), setCoord_ne _ _ (Ne.symm hk), haEq, hcEq,
            (hcoord_step b s₁).1, hi, (hcoord_step b s₂).1] at hv
          cases h1 : s₁.2 <;> cases h2 : s₂.2 <;> simp [h1, h2] at hb_ne hv
        have hsub : ({setCoord a k 0, setCoord b k 0, setCoord c k 0} : Finset (Site d)) ⊆
            Lk k := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hmem_a k
          · exact hmem_b k
          · exact hmem_c k
        have h3 : ({setCoord a k 0, setCoord b k 0, setCoord c k 0} : Finset (Site d)).card = 3 :=
          Finset.card_eq_three.mpr ⟨_, _, _, hab', hac', hbc', rfl⟩
        exact h3 ▸ Finset.card_le_card hsub
    have hsum : (∑ k : Fin d, if k = s₁.1 then 1 else 3) = 3 * d - 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₁.1)]
      have hrest : ∀ k ∈ (Finset.univ : Finset (Fin d)).erase s₁.1,
          (if k = s₁.1 then 1 else 3) = 3 := fun k hk => by
        simp [Finset.ne_of_mem_erase hk]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, ite_eq_left rfl]
      simp only [smul_eq_mul]
      omega
    exact hsum ▸ Finset.sum_le_sum fun k _ => hge k
  · -- Bent triple: `2 + 2 + 3(d - 2) = 3d - 2` lines.
    have hge : ∀ k : Fin d, (if k = s₁.1 ∨ k = s₂.1 then 2 else 3) ≤ (Lk k).card := by
      intro k
      by_cases hk1 : k = s₁.1
      · rw [ite_eq_left (Or.inl hk1), hk1]
        have hbc' : setCoord b s₁.1 0 ≠ setCoord c s₁.1 0 := by
          intro h
          have hv := congrFun h s₂.1
          rw [setCoord_ne _ _ (Ne.symm hi), setCoord_ne _ _ (Ne.symm hi), hcEq,
            (hcoord_step b s₂).1] at hv
          cases hfl : s₂.2 <;> simp [hfl] at hv
        have hsub : ({setCoord b s₁.1 0, setCoord c s₁.1 0} : Finset (Site d)) ⊆ Lk s₁.1 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hmem_b s₁.1
          · rw [Finset.mem_singleton.mp hx']; exact hmem_c s₁.1
        have h2 : ({setCoord b s₁.1 0, setCoord c s₁.1 0} : Finset (Site d)).card = 2 :=
          Finset.card_pair hbc'
        exact h2 ▸ Finset.card_le_card hsub
      · by_cases hk2 : k = s₂.1
        · rw [ite_eq_left (Or.inr hk2), hk2]
          have hab' : setCoord a s₂.1 0 ≠ setCoord b s₂.1 0 := by
            intro h
            have hv := congrFun h s₁.1
            rw [setCoord_ne _ _ hi, setCoord_ne _ _ hi, haEq, (hcoord_step b s₁).1] at hv
            cases hfl : s₁.2 <;> simp [hfl] at hv
          have hsub : ({setCoord a s₂.1 0, setCoord b s₂.1 0} : Finset (Site d)) ⊆ Lk s₂.1 := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hmem_a s₂.1
            · rw [Finset.mem_singleton.mp hx']; exact hmem_b s₂.1
          have h2 : ({setCoord a s₂.1 0, setCoord b s₂.1 0} : Finset (Site d)).card = 2 :=
            Finset.card_pair hab'
          exact h2 ▸ Finset.card_le_card hsub
        · rw [ite_eq_right (not_or.mpr ⟨hk1, hk2⟩)]
          have hab' : setCoord a k 0 ≠ setCoord b k 0 := by
            intro h
            have hv := congrFun h s₁.1
            rw [setCoord_ne _ _ (Ne.symm hk1), setCoord_ne _ _ (Ne.symm hk1), haEq,
              (hcoord_step b s₁).1] at hv
            cases hfl : s₁.2 <;> simp [hfl] at hv
          have hbc' : setCoord b k 0 ≠ setCoord c k 0 := by
            intro h
            have hv := congrFun h s₂.1
            rw [setCoord_ne _ _ (Ne.symm hk2), setCoord_ne _ _ (Ne.symm hk2), hcEq,
              (hcoord_step b s₂).1] at hv
            cases hfl : s₂.2 <;> simp [hfl] at hv
          have hac' : setCoord a k 0 ≠ setCoord c k 0 := by
            intro h
            have hv := congrFun h s₁.1
            rw [setCoord_ne _ _ (Ne.symm hk1), setCoord_ne _ _ (Ne.symm hk1), haEq, hcEq,
              (hcoord_step b s₁).1, (hcoord_step b s₂).2 s₁.1 hi] at hv
            cases hfl : s₁.2 <;> simp [hfl] at hv
          have hsub : ({setCoord a k 0, setCoord b k 0, setCoord c k 0} : Finset (Site d)) ⊆
              Lk k := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hmem_a k
            · exact hmem_b k
            · exact hmem_c k
          have h3 : ({setCoord a k 0, setCoord b k 0, setCoord c k 0} : Finset (Site d)).card = 3 :=
            Finset.card_eq_three.mpr ⟨_, _, _, hab', hac', hbc', rfl⟩
          exact h3 ▸ Finset.card_le_card hsub
    have hsum : (∑ k : Fin d, if k = s₁.1 ∨ k = s₂.1 then 2 else 3) = 3 * d - 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₁.1)]
      have hs₂_mem : s₂.1 ∈ (Finset.univ : Finset (Fin d)).erase s₁.1 :=
        Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hs₂_mem]
      have hrest : ∀ k ∈ ((Finset.univ : Finset (Fin d)).erase s₁.1).erase s₂.1,
          (if k = s₁.1 ∨ k = s₂.1 then 2 else 3) = 3 := by
        intro k hk
        have hk2 : k ≠ s₂.1 := Finset.ne_of_mem_erase hk
        have hk1 : k ≠ s₁.1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        simp [hk1, hk2]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem hs₂_mem,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
        ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
      simp only [smul_eq_mul]
      omega
    exact hsum ▸ Finset.sum_le_sum fun k _ => hge k

/-- Any finite connected set `K ⊆ ℤ^d` (`d ≥ 2`) with `|K| ≥ 3` has `|∂K̂| ≥ 6d - 4`. -/
theorem triple_boundary_ge {d : ℕ} (hd : 2 ≤ d) {K : Finset (Site d)}
    (hKconn : ∀ a ∈ K, ∀ b ∈ K, ConnectedIn (K : Set (Site d)) a b)
    (hcard : 3 ≤ K.card) :
    6 * d - 4 ≤ (boundaryBonds (filledK K hd)).card := by
  classical
  rcases exists_connected_triple hKconn hcard with ⟨a, b, c, ha, hb, hc, hab, hbc, hac⟩
  set L := (({a, b, c} : Finset (Site d)) ×ˢ (Finset.univ : Finset (Fin d))).image
    (fun p => lineOf p.1 p.2)
  have hL_hit : ∀ p ∈ L, ∃ x ∈ filledK K hd, lineOf x p.2 = p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨x, k⟩, hxk, rfl⟩
    have hxT : x ∈ ({a, b, c} : Finset (Site d)) := (Finset.mem_product.mp hxk).1
    have hxK : x ∈ K := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with rfl | rfl | rfl <;> assumption
    exact ⟨x, subset_filledK K hd hxK, rfl⟩
  have h2L := two_mul_lines_le_card_boundaryBonds (filledK K hd) L hL_hit
  have hL3 : 3 * d - 2 ≤ L.card := triple_lines_card hd hab hbc hac
  omega

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
