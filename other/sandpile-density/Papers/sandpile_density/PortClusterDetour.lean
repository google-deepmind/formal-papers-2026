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

public import Papers.sandpile_density.PortClusterModel

/-!
# Disjoint detours around a bond at the origin

Use signed coordinates along the target step and a perpendicular step.
The doubled midpoints of bonds distinguish the nine edges of the long
detour and separate them from every three-edge detour. The open paths
are oriented from the target neighbour to the alternate first neighbour.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

section Detours

variable {d : ℕ}

private def midpoint (e : Bond d) : Site d := bondLo e + bondHi e

private lemma midpoint_stepBond (x : Site d) (s : Step d) :
    midpoint (stepBond x s) = x + x + stepDelta s := by
  rcases stepBond_endpoints x s with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rw [midpoint, h, h', stepSite] <;> abel

private def axisCoord (s : Step d) : Site d →+ ℤ where
  toFun x := if s.2 then x s.1 else -(x s.1)
  map_zero' := by simp
  map_add' x y := by cases s.2 <;> simp [add_comm]

private lemma axisCoord_stepDelta (s t : Step d) :
    axisCoord s (stepDelta t) =
      if t.1 = s.1 then (if t.2 = s.2 then 1 else -1) else 0 := by
  rcases s with ⟨i, si⟩
  rcases t with ⟨j, tj⟩
  by_cases h : j = i
  · subst j
    cases si <;> cases tj <;> simp [axisCoord, stepDelta]
  · cases si <;> cases tj <;> simp [axisCoord, stepDelta, unitVec_ne (Ne.symm h), h]

private def shortBonds (s z : Step d) : Finset (Bond d) :=
  {stepBond 0 z, stepBond (stepDelta z) s, stepBond (stepDelta s) z}

private def grid (s z : Step d) (a b : ℤ) : Site d :=
  a • stepDelta s + b • stepDelta z

private lemma grid_s {s z : Step d} (hz : z.1 ≠ s.1) (a b : ℤ) :
    axisCoord s (grid s z a b) = a := by
  rw [grid, map_add, map_zsmul, map_zsmul]
  simp [axisCoord_stepDelta, hz]

private lemma grid_z {s z : Step d} (hz : z.1 ≠ s.1) (a b : ℤ) :
    axisCoord z (grid s z a b) = b := by
  rw [grid, map_add, map_zsmul, map_zsmul]
  simp [axisCoord_stepDelta, hz.symm]

private lemma grid_ne_zero {s z : Step d} (hz : z.1 ≠ s.1) {a b : ℤ}
    (hne : a ≠ 0 ∨ b ≠ 0) : grid s z a b ≠ 0 := by
  intro he
  rcases hne with ha | hb
  · exact ha ((grid_s hz a b).symm.trans (by rw [he, map_zero]))
  · exact hb ((grid_z hz a b).symm.trans (by rw [he, map_zero]))

/-- An edge code specifies a grid point and a direction, horizontal if true. -/
private abbrev EdgeCode := ℤ × ℤ × Bool

private def longCodes : Finset EdgeCode :=
  {(-1, 0, true), (-1, 0, false), (-1, 1, false),
   (-1, 2, true), (0, 2, true), (1, 2, true),
   (2, 1, false), (2, 0, false), (1, 0, true)}

private def gridBond (s z : Step d) (c : EdgeCode) : Bond d :=
  stepBond (grid s z c.1 c.2.1) (if c.2.2 then s else z)

private def longBonds (s z : Step d) : Finset (Bond d) :=
  longCodes.image (gridBond s z)

private lemma gridBond_s {s z : Step d} (hz : z.1 ≠ s.1) (c : EdgeCode) :
    axisCoord s (midpoint (gridBond s z c)) = 2*c.1 + (if c.2.2 then 1 else 0) := by
  cases h : c.2.2 <;>
    simp [gridBond, h, midpoint_stepBond, grid_s hz, axisCoord_stepDelta, hz, two_mul]

private lemma gridBond_z {s z : Step d} (hz : z.1 ≠ s.1) (c : EdgeCode) :
    axisCoord z (midpoint (gridBond s z c)) = 2*c.2.1 + (if c.2.2 then 0 else 1) := by
  cases h : c.2.2 <;>
    simp [gridBond, h, midpoint_stepBond, grid_z hz, axisCoord_stepDelta, hz.symm, two_mul]

private lemma gridBond_injective {s z : Step d} (hz : z.1 ≠ s.1) :
    Function.Injective (gridBond s z) := by
  rintro ⟨a, b, u⟩ ⟨a', b', v⟩ h
  have hs := congrArg (fun e => axisCoord s (midpoint e)) h
  have ht := congrArg (fun e => axisCoord z (midpoint e)) h
  cases u <;> cases v <;>
    simp only [gridBond_s hz, gridBond_z hz, Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq, and_true] at hs ht ⊢ <;> omega

private lemma longBonds_card {s z : Step d} (hz : z.1 ≠ s.1) :
    (longBonds s z).card = 9 := by
  rw [longBonds, Finset.card_image_of_injective _ (gridBond_injective hz)]
  decide

private lemma longBonds_disjoint {s z t : Step d} (hz : z.1 ≠ s.1) (ht : t.1 ≠ s.1) :
    Disjoint (longBonds s z) (shortBonds s t) := by
  have hcodes : ∀ c ∈ longCodes,
      2*c.1 + (if c.2.2 then 1 else 0) < 0 ∨ 2 < 2*c.1 + (if c.2.2 then 1 else 0) ∨
      2 < 2*c.2.1 + (if c.2.2 then 0 else 1) := by decide
  have hbound : axisCoord z (stepDelta t) ≤ 1 := by
    rw [axisCoord_stepDelta]
    split_ifs <;> omega
  rw [Finset.disjoint_left]
  intro e he hm
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
  have hlt : axisCoord s (midpoint (gridBond s z c)) < 0 ∨
      2 < axisCoord s (midpoint (gridBond s z c)) ∨
      2 < axisCoord z (midpoint (gridBond s z c)) := by
    rw [gridBond_s hz, gridBond_z hz]
    exact hcodes c hc
  have hs : axisCoord s (stepDelta t) = 0 := by simp [axisCoord_stepDelta, ht]
  have hz' : axisCoord z (stepDelta s) = 0 := by simp [axisCoord_stepDelta, hz.symm]
  have hss : axisCoord s (stepDelta s) = 1 := by simp [axisCoord_stepDelta]
  simp only [shortBonds, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with heq | heq | heq <;>
    rw [heq, midpoint_stepBond] at hlt <;>
    simp only [map_add, map_zero, hs, hz', hss] at hlt <;> omega

private lemma shortBonds_card {s z : Step d} (hz : z.1 ≠ s.1) :
    (shortBonds s z).card = 3 := by
  have h₁ : stepBond 0 z ∉
      ({stepBond (stepDelta z) s, stepBond (stepDelta s) z} : Finset (Bond d)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (he | he) <;>
      have h := congrArg (fun e => axisCoord s (midpoint e)) he <;>
      norm_num [midpoint_stepBond, axisCoord_stepDelta, hz] at h
  have h₂ : stepBond (stepDelta z) s ∉
      ({stepBond (stepDelta s) z} : Finset (Bond d)) := by
    rw [Finset.mem_singleton]
    intro he
    have h := congrArg (fun e => axisCoord s (midpoint e)) he
    norm_num [midpoint_stepBond, axisCoord_stepDelta, hz] at h
  rw [shortBonds, Finset.card_insert_of_notMem h₁,
    Finset.card_insert_of_notMem h₂, Finset.card_singleton]

private lemma shortBonds_disjoint {s z w : Step d}
    (hz : z.1 ≠ s.1) (hw : w.1 ≠ s.1) (hne : z ≠ w) :
    Disjoint (shortBonds s z) (shortBonds s w) := by
  have hmid : stepBond (stepDelta z) s ≠ stepBond (stepDelta w) s := by
    intro he
    apply hne
    apply stepSite_injective 0
    simp only [stepSite, zero_add]
    cases h : s.2 <;> simpa [stepBond, h] using he
  refine Finset.disjoint_left.mpr ?_
  intro e he hf
  simp only [shortBonds, Finset.mem_insert, Finset.mem_singleton] at he hf
  rcases he with rfl | rfl | rfl <;> rcases hf with heq | heq | heq
  all_goals
    first
    | exact hne (stepBond_injective _ heq)
    | exact hmid heq
    | have h := congrArg (fun b => axisCoord s (midpoint b)) heq
      norm_num [midpoint_stepBond, axisCoord_stepDelta, hz, hw] at h

private abbrev DetourPath (ω : Config d) :=
  Relation.ReflTransGen (fun x y : Site d => x ≠ 0 ∧ y ≠ 0 ∧ OpenAdj ω x y)

private lemma segment {ω : Config d} {x y : Site d} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : OpenAdj ω x y) : DetourPath ω x y ∧ DetourPath ω y x :=
  ⟨Relation.ReflTransGen.single ⟨hx, hy, h⟩, Relation.ReflTransGen.single ⟨hy, hx, h.symm⟩⟩

private lemma gridPathH {s z : Step d} (hz : z.1 ≠ s.1) (ω : Config d) (a b : ℤ)
    (hx : a ≠ 0 ∨ b ≠ 0) (hy : a + 1 ≠ 0 ∨ b ≠ 0)
    (h : ω (stepBond (grid s z a b) s) = true) :
    DetourPath ω (grid s z a b) (grid s z (a+1) b) ∧
    DetourPath ω (grid s z (a+1) b) (grid s z a b) := by
  refine segment (grid_ne_zero hz hx) (grid_ne_zero hz hy) ⟨s, ?_, h⟩
  rw [stepSite, grid, grid, add_smul, one_smul]
  abel

private lemma gridPathV {s z : Step d} (hz : z.1 ≠ s.1) (ω : Config d) (a b : ℤ)
    (hx : a ≠ 0 ∨ b ≠ 0) (hy : a ≠ 0 ∨ b + 1 ≠ 0)
    (h : ω (stepBond (grid s z a b) z) = true) :
    DetourPath ω (grid s z a b) (grid s z a (b+1)) ∧
    DetourPath ω (grid s z a (b+1)) (grid s z a b) := by
  refine segment (grid_ne_zero hz hx) (grid_ne_zero hz hy) ⟨z, ?_, h⟩
  rw [stepSite, grid, grid, add_smul, one_smul]
  abel

private lemma shortBonds_path {s z : Step d} (hz : z.1 ≠ s.1) (ω : Config d)
    (hω : ∀ e ∈ shortBonds s z, ω e = true) :
    ∃ t : Step d, t ≠ s ∧ ω (stepBond 0 t) = true ∧
      DetourPath ω (stepSite 0 s) (stepSite 0 t) := by
  refine ⟨z, fun he => hz (congrArg Prod.fst he), hω _ (by simp [shortBonds]), ?_⟩
  have hv := (gridPathV hz ω 1 0 (by decide) (by decide)
    (hω _ (by simp [grid, shortBonds]))).1
  have hh := (gridPathH hz ω 0 1 (by decide) (by decide)
    (hω _ (by simp [grid, shortBonds]))).2
  have hp : DetourPath ω (grid s z 1 0) (grid s z 0 1) :=
    Relation.ReflTransGen.trans hv hh
  simpa [grid, stepSite] using hp

private lemma longBonds_path {s z : Step d} (hz : z.1 ≠ s.1) (ω : Config d)
    (hω : ∀ e ∈ longBonds s z, ω e = true) :
    ∃ t : Step d, t ≠ s ∧ ω (stepBond 0 t) = true ∧
      DetourPath ω (stepSite 0 s) (stepSite 0 t) := by
  have hcode : ∀ c ∈ longCodes, ω (gridBond s z c) = true := fun c hc =>
    hω _ (Finset.mem_image_of_mem _ hc)
  refine ⟨oppositeStep s, ?_, ?_, ?_⟩
  · rcases s with ⟨i, b⟩
    cases b <;> simp [oppositeStep]
  · have hrev : stepBond (grid s z (-1) 0) s = stepBond 0 (oppositeStep s) := by
      rcases s with ⟨i, b⟩
      cases b <;> simp [grid, stepDelta, stepBond, oppositeStep]
    rw [← hrev]
    exact hcode (-1, 0, true) (by decide)
  · have a := (gridPathH hz ω 1 0 (by decide) (by decide)
      (hcode (1, 0, true) (by decide))).1
    have b := (gridPathV hz ω 2 0 (by decide) (by decide)
      (hcode (2, 0, false) (by decide))).1
    have c := (gridPathV hz ω 2 1 (by decide) (by decide)
      (hcode (2, 1, false) (by decide))).1
    have f := (gridPathH hz ω 1 2 (by decide) (by decide)
      (hcode (1, 2, true) (by decide))).2
    have g := (gridPathH hz ω 0 2 (by decide) (by decide)
      (hcode (0, 2, true) (by decide))).2
    have h := (gridPathH hz ω (-1) 2 (by decide) (by decide)
      (hcode (-1, 2, true) (by decide))).2
    have j := (gridPathV hz ω (-1) 1 (by decide) (by decide)
      (hcode (-1, 1, false) (by decide))).2
    have k := (gridPathV hz ω (-1) 0 (by decide) (by decide)
      (hcode (-1, 0, false) (by decide))).2
    have hp : DetourPath ω (grid s z 1 0) (grid s z (-1) 0) :=
      ((((((a.trans b).trans c).trans f).trans g).trans h).trans j).trans k
    have hneg : stepDelta (oppositeStep s) = -stepDelta s := by
      rcases s with ⟨i, b'⟩
      cases b' <;> simp [oppositeStep, stepDelta]
    simpa [stepSite, hneg, grid] using hp

private lemma detour_index (s : Step d) :
    ∃ z : Fin (2 * d - 2) → Step d, Function.Injective z ∧ ∀ i, (z i).1 ≠ s.1 := by
  let T := {j : Fin d // j ≠ s.1}
  have hc : Fintype.card (Fin (2 * d - 2)) = Fintype.card (T × Bool) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    have ht : Fintype.card T = d - 1 := by
      dsimp [T]
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    rw [ht]
    omega
  let f := Fintype.equivOfCardEq hc
  refine ⟨fun i => ((f i).1.val, (f i).2), ?_, fun i => (f i).1.property⟩
  intro i j h
  apply f.injective
  exact Prod.ext (Subtype.ext (congrArg (fun p : Step d => p.1) h))
    (congrArg (fun p : Step d => p.2) h)

/-- The three-step detours occupy the perpendicular signed directions.
The nine-step detour starts with the opposite step. In either case,
opening the detour connects the two first neighbours away from the origin. -/
theorem exists_detour_bonds (hd : 2 ≤ d) (s : Step d) :
    ∃ D : Option (Fin (2 * d - 2)) → Finset (Bond d),
      (D none).card = 9 ∧
      (∀ i, (D (some i)).card = 3) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      ∀ i (ω : Config d), (∀ e ∈ D i, ω e = true) →
        ∃ t : Step d, t ≠ s ∧ ω (stepBond 0 t) = true ∧
          Relation.ReflTransGen (fun x y => x ≠ 0 ∧ y ≠ 0 ∧ OpenAdj ω x y)
            (stepSite 0 s) (stepSite 0 t) := by
  obtain ⟨z, hinj, hz⟩ := detour_index s
  let i₀ : Fin (2 * d - 2) := ⟨0, by omega⟩
  let D : Option (Fin (2 * d - 2)) → Finset (Bond d)
    | none => longBonds s (z i₀)
    | some i => shortBonds s (z i)
  refine ⟨D, longBonds_card (hz i₀), fun i => shortBonds_card (hz i), ?_, ?_⟩
  · intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact longBonds_disjoint (hz i₀) (hz _)
    · exact (longBonds_disjoint (hz i₀) (hz _)).symm
    · exact shortBonds_disjoint (hz _) (hz _) (fun h => hij (congrArg some (hinj h)))
  · intro i ω hω
    cases i with
    | none => exact longBonds_path (hz i₀) ω hω
    | some j => exact shortBonds_path (hz j) ω hω

end Detours

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
