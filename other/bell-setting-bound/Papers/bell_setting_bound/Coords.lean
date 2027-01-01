module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "How Many Measurement Settings Can Quantum Nonlocality Require?",
Hexagon 2612.03323v1 (2026), https://hexagonmath.org/2612.03323v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/bell-setting-bound/tree/ab18fec137d1681a56a7152df98a306f79330061
-/

public import Papers.bell_setting_bound.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# Independent Nonsignalling Coordinates (Collins–Gisin Parameterization)

Defines the real vector space `CoordSpace X A B S` of independent Collins–Gisin coordinates
and proves **Lemma 4** (`coordMap_inj_on_ns`): two normalized nonsignalling behaviors on a
nonempty subset `S` of Bob's settings agree entrywise whenever their Collins–Gisin
coordinates agree.
-/

namespace Papers.bell_setting_bound

@[expose] public section

namespace SharpBell

open scoped BigOperators

/-- Nonzero elements of `Fin n` (requires `0 < n`). -/
abbrev PosFin (n : ℕ) [NeZero n] := {i : Fin n // i ≠ 0}

/-- The independent Collins–Gisin nonsignalling coordinate space on subset `S`. -/
abbrev CoordSpace (X A Y B : ℕ) [NeZero A] [NeZero B] (S : Finset (Fin Y)) :=
  (Fin X × PosFin A → ℝ) × (S × PosFin B → ℝ) × (Fin X × S × PosFin A × PosFin B → ℝ)

/-- Linear coordinate map `Φ_S : Behavior X A Y B →ₗ[ℝ] CoordSpace X A Y B S`. -/
def coordMap {X A Y B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (S : Finset (Fin Y)) (yStar : S) :
    Behavior X A Y B →ₗ[ℝ] CoordSpace X A Y B S where
  toFun p :=
    ( fun xa => ∑ b : Fin B, p xa.2.val b xa.1 yStar.val,
      fun yb => ∑ a : Fin A, p a yb.2.val 0 yb.1.val,
      fun xyab => p xyab.2.2.1.val xyab.2.2.2.val xyab.1 xyab.2.1.val )
  map_add' p q := by
    ext <;> simp [Finset.sum_add_distrib]
  map_smul' c p := by
    ext <;> simp [Finset.mul_sum]

/-- Split a sum over `Fin n` into the `0` term plus the sum over `PosFin n`. -/
lemma sum_fin_eq_zero_add_pos {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = f 0 + ∑ i : PosFin n, f i.val := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
  congr 1
  symm
  refine Finset.sum_nbij (fun i : PosFin n => i.val) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_erase.mpr ⟨i.property, Finset.mem_univ _⟩
  · intro i _ j _ h; exact Subtype.ext h
  · intro i hi
    rcases Finset.mem_erase.mp (Finset.mem_coe.mp hi) with ⟨hne, _⟩
    exact ⟨⟨i, hne⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro _ _; rfl

/-- Reconstruction of every probability entry of a normalized nonsignalling behavior on `S`
from its Collins–Gisin coordinates `coordMap S yStar p`. -/
lemma ns_entry_eq_of_coordMap {X A Y B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    {S : Finset (Fin Y)} (yStar : S) {p : Behavior X A Y B} (hp : IsNormalizedNS S p)
    (a : Fin A) (b : Fin B) (x : Fin X) (y : S) :
    p a b x y.val =
      if ha : a ≠ 0 then
        if hb : b ≠ 0 then
          (coordMap S yStar p).2.2 (x, y, ⟨a, ha⟩, ⟨b, hb⟩)
        else
          (coordMap S yStar p).1 (x, ⟨a, ha⟩) -
            ∑ b' : PosFin B, (coordMap S yStar p).2.2 (x, y, ⟨a, ha⟩, b')
      else
        if hb : b ≠ 0 then
          (coordMap S yStar p).2.1 (y, ⟨b, hb⟩) -
            ∑ a' : PosFin A, (coordMap S yStar p).2.2 (x, y, a', ⟨b, hb⟩)
        else
          1 - ∑ a' : PosFin A, (coordMap S yStar p).1 (x, a')
            - ∑ b' : PosFin B, (coordMap S yStar p).2.1 (y, b')
            + ∑ a' : PosFin A, ∑ b' : PosFin B, (coordMap S yStar p).2.2 (x, y, a', b') := by
  by_cases ha : a ≠ 0
  · by_cases hb : b ≠ 0
    · simp [ha, hb, coordMap]
    · push Not at hb
      subst hb
      rw [dite_eq_left ha, dite_eq_right (not_not.mpr rfl)]
      simp only [coordMap, LinearMap.coe_mk, AddHom.coe_mk]
      have hns := hp.nsA x a y yStar
      rw [sum_fin_eq_zero_add_pos (fun b' => p a b' x y.val)] at hns
      linarith
  · push Not at ha
    subst ha
    by_cases hb : b ≠ 0
    · rw [dite_eq_right (not_not.mpr rfl), dite_eq_left hb]
      simp only [coordMap, LinearMap.coe_mk, AddHom.coe_mk]
      have hns := hp.nsB y b x 0
      rw [sum_fin_eq_zero_add_pos (fun a' => p a' b x y.val)] at hns
      linarith
    · push Not at hb
      subst hb
      rw [dite_eq_right (not_not.mpr rfl), dite_eq_right (not_not.mpr rfl)]
      simp only [coordMap, LinearMap.coe_mk, AddHom.coe_mk]
      have hnorm := hp.norm x y
      rw [sum_fin_eq_zero_add_pos (fun a' => ∑ b' : Fin B, p a' b' x y.val)] at hnorm
      rw [sum_fin_eq_zero_add_pos (fun b' => p 0 b' x y.val)] at hnorm
      have hA : ∑ a' : PosFin A, ∑ b' : Fin B, p a'.val b' x y.val =
          ∑ a' : PosFin A, ∑ b' : Fin B, p a'.val b' x yStar.val :=
        Finset.sum_congr rfl fun a' _ => hp.nsA x a'.val y yStar
      have hB : ∑ b' : PosFin B, p 0 b' x y.val =
          ∑ b' : PosFin B, (∑ a' : Fin A, p a' b'.val 0 y.val) -
            ∑ a' : PosFin A, ∑ b' : PosFin B, p a'.val b'.val x y.val := by
        have hstep : ∀ b' : PosFin B,
            p 0 b'.val x y.val = (∑ a' : Fin A, p a' b'.val 0 y.val) -
              ∑ a' : PosFin A, p a'.val b'.val x y.val := by
          intro b'
          have hb_ns := hp.nsB y b'.val x 0
          rw [sum_fin_eq_zero_add_pos (fun a' => p a' b'.val x y.val)] at hb_ns
          linarith
        simp_rw [hstep, Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_comm
      linarith

/-- **Lemma 4 (Coordinate injectivity):** Normalized nonsignalling behaviors on `S`
with identical Collins–Gisin coordinates agree entrywise on `S`. -/
lemma coordMap_inj_on_ns {X A Y B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    {S : Finset (Fin Y)} (yStar : S) {p q : Behavior X A Y B}
    (hp : IsNormalizedNS S p) (hq : IsNormalizedNS S q)
    (hEq : coordMap S yStar p = coordMap S yStar q) :
    ∀ a b x (y : S), p a b x y.val = q a b x y.val := by
  intro a b x y
  rw [ns_entry_eq_of_coordMap yStar hp a b x y,
      ns_entry_eq_of_coordMap yStar hq a b x y, hEq]

end SharpBell

end

end Papers.bell_setting_bound
