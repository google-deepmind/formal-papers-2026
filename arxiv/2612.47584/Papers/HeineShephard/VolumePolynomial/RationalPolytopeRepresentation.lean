/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.VolumePolynomial.Foundation

namespace Papers.HeineShephard

@[expose] public section RationalElimination

/-!
# Executable elimination of rational linear inequalities

Fourier--Motzkin elimination is implemented by finite lists and rational
arithmetic. The correctness theorem quantifies over actual real solutions.
It includes inconsistent, empty, unbounded, and lower-dimensional systems;
no numerical tolerance or linear-programming oracle is used.
-/

open scoped BigOperators

namespace VolumePolynomials.RationalElimination

/-- A closed rational halfspace in a coordinate space. -/
structure Inequality (n : ℕ) where
  /-- Rational coefficients of the left-hand linear form. -/
  coefficient : Fin n → ℚ
  /-- Rational upper bound on the linear form. -/
  bound : ℚ
  deriving DecidableEq

namespace Inequality

/-- Real evaluation of the rational linear form at x. -/
def value {n : ℕ} (p : Inequality n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (p.coefficient i : ℝ) * x i

/-- The point satisfies the given weak linear inequality. -/
def Holds {n : ℕ} (p : Inequality n) (x : Fin n → ℝ) : Prop :=
  p.value x ≤ (p.bound : ℝ)

/-- Inequality retaining the first n coefficients and the original upper bound. -/
def tail {n : ℕ} (p : Inequality (n + 1)) : Inequality n :=
  ⟨fun i => p.coefficient i.castSucc, p.bound⟩

/-- Coefficient of the final variable to be eliminated. -/
def last {n : ℕ} (p : Inequality (n + 1)) : ℚ := p.coefficient (Fin.last n)

/-- Eliminate the last variable between a negative and a positive coefficient.
Both original inequalities are multiplied by nonnegative rational scalars. -/
def combine {n : ℕ} (l u : Inequality (n + 1)) : Inequality n :=
  ⟨fun i => u.last * l.coefficient i.castSucc - l.last * u.coefficient i.castSucc,
    u.last * l.bound - l.last * u.bound⟩

theorem value_snoc {n : ℕ} (p : Inequality (n + 1)) (x : Fin n → ℝ) (t : ℝ) :
    p.value (Fin.snoc x t) = p.tail.value x + (p.last : ℝ) * t := by
  simp only [value, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

theorem combine_value {n : ℕ} (l u : Inequality (n + 1)) (x : Fin n → ℝ) :
    (combine l u).value x =
      (u.last : ℝ) * l.tail.value x - (l.last : ℝ) * u.tail.value x := by
  simp only [value, combine, tail, Rat.cast_sub, Rat.cast_mul, sub_mul,
    Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]

theorem holds_tail_of_zero {n : ℕ} (p : Inequality (n + 1))
    (hp : p.last = 0) (x : Fin n → ℝ) (t : ℝ) :
    p.Holds (Fin.snoc x t) ↔ p.tail.Holds x := by
  simp only [Holds, value_snoc, hp, Rat.cast_zero, zero_mul, add_zero, tail]

/-- Lower-bound expression for the final coordinate when its coefficient is negative. -/
noncomputable def lower {n : ℕ} (p : Inequality (n + 1)) (x : Fin n → ℝ) : ℝ :=
  (p.tail.value x - (p.bound : ℝ)) / (-(p.last : ℝ))

/-- Upper-bound expression for the final coordinate when its coefficient is positive. -/
noncomputable def upper {n : ℕ} (p : Inequality (n + 1)) (x : Fin n → ℝ) : ℝ :=
  ((p.bound : ℝ) - p.tail.value x) / (p.last : ℝ)

theorem holds_snoc_of_negative {n : ℕ} (p : Inequality (n + 1))
    (hp : p.last < 0) (x : Fin n → ℝ) (t : ℝ) :
    p.Holds (Fin.snoc x t) ↔ p.lower x ≤ t := by
  have hp' : (p.last : ℝ) < 0 := by exact_mod_cast hp
  rw [Holds, value_snoc, lower, div_le_iff₀ (neg_pos.mpr hp')]
  constructor <;> intro h <;> nlinarith only [h]

theorem holds_snoc_of_positive {n : ℕ} (p : Inequality (n + 1))
    (hp : 0 < p.last) (x : Fin n → ℝ) (t : ℝ) :
    p.Holds (Fin.snoc x t) ↔ t ≤ p.upper x := by
  have hp' : 0 < (p.last : ℝ) := by exact_mod_cast hp
  rw [Holds, value_snoc, upper, le_div_iff₀ hp']
  constructor <;> intro h <;> nlinarith only [h]

theorem holds_combine_iff {n : ℕ} (l u : Inequality (n + 1))
    (hl : l.last < 0) (hu : 0 < u.last) (x : Fin n → ℝ) :
    (combine l u).Holds x ↔ l.lower x ≤ u.upper x := by
  have hl' : (l.last : ℝ) < 0 := by exact_mod_cast hl
  have hu' : 0 < (u.last : ℝ) := by exact_mod_cast hu
  rw [Holds, combine_value, lower, upper,
    div_le_div_iff₀ (neg_pos.mpr hl') hu']
  simp only [combine, Rat.cast_sub, Rat.cast_mul]
  constructor <;> intro h <;> nlinarith only [h]

end Inequality

/-- The point satisfies every inequality in the list. -/
def Satisfies {n : ℕ} (S : List (Inequality n)) (x : Fin n → ℝ) : Prop :=
  ∀ p ∈ S, p.Holds x

/-- One elimination step. This definition has no noncomputable operations. -/
def eliminate {n : ℕ} (S : List (Inequality (n + 1))) : List (Inequality n) :=
  ((S.filter fun p => p.last = 0).map Inequality.tail) ++
    (S.filter fun p => p.last < 0).flatMap (fun l =>
      (S.filter fun p => 0 < p.last).map (Inequality.combine l))

theorem mem_zeroFilter {n : ℕ} (S : List (Inequality (n + 1))) (p : Inequality (n + 1)) :
    p ∈ S.filter (fun q => q.last = 0) ↔ p ∈ S ∧ p.last = 0 := by simp

theorem mem_negativeFilter {n : ℕ} (S : List (Inequality (n + 1)))
    (p : Inequality (n + 1)) :
    p ∈ S.filter (fun q => q.last < 0) ↔ p ∈ S ∧ p.last < 0 := by simp

theorem mem_positiveFilter {n : ℕ} (S : List (Inequality (n + 1)))
    (p : Inequality (n + 1)) :
    p ∈ S.filter (fun q => 0 < q.last) ↔ p ∈ S ∧ 0 < p.last := by simp

theorem satisfies_eliminate_iff {n : ℕ} (S : List (Inequality (n + 1)))
    (x : Fin n → ℝ) :
    Satisfies (eliminate S) x ↔
      (∀ p ∈ S, p.last = 0 → p.tail.Holds x) ∧
      (∀ l ∈ S, l.last < 0 → ∀ u ∈ S, 0 < u.last → (Inequality.combine l u).Holds x) := by
  constructor
  · intro h
    constructor
    · intro p hp hzero
      apply h
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨p, (mem_zeroFilter S p).mpr ⟨hp, hzero⟩, rfl⟩
    · intro l hl hneg u hu hpos
      apply h
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨l, (mem_negativeFilter S l).mpr ⟨hl, hneg⟩,
        List.mem_map.mpr ⟨u, (mem_positiveFilter S u).mpr ⟨hu, hpos⟩, rfl⟩⟩
  · rintro ⟨hz, hp⟩ p hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨hq, hzero⟩ := (mem_zeroFilter S q).mp hq
      exact hz q hq hzero
    · obtain ⟨l, hl, hmem⟩ := List.mem_flatMap.mp hmem
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨hl, hneg⟩ := (mem_negativeFilter S l).mp hl
      obtain ⟨hu, hpos⟩ := (mem_positiveFilter S u).mp hu
      exact hp l hl hneg u hu hpos

/-- A finite family of lower and upper real bounds has a common point exactly
when every lower bound is at most every upper bound. Empty families are allowed. -/
theorem exists_between_finite_bounds (L U : Finset ℝ)
    (h : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) :
    ∃ t : ℝ, (∀ l ∈ L, l ≤ t) ∧ ∀ u ∈ U, t ≤ u := by
  classical
  by_cases hL : L.Nonempty
  · refine ⟨L.max' hL, ?_, ?_⟩
    · intro l hl
      exact L.le_max' l hl
    · intro u hu
      exact L.max'_le hL u (fun l hl => h l hl u hu)
  · have hLe : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
    by_cases hU : U.Nonempty
    · refine ⟨U.min' hU, ?_, ?_⟩
      · simp [hLe]
      · intro u hu
        exact U.min'_le u hu
    · have hUe : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      exact ⟨0, by simp [hLe], by simp [hUe]⟩

/-- Exact Fourier--Motzkin correctness over the real numbers. -/
theorem eliminate_correct {n : ℕ} (S : List (Inequality (n + 1))) (x : Fin n → ℝ) :
    Satisfies (eliminate S) x ↔ ∃ t : ℝ, Satisfies S (Fin.snoc x t) := by
  classical
  rw [satisfies_eliminate_iff]
  constructor
  · rintro ⟨hz, hp⟩
    let L := ((S.filter fun p => p.last < 0).map (fun p => p.lower x)).toFinset
    let U := ((S.filter fun p => 0 < p.last).map (fun p => p.upper x)).toFinset
    have hlu : ∀ l ∈ L, ∀ u ∈ U, l ≤ u := by
      intro l hl u hu
      obtain ⟨p, hpS, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
      obtain ⟨q, hqS, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      obtain ⟨hpS, hpneg⟩ := (mem_negativeFilter S p).mp hpS
      obtain ⟨hqS, hqpos⟩ := (mem_positiveFilter S q).mp hqS
      exact (Inequality.holds_combine_iff p q hpneg hqpos x).mp
        (hp p hpS hpneg q hqS hqpos)
    obtain ⟨t, htL, htU⟩ := exists_between_finite_bounds L U hlu
    refine ⟨t, fun p hpS => ?_⟩
    rcases lt_trichotomy p.last 0 with hneg | hzero | hpos
    · apply (p.holds_snoc_of_negative hneg x t).mpr
      exact htL _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨p, (mem_negativeFilter S p).mpr ⟨hpS, hneg⟩, rfl⟩))
    · exact (p.holds_tail_of_zero hzero x t).mpr (hz p hpS hzero)
    · apply (p.holds_snoc_of_positive hpos x t).mpr
      exact htU _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨p, (mem_positiveFilter S p).mpr ⟨hpS, hpos⟩, rfl⟩))
  · rintro ⟨t, ht⟩
    constructor
    · intro p hp hzero
      exact (p.holds_tail_of_zero hzero x t).mp (ht p hp)
    · intro l hl hneg u hu hpos
      apply (Inequality.holds_combine_iff l u hneg hpos x).mpr
      exact ((l.holds_snoc_of_negative hneg x t).mp (ht l hl)).trans
        ((u.holds_snoc_of_positive hpos x t).mp (ht u hu))

/-- Eliminate a prescribed suffix of variables. The number of operations is
finite for every input; exponential growth does not affect computability. -/
def eliminateSuffix (n : ℕ) : (m : ℕ) → List (Inequality (n + m)) → List (Inequality n)
  | 0, S => S
  | m + 1, S => eliminateSuffix n m (eliminate S)

theorem eliminateSuffix_correct (n m : ℕ) (S : List (Inequality (n + m)))
    (x : Fin n → ℝ) :
    Satisfies (eliminateSuffix n m S) x ↔
      ∃ w : Fin m → ℝ, Satisfies S (Fin.append x w) := by
  induction m with
  | zero =>
      simp only [eliminateSuffix]
      constructor
      · intro h
        exact ⟨Fin.elim0, by simpa using h⟩
      · rintro ⟨w, hw⟩
        have hw0 : w = Fin.elim0 := by funext i; exact Fin.elim0 i
        simpa only [hw0, Fin.append_elim0, Fin.cast_refl, Function.comp_id] using hw
  | succ m ih =>
      rw [eliminateSuffix, ih]
      constructor
      · rintro ⟨w, hw⟩
        obtain ⟨t, ht⟩ := (eliminate_correct S (Fin.append x w)).mp hw
        exact ⟨Fin.snoc w t, by simpa only [Fin.append_snoc] using ht⟩
      · rintro ⟨w, hw⟩
        refine ⟨Fin.init w, (eliminate_correct S (Fin.append x (Fin.init w))).mpr
          ⟨w (Fin.last m), ?_⟩⟩
        simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hw

/-- Eliminate all variables to obtain a list of scalar constraints. -/
def eliminateAll : {n : ℕ} → List (Inequality n) → List (Inequality 0)
  | 0, S => S
  | _n + 1, S => eliminateAll (eliminate S)

theorem eliminateAll_correct {n : ℕ} (S : List (Inequality n)) :
    Satisfies (eliminateAll S) Fin.elim0 ↔ ∃ x, Satisfies S x := by
  induction n with
  | zero =>
      constructor
      · intro h
        exact ⟨Fin.elim0, h⟩
      · rintro ⟨x, hx⟩
        have hx0 : x = Fin.elim0 := by funext i; exact Fin.elim0 i
        simpa only [hx0, eliminateAll] using hx
  | succ n ih =>
      rw [eliminateAll, ih]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨t, ht⟩ := (eliminate_correct S x).mp hx
        exact ⟨Fin.snoc x t, ht⟩
      · rintro ⟨x, hx⟩
        exact ⟨Fin.init x, (eliminate_correct S (Fin.init x)).mpr
          ⟨x (Fin.last n), by simpa only [Fin.snoc_init_self] using hx⟩⟩

end VolumePolynomials.RationalElimination

end RationalElimination

@[expose] public section RationalPolytopeRepresentation

/-!
# Exact computable halfspaces for a finite rational convex hull

The algorithm writes the usual barycentric inequalities and eliminates the
barycentric variables with the proved rational Fourier--Motzkin algorithm.
Thus the output is a finite list of rational halfspaces whose real solution
set is exactly the convex hull, including empty and lower-dimensional hulls.
-/

open Set
open scoped BigOperators

namespace VolumePolynomials.RationalElimination

theorem convexHull_range_finiteWeights {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (v : ι → E) :
    convexHull ℝ (range v) =
      {x | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • v i = x} := by
  classical
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rintro x ⟨i, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, ?_, ?_, ?_⟩
      · intro j
        change 0 ≤ if j = i then (1 : ℝ) else 0
        split_ifs <;> norm_num
      · simp
      · simp
    · rintro x ⟨w, hw, hw1, rfl⟩ y ⟨z, hz, hz1, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * w i + b * z i, ?_, ?_, ?_⟩
      · intro i
        exact add_nonneg (mul_nonneg ha (hw i)) (mul_nonneg hb (hz i))
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hz1, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  · rintro x ⟨w, hw, hw1, hwx⟩
    exact mem_convexHull_of_exists_fintype w v hw hw1 (fun i => mem_range_self i) hwx

/-- Negate both sides to represent the opposite weak inequality. -/
def negative {n : ℕ} (p : Inequality n) : Inequality n :=
  ⟨fun i => -p.coefficient i, -p.bound⟩

theorem negative_value {n : ℕ} (p : Inequality n) (x : Fin n → ℝ) :
    (negative p).value x = -p.value x := by
  simp [negative, Inequality.value, Finset.sum_neg_distrib]

/-- Pair of weak inequalities encoding the given linear equality. -/
def equality {n : ℕ} (a : Fin n → ℚ) (b : ℚ) : List (Inequality n) :=
  [⟨a, b⟩, negative ⟨a, b⟩]

theorem satisfies_equality {n : ℕ} (a : Fin n → ℚ) (b : ℚ) (x : Fin n → ℝ) :
    Satisfies (equality a b) x ↔ (∑ i, (a i : ℝ) * x i) = (b : ℝ) := by
  constructor
  · intro h
    have hu : (∑ i, (a i : ℝ) * x i) ≤ (b : ℝ) :=
      h (Inequality.mk a b) (by simp [equality])
    have hl := h (negative (Inequality.mk a b)) (by simp [equality])
    change (negative (Inequality.mk a b)).value x ≤
      ((negative (Inequality.mk a b)).bound : ℝ) at hl
    rw [negative_value] at hl
    have hl' : -(∑ i, (a i : ℝ) * x i) ≤ -(b : ℝ) := by
      simpa only [negative, Inequality.value, Rat.cast_neg] using hl
    exact le_antisymm hu (neg_le_neg_iff.mp hl')
  · intro h p hp
    have hp' : p = Inequality.mk a b ∨ p = negative (Inequality.mk a b) := by
      simpa [equality] using hp
    rcases hp' with rfl | rfl
    · exact h.le
    · change (negative (Inequality.mk a b)).value x ≤
        ((negative (Inequality.mk a b)).bound : ℝ)
      rw [negative_value]
      simpa only [negative, Inequality.value, Rat.cast_neg] using neg_le_neg h.ge

theorem satisfies_append {n : ℕ} (A B : List (Inequality n)) (x : Fin n → ℝ) :
    Satisfies (A ++ B) x ↔ Satisfies A x ∧ Satisfies B x := by
  constructor
  · intro h
    exact ⟨fun p hp => h p (List.mem_append.mpr (Or.inl hp)),
      fun p hp => h p (List.mem_append.mpr (Or.inr hp))⟩
  · rintro ⟨hA, hB⟩ p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hA p hp
    · exact hB p hp

theorem satisfies_ofFn {n m : ℕ} (p : Fin m → Inequality n) (x : Fin n → ℝ) :
    Satisfies (List.ofFn p) x ↔ ∀ j, (p j).Holds x := by
  simp [Satisfies, List.mem_ofFn]

theorem satisfies_flatten_ofFn {n m : ℕ} (p : Fin m → List (Inequality n))
    (x : Fin n → ℝ) :
    Satisfies (List.ofFn p).flatten x ↔ ∀ j, Satisfies (p j) x := by
  constructor
  · intro h j q hq
    exact h q (List.mem_flatten.mpr ⟨p j, List.mem_ofFn.mpr ⟨j, rfl⟩, hq⟩)
  · intro h q hq
    obtain ⟨L, hL, hqL⟩ := List.mem_flatten.mp hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hL
    exact h j q hqL

theorem value_append {n m : ℕ} (a : Fin n → ℚ) (b : Fin m → ℚ)
    (c : ℚ) (x : Fin n → ℝ) (w : Fin m → ℝ) :
    (Inequality.mk (Fin.append a b) c).value (Fin.append x w) =
      (∑ i, (a i : ℝ) * x i) + ∑ j, (b j : ℝ) * w j := by
  rw [Inequality.value, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Linear inequality requiring the jth barycentric variable to be nonnegative. -/
def nonnegativeConstraint (n : ℕ) {m : ℕ} (j : Fin m) : Inequality (n + m) :=
  ⟨Fin.append (fun _ => 0) (fun k => if k = j then -1 else 0), 0⟩

theorem nonnegativeConstraint_holds (n : ℕ) {m : ℕ} (j : Fin m)
    (x : Fin n → ℝ) (w : Fin m → ℝ) :
    (nonnegativeConstraint n j).Holds (Fin.append x w) ↔ 0 ≤ w j := by
  simp only [Inequality.Holds, nonnegativeConstraint, value_append]
  simp [apply_ite, ite_mul]

/-- Constraints for nonnegative barycentric coordinates of total mass one representing a point. -/
def barycentricSystem {n m : ℕ} (v : Fin m → Fin n → ℚ) : List (Inequality (n + m)) :=
  List.ofFn (nonnegativeConstraint n) ++
    equality (Fin.append (fun _ : Fin n => 0) (fun _ : Fin m => 1)) 1 ++
    (List.ofFn fun i : Fin n =>
      equality (Fin.append (fun k => if k = i then 1 else 0) (fun j => -v j i)) 0).flatten

theorem barycentricSystem_correct {n m : ℕ} (v : Fin m → Fin n → ℚ)
    (x : Fin n → ℝ) (w : Fin m → ℝ) :
    Satisfies (barycentricSystem v) (Fin.append x w) ↔
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
        ∑ j, w j • (fun i => (v j i : ℝ)) = x := by
  rw [barycentricSystem, satisfies_append, satisfies_append, satisfies_ofFn,
    satisfies_equality, satisfies_flatten_ofFn]
  simp only [nonnegativeConstraint_holds]
  have hsum : (∑ k : Fin (n + m),
      ((Fin.append (fun _ : Fin n => (0 : ℚ)) (fun _ : Fin m => 1)) k : ℝ) *
        Fin.append x w k) = ∑ j, w j := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Rat.cast_zero, Rat.cast_one,
      zero_mul, one_mul, Finset.sum_const_zero, zero_add]
  rw [hsum]
  have hcoord : (∀ i : Fin n,
      Satisfies (equality (Fin.append (fun k => if k = i then 1 else 0)
        (fun j => -v j i)) 0) (Fin.append x w)) ↔
      ∑ j, w j • (fun i => (v j i : ℝ)) = x := by
    simp only [satisfies_equality]
    have heval : ∀ i : Fin n,
        (∑ k : Fin (n + m),
          ((Fin.append (fun k => if k = i then (1 : ℚ) else 0) (fun j => -v j i)) k : ℝ) *
            Fin.append x w k) = x i - ∑ j, (v j i : ℝ) * w j := by
      intro i
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, apply_ite, ite_mul,
        Finset.sum_neg_distrib, sub_eq_add_neg]
    simp only [heval, Rat.cast_zero, sub_eq_zero]
    constructor
    · intro h
      funext i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using (h i).symm
    · intro h i
      have hi := congrFun h i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi.symm
  rw [hcoord]
  simp only [Rat.cast_one, and_assoc]

/-- A finite executable rational halfspace representation of the hull. -/
def hullHalfspaces {n m : ℕ} (v : Fin m → Fin n → ℚ) : List (Inequality n) :=
  eliminateSuffix n m (barycentricSystem v)

/-- The computed halfspaces describe the literal real convex hull. -/
theorem hullHalfspaces_correct {n m : ℕ} (v : Fin m → Fin n → ℚ) (x : Fin n → ℝ) :
    Satisfies (hullHalfspaces v) x ↔
      x ∈ convexHull ℝ (range (fun j => fun i => (v j i : ℝ))) := by
  rw [hullHalfspaces, eliminateSuffix_correct, convexHull_range_finiteWeights]
  simp only [Set.mem_ofPred_eq, barycentricSystem_correct]

end VolumePolynomials.RationalElimination

end RationalPolytopeRepresentation

end Papers.HeineShephard
