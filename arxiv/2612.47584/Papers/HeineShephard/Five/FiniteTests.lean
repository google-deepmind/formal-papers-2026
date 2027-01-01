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

public import Papers.HeineShephard.Five.Substitution

/-!
# Testing a finite list of support functions

The restrictions of support functions to the rays form a
finite-dimensional space. Choose a basis from the test polytopes.
Signed combinations are handled by moving the negative terms to the
other side and using a polynomial identity on an open set.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials BodySupport Module MvPolynomial Set
open scoped Pointwise

variable {n m d : ℕ} {Q : Fan d} {B : Fin m → Body d}

/-- A test family spanning the given fan. The subtraction of support
functions is expressed as an equality of Minkowski sums. -/
structure Spanning (Q : Fan d) (B : Fin m → Body d) : Prop where
  /-- All the listed polytopes are tests. -/
  test : ∀ i, Q.IsTest (B i)
  /-- All tests are signed combinations of the list. -/
  span : ∀ P : Body d, Q.IsTest P → ∃ a b : Fin m → ℝ,
    (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧ weightedSum B a = P + weightedSum B b

/-- Support values on a list of rays. -/
def Rays.values (D : Rays d) (P : Body d) : Fin D.count → ℝ := fun i => support P (D.u i)

/-- A finite family can be chosen from any class of tests whose support
values span all the support data, in particular from rational tests. -/
theorem exists_spanning {D : Rays d} (hd : Displays Q.body D.u) (S : Set (Body d))
    (ht : ∀ P ∈ S, Q.IsTest P)
    (hs : ∀ P : Body d, Q.IsTest P → D.values P ∈ Submodule.span ℝ (D.values '' S)) :
    ∃ (m : ℕ) (B : Fin m → Body d), m ≤ D.count ∧ (∀ i, B i ∈ S) ∧ Spanning Q B := by
  obtain ⟨V, hV, he, hi⟩ := exists_linearIndependent ℝ (D.values '' S)
  let : Finite V := hi.finite
  let : Fintype V := Fintype.ofFinite V
  let m := Fintype.card V
  let e : Fin m ≃ V := (Fintype.equivFin V).symm
  choose B hB hb using fun i => hV (e i).property
  have hm : m ≤ D.count := by simpa [m] using hi.fintype_card_le_finrank
  have hv : Set.range (D.values ∘ B) = V := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      rw [Function.comp_apply, hb i]
      exact (e i).property
    · intro hx
      obtain ⟨i, he'⟩ := e.surjective ⟨x, hx⟩
      exact ⟨i, (hb i).trans (congrArg Subtype.val he')⟩
  have htest (i) := ht (B i) (hB i)
  refine ⟨m, B, hm, hB, htest, fun P hp => ?_⟩
  have hh : D.values P ∈ Submodule.span ℝ (Set.range (D.values ∘ B)) := by
    rw [hv, he]
    exact hs P hp
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hh
  let b := fun i => max 0 (-a i)
  have hb' (i) : 0 ≤ b i := le_max_left _ _
  have ha' (i) : 0 ≤ a i + b i := neg_le_iff_add_nonneg'.mp (le_max_right _ _)
  refine ⟨fun i => a i + b i, b, ha', hb', ConvexBody.ext ?_⟩
  have hg (j) :
      support (weightedSum B (fun i => a i + b i)) (D.u j) =
        support (P + weightedSum B b) (D.u j) := by
    have heq : ∑ i, a i * support (B i) (D.u j) = support P (D.u j) := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        Rays.values] using congrFun ha j
    rw [BodySupport.support_add, support_weighted B ha', support_weighted B hb']
    simp only [add_mul, Finset.sum_add_distrib, heq]
  ext x
  change x ∈ weightedSum B (fun i => a i + b i) ↔ x ∈ P + weightedSum B b
  rw [hd.of_test (Fan.IsTest.weighted htest ha') x,
    hd.of_test (hp.add (Fan.IsTest.weighted htest hb')) x]
  simp only [hg]

theorem Fan.exists_spanning (Q : Fan d) {D : Rays d} (hd : Displays Q.body D.u) :
    ∃ (m : ℕ) (B : Fin m → Body d), m ≤ D.count ∧ Spanning Q B := by
  obtain ⟨m, B, hm, _, hB⟩ := Comparison.exists_spanning hd {P | Q.IsTest P}
    (fun _ hp => hp) (fun P hp => Submodule.subset_span (mem_image_of_mem _ hp))
  exact ⟨m, B, hm, hB⟩

private theorem combination {P : Body d} {a b : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (he : weightedSum B a = P + weightedSum B b)
    {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) :
    ∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧ r • P + t • weightedSum B b = weightedSum B y := by
  have hu := sub_nonneg.mpr ht
  refine ⟨fun i => r * a i + (t - r) * b i, fun i =>
    add_nonneg (mul_nonneg hr (ha i)) (mul_nonneg hu (hb i)), ?_⟩
  calc
    _ = r • weightedSum B a + (t - r) • weightedSum B b := by
      rw [he, smul_add, add_assoc, ← body_add_smul _ hr hu, add_sub_cancel]
    _ = _ := by
      rw [weightedSum, weightedSum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [smul_smul, smul_smul, body_add_smul _ (mul_nonneg hr (ha i)) (mul_nonneg hu (hb i))]

/-- §5.3. After the list B is fixed, integer substitutions suffice even
for tests whose support functions require negative coefficients. -/
theorem Spanning.matches (hB : Spanning Q B)
    {K : Fin n → Body d} {c : Coefficients n d} {A : Atoms Q n} (h : SamplesMatch K c A B)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {P : Body d} (hp : Q.IsTest P) :
    Matches K c A x P := by
  obtain ⟨a, b, ha, hb, he⟩ := hB.span P hp
  let T := ![P, weightedSum B b]
  have hz : discrepancy K c A T = 0 := by
    let j : Fin (n + 2) := Fin.natAdd n 1
    let U : Fin (n + 2) → Set ℝ := fun i => if i = j then Ici 1 else Icc 0 1
    apply MvPolynomial.funext_set U
    · intro i
      unfold U
      split
      · exact Ici_infinite _
      · exact Icc_infinite zero_lt_one
    intro z hu
    have hpos (i) : 0 ≤ z i := by
      have hi : z i ∈ U i := hu i (Set.mem_univ _)
      unfold U at hi
      split at hi
      · exact zero_le_one.trans hi
      · exact hi.1
    have h0 : z (Fin.natAdd n 0) ≤ 1 := by
      have hi : z (Fin.natAdd n 0) ∈ U (Fin.natAdd n 0) := hu _ (Set.mem_univ _)
      have hn : Fin.natAdd n (0 : Fin 2) ≠ j := by simp [j]
      unfold U at hi
      rw [ite_eq_right hn] at hi
      exact hi.2
    have h1 : 1 ≤ z j := by
      have hi : z j ∈ U j := hu j (Set.mem_univ _)
      simpa only [U, ite_eq_left rfl, mem_Ici] using hi
    obtain ⟨y, hy, hey⟩ := combination ha hb he (hpos _) (h0.trans h1)
    rw [map_zero, discrepancy_zero K c A T hpos]
    unfold weightedSum
    simp only [Fin.sum_univ_two, T, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hey]
    exact h.extend (fun i => hpos _) hy
  have hy : ∀ i, 0 ≤ (![1, 0] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> simp
  simpa [T, weightedSum, Fin.sum_univ_two] using matches_of_zero K c A T hz hx hy

theorem Spanning.hasComparison_iff (hB : Spanning Q B)
    (K : Fin n → Body d) (c : Coefficients n d) :
    HasComparison Q K c ↔ ∃ A : Atoms Q n, InCones Q A ∧ SamplesMatch K c A B := by
  refine ⟨?_, fun ⟨A, hA, h⟩ => ⟨A, hA, fun x hx P hp => hB.matches h hx hp⟩⟩
  rintro ⟨A, hA, he⟩
  exact ⟨A, hA, fun _ _ => he _ (fun _ => Nat.cast_nonneg _) _
    (Fan.IsTest.weighted hB.test (fun _ => Nat.cast_nonneg _))⟩

end Papers.HeineShephard.Comparison

end
