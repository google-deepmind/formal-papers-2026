/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.ClassicalMerging
public import Papers.arxiv_2611_30220.SubentropySpectrum
import Papers.arxiv_2611_30220.Subadditivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Classical strong subadditivity of subentropy

Theorem 22 of Pratik Patil, *Quantum Subentropy: Subadditivity and Sharp Bounds on
Discrimination Error* (arXiv:2611.30220v1). Adapted from the author's Lean companion.
The middle index is `B`. All three marginals are taken from the same joint table.
-/

public section

noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2611_30220.ClassicalSSA

open Representations

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- The joint marginal of the first and middle labels. -/
@[expose] def marginalAB (p : A × B × C → ℝ) (u : A × B) : ℝ :=
  ∑ k, p (u.1, u.2, k)

/-- The joint marginal of the middle and last labels. -/
@[expose] def marginalBC (p : A × B × C → ℝ) (u : B × C) : ℝ :=
  ∑ i, p (i, u.1, u.2)

/-- The marginal of the middle label. -/
@[expose] def marginalB (p : A × B × C → ℝ) (j : B) : ℝ :=
  ∑ i, ∑ k, p (i, j, k)

/-- Positive joint mass occurs only when the first (respectively last)
label is the selected function of the middle label. -/
@[expose] def determined (p : A × B × C → ℝ) : Prop :=
  (∃ f : B → A, ∀ i j k, 0 < p (i, j, k) → i = f j) ∨
  (∃ g : B → C, ∀ i j k, 0 < p (i, j, k) → k = g j)

private theorem kernel_factors (t : ℝ) (p : A × B × C → ℝ) :
    let q := fun j i k ↦ p (i, j, k)
    kernel t (marginalAB p) = (∏ j, rows t Finset.univ (q j)) ∧
    kernel t (marginalBC p) = (∏ j, cols t Finset.univ (q j)) ∧
    kernel t p = (∏ j, cells t Finset.univ (q j)) ∧
    kernel t (marginalB p) = ∏ j, factor t (mass Finset.univ (q j)) := by
  simp only [kernel, rows, cols, cells, marginalAB, marginalBC, marginalB, mass, rowMass,
    colMass, Fintype.prod_prod_type]
  exact ⟨Finset.prod_comm, trivial, Finset.prod_comm, trivial⟩

/-- The pointwise inequality in Theorem 22 holds for all nonnegative tables and parameters. -/
theorem classical_ssa_kernel (p : A × B × C → ℝ) (hp : ∀ u, 0 ≤ p u) {t : ℝ} (ht : 0 ≤ t) :
    kernel t (marginalAB p) + kernel t (marginalBC p) ≤ kernel t p + kernel t (marginalB p) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [kernel, factor]
  obtain ⟨hx, hy, ha, hd⟩ := kernel_factors t p
  rw [hx, hy, ha, hd]
  exact (slice_product_comparison h _ (fun j i k ↦ hp (i, j, k))).1

omit [Fintype B] in
private theorem select_label [Nonempty A] (q : B → A → C → ℝ) (hq : ∀ j i k, 0 ≤ q j i k) :
    (∀ j, ¬ varies Finset.univ (rowMass (q j))) ↔
      ∃ f : B → A, ∀ j i k, 0 < q j i k → i = f j := by
  classical
  have hpos (j : B) (i : A) : 0 < rowMass (q j) i ↔ ∃ k, 0 < q j i k := by
    constructor
    · intro h
      by_contra! hn
      have hz := Finset.sum_eq_zero (s := Finset.univ) (fun k _ ↦ le_antisymm (hn k) (hq j i k))
      exact h.ne' hz
    · rintro ⟨k, h⟩
      exact h.trans_le (Finset.single_le_sum (fun k _ ↦ hq j i k) (Finset.mem_univ k))
  constructor
  · intro H
    have chooseLabel (j : B) : ∃ i : A, ∀ l k, 0 < q j l k → l = i := by
      by_cases has : ∃ i, 0 < rowMass (q j) i
      · obtain ⟨i, hi⟩ := has
        refine ⟨i, fun l k hk ↦ ?_⟩
        by_contra hn
        exact H j ⟨i, Finset.mem_univ _, l, Finset.mem_univ _, hn, hi, (hpos j l).mpr ⟨k, hk⟩⟩
      · exact ⟨Classical.arbitrary A, fun l k h ↦ False.elim (has ⟨l, (hpos j l).mpr ⟨k, h⟩⟩)⟩
    choose f hf using chooseLabel
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩ j ⟨i, _, l, _, hli, hi, hl⟩
    obtain ⟨k, hk⟩ := (hpos j i).mp hi
    obtain ⟨m, hm⟩ := (hpos j l).mp hl
    exact hli ((hf j l m hm).trans (hf j i k hk).symm)

/-- At every positive t, equality is precisely global determinism on
one side. The nonempty outer alphabets allow total functions on zero slices. -/
theorem classical_ssa_kernel_eq_iff [Nonempty A] [Nonempty C]
    (p : A × B × C → ℝ) (hp : ∀ u, 0 ≤ p u) {t : ℝ} (ht : 0 < t) :
    kernel t (marginalAB p) + kernel t (marginalBC p) = kernel t p + kernel t (marginalB p) ↔
      determined p := by
  obtain ⟨hx, hy, ha, hd⟩ := kernel_factors t p
  rw [hx, hy, ha, hd, (slice_product_comparison ht _ (fun j i k ↦ hp (i, j, k))).2]
  unfold determined
  apply or_congr
  · rw [select_label _ (fun j i k ↦ hp (i, j, k))]
    exact exists_congr fun _ ↦ forall_comm
  · change (∀ j, ¬ varies Finset.univ (rowMass (fun k i ↦ p (i, j, k)))) ↔ _
    rw [select_label _ (fun j k i ↦ hp (i, j, k))]
    apply exists_congr
    intro g
    constructor
    · exact fun h i j k ↦ h j k i
    · exact fun h j k i ↦ h i j k

/-- The determinant subentropy kernel of a diagonal matrix of weights. -/
@[expose] def densityKernel {D : Type*} [Fintype D] [DecidableEq D] (w : D → ℝ) :=
  subentropyKernel (diagonal (fun i ↦ (w i : ℂ)))

/-- The diagonal subentropy kernel equals the difference of the scalar and product kernels. -/
theorem kernel_identity {D : Type*} [Fintype D] [DecidableEq D] (p : D → ℝ)
    {s : ℝ} (hs : 0 < s) : densityKernel p s = 1 / (1 + s⁻¹) - kernel s⁻¹ p := by
  have ratio (x : ℝ) : s / (s + x) = (1 + x * s⁻¹)⁻¹ := by
    rw [show 1 + x * s⁻¹ = (s + x) / s by field_simp]
    simp
  rw [densityKernel, kernel_diagonal p s hs.ne', add_comm (1 : ℝ) s, ratio 1, one_mul]
  simp only [kernel, factor, ratio, one_div]

/-- The diagonal subentropy kernel is integrable for weights in the probability simplex. -/
theorem kernel_integrable {D : Type*} [Fintype D] [DecidableEq D] {p : D → ℝ}
    (hp : p ∈ Set.range (simplexCoordinates D)) : IntegrableOn (densityKernel p) (Ioi 0) :=
  integrable_subentropy_kernel (diagonal_density hp).1 (diagonal_density hp).2

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Theorem 22. Equality in classical strong subadditivity holds exactly when one fixed
outer label is a function of the middle label on the support of the distribution. -/
theorem classical_strong_subadditivity (p : A × B × C → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates _)) :
    classicalSubentropy (marginalB p) + classicalSubentropy p ≤
        classicalSubentropy (marginalAB p) + classicalSubentropy (marginalBC p) ∧
    (classicalSubentropy (marginalB p) + classicalSubentropy p =
        classicalSubentropy (marginalAB p) + classicalSubentropy (marginalBC p) ↔
      determined p) := by
  classical
  obtain ⟨hp₀, hp₁⟩ := mem_simplexWeights.mp hp
  let ab := marginalAB p
  let bc := marginalBC p
  let b := marginalB p
  have ht := hp₁
  simp only [Fintype.sum_prod_type] at ht
  have hab : ab ∈ Set.range (simplexCoordinates _) := by
    apply mem_simplexWeights.mpr
    refine ⟨fun u ↦ Finset.sum_nonneg (fun k _ ↦ hp₀ (u.1, u.2, k)), ?_⟩
    simpa only [ab, marginalAB, Fintype.sum_prod_type] using ht
  have hbc : bc ∈ Set.range (simplexCoordinates _) := by
    apply mem_simplexWeights.mpr
    refine ⟨fun u ↦ Finset.sum_nonneg (fun i _ ↦ hp₀ (i, u.1, u.2)), ?_⟩
    change (∑ u : B × C, ∑ i, p (i, u)) = 1
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hp₁
  have hb : b ∈ Set.range (simplexCoordinates _) := by
    apply mem_simplexWeights.mpr
    refine ⟨fun j ↦ Finset.sum_nonneg (fun i _ ↦
      Finset.sum_nonneg (fun k _ ↦ hp₀ (i, j, k))), ?_⟩
    change (∑ j, ∑ i, ∑ k, p (i, j, k)) = 1
    rw [Finset.sum_comm]
    exact ht
  have hlabels : Nonempty (A × B × C) := by
    by_contra hn
    have := not_nonempty_iff.mp hn
    have hz := hp₁
    simp at hz
  obtain ⟨⟨i, _, k⟩⟩ := hlabels
  have : Nonempty A := ⟨i⟩
  have : Nonempty C := ⟨k⟩
  let f := fun s ↦ densityKernel b s + densityKernel p s
  let g := fun s ↦ densityKernel ab s + densityKernel bc s
  have hf : IntegrableOn f (Ioi 0) := (kernel_integrable hb).add (kernel_integrable hp)
  have hg : IntegrableOn g (Ioi 0) := (kernel_integrable hab).add (kernel_integrable hbc)
  have hpoint (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : f s ≤ g s ∧ (f s = g s ↔ determined p) := by
    dsimp only [f, g, b, ab, bc]
    rw [kernel_identity _ hs, kernel_identity _ hs, kernel_identity _ hs, kernel_identity _ hs]
    have h := classical_ssa_kernel p hp₀ (inv_pos.mpr hs).le
    have he := classical_ssa_kernel_eq_iff p hp₀ (inv_pos.mpr hs)
    refine ⟨by linarith only [h], ?_⟩
    constructor
    · intro eq
      exact he.mp (by linarith only [eq])
    · intro det
      linarith only [he.mpr det]
  have hf' : (∫ s in Ioi (0 : ℝ), f s) = classicalSubentropy b + classicalSubentropy p :=
    integral_add (kernel_integrable hb) (kernel_integrable hp)
  have hg' : (∫ s in Ioi (0 : ℝ), g s) = classicalSubentropy ab + classicalSubentropy bc :=
    integral_add (kernel_integrable hab) (kernel_integrable hbc)
  change classicalSubentropy b + classicalSubentropy p ≤
      classicalSubentropy ab + classicalSubentropy bc ∧
    (classicalSubentropy b + classicalSubentropy p =
      classicalSubentropy ab + classicalSubentropy bc ↔ _)
  rw [← hf', ← hg']
  refine ⟨setIntegral_mono_on hf hg measurableSet_Ioi (fun s hs ↦ (hpoint s hs).1), ?_⟩
  constructor
  · intro he
    by_contra hn
    exact (integral_strict_mono_Ioi hf hg (fun s hs ↦
      lt_of_le_of_ne (hpoint s hs).1 (fun eq ↦ hn ((hpoint s hs).2.mp eq)))).ne he
  · intro h
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ (hpoint s hs).2.mpr h

end Papers.arxiv_2611_30220.ClassicalSSA
