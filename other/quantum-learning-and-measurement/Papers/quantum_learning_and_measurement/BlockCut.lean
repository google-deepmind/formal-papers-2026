/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.BlockSwap
public import Papers.quantum_learning_and_measurement.BlockSpectrum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A branchwise bound for an arbitrary recorded delivery order

The chosen eigenbasis and projector can vary with the entire outcome.
First orient the symmetric Gram sum by the order of the final outputs.
Only after applying the exchange identity do we estimate the cross term.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

variable {d D I A : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [CStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]

variable [Fintype I]

/-- Final-output delivery times. Ties have already been resolved. -/
structure OrderOf (I : Type*) where
  /-- `OrderOf.time` has type `I → ℕ`. -/
  time : I → ℕ
  /-- `OrderOf.distinct` has type `Function.Injective time`. -/
  distinct : Function.Injective time

/-- `later` is given by `univ.filter fun j => o.time i < o.time j`. -/
def later (o : OrderOf I) (i : I) : Finset I := univ.filter fun j => o.time i < o.time j

@[simp] theorem mem_later {o : OrderOf I} {i j : I} :
    j ∈ later o i ↔ o.time i < o.time j := by simp [later]

theorem later_ne {o : OrderOf I} {i j : I} (h : j ∈ later o i) : i ≠ j := by
  intro h'
  subst j
  exact lt_irrefl _ (mem_later.mp h)

theorem oriented_sum (o : OrderOf I) (f : I → I → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = (∑ i, f i i) + 2 * ∑ i, ∑ j ∈ later o i, f i j := by
  classical
  have key (i j : I) : f i j = (if i = j then f i i else 0) +
      (if o.time i < o.time j then f i j else 0) +
      (if o.time j < o.time i then f j i else 0) := by
    rcases lt_trichotomy (o.time i) (o.time j) with h | h | h
    · simp [h, ne_of_apply_ne o.time h.ne, not_lt_of_ge h.le]
    · rw [o.distinct h]
      simp
    · simp [h, ne_of_apply_ne o.time h.ne.symm, not_lt_of_ge h.le, hf i j]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [key i j]
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, later, sum_filter]
  rw [sum_comm (f := fun i j => if o.time j < o.time i then f j i else 0)]
  ring

variable (m : Model D d) (w : Wires I D A) (o : OrderOf I) (ψ : State A)

/-- The branch-dependent sum of swaps needed in the causal estimate. -/
def V (i : I) : A := ∑ j ∈ later o i, swap m w i j

omit [PartialOrder A] [StarOrderedRing A] in
theorem V_self (i : I) : IsSelfAdjoint (V m w o i) := by
  unfold IsSelfAdjoint V
  rw [star_sum]
  exact sum_congr rfl fun _ hj => star_swap m w (later_ne hj)

/-- `gram` is given by `∑ b, ψ.R (star (w.put i (m.tangent (U * e a b))) * w.put j (m.tangent (U *
e a b)))`. -/
def gram (U : Mat d) (a : d) (i j : I) : ℝ :=
  ∑ b, ψ.R (star (w.put i (m.tangent (U * e a b))) * w.put j (m.tangent (U * e a b)))

omit [Fintype I] in
theorem gram_symm (U : Mat d) (a : d) (i j : I) :
    gram m w ψ U a i j = gram m w ψ U a j i := by
  refine sum_congr rfl fun b _ => ?_
  rw [← ψ.R_star, star_mul, star_star]

omit [Fintype I] in
theorem gram_off (U : Mat d) (a : d) {i j : I} (h : i ≠ j) :
    gram m w ψ U a i j =
      ψ.R (swap m w i j * w.put i (m.transfer (U * e a a * star U))) := by
  rw [gram, ← map_sum, exchange m w h]

variable {m w ψ} (s : Resolution (score m w ψ))

/-- Conditional second-moment bound on one column. -/
theorem column_gram (a : d) :
    s.ev a ^ 2 ≤ ∑ i, ∑ j, gram m w ψ s.U a i j := by
  rw [score_column s a]
  simp only [moment_apply]
  apply (sum_le_sum fun b _ => ψ.jensen (∑ i, w.put i (m.tangent (s.U * e a b)))).trans
  simp only [star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum, gram]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)

theorem column_cut (a : d) :
    s.ev a ^ 2 ≤ 4 * (Fintype.card I : ℝ) +
      2 * ∑ i, ψ.R (V m w o i * w.put i (m.transfer (s.U * e a a * star s.U))) := by
  apply (column_gram s a).trans
  rw [oriented_sum o _ (gram_symm m w ψ s.U a)]
  apply add_le_add
  · calc
      _ ≤ ∑ _ : I, (4 : ℝ) := sum_le_sum fun i _ => diagonal_cost m w ψ i _ s.left a
      _ = _ := by simp [mul_comm]
  · apply le_of_eq
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [V, Finset.sum_mul, map_sum]
    exact sum_congr rfl fun _ hj => gram_off m w ψ s.U a (later_ne hj)

/-- Summing selected columns makes a single projection on the first site. -/
theorem cutblock (u : Finset d) :
    (∑ a ∈ u, s.ev a ^ 2) ≤
      (u.card : ℝ) * (4 * Fintype.card I) +
        2 * ∑ i, ψ.R (V m w o i * w.put i (m.transfer (s.cut u))) := by
  apply (sum_le_sum fun a _ => column_cut o s a).trans
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum, sum_comm]
  simp only [s.cut_sum u, map_sum, Finset.mul_sum, le_refl]

private theorem kept_card (r : ℝ) (hr : r = Fintype.card I) (hrp : 0 < r) :
    ((univ.filter fun a => Real.sqrt r < |s.ev a|).card : ℝ) ≤ 2 * Real.sqrt r := by
  let u := univ.filter fun a => Real.sqrt r < |s.ev a|
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hrp
  apply le_of_mul_le_mul_right _ hs
  calc
    _ = ∑ _ ∈ u, Real.sqrt r := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ u, |s.ev a| := sum_le_sum fun _ ha => (mem_filter.mp ha).2.le
    _ ≤ ∑ a, |s.ev a| := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
    _ ≤ 2 * Fintype.card I := score_mass s
    _ = 2 * Real.sqrt r * Real.sqrt r := by rw [mul_assoc, ← sq, Real.sq_sqrt hrp.le, hr]

private theorem discard_cost (r : ℝ) (hr : r = Fintype.card I) :
    (∑ a, s.ev a ^ 2) ≤ 2 * r * Real.sqrt r +
      ∑ a ∈ univ.filter (fun a => Real.sqrt r < |s.ev a|), s.ev a ^ 2 := by
  rw [← sum_filter_add_sum_filter_not _ (fun a => Real.sqrt r < |s.ev a|), add_comm]
  apply add_le_add_left
  calc
    _ ≤ ∑ a ∈ univ.filter (fun a => ¬ Real.sqrt r < |s.ev a|), |s.ev a| * Real.sqrt r := by
      refine sum_le_sum fun a ha => ?_
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt (mem_filter.mp ha).2) (abs_nonneg _)
    _ ≤ ∑ a, |s.ev a| * Real.sqrt r :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [← Finset.sum_mul, hr]
      exact mul_le_mul_of_nonneg_right (score_mass s) (Real.sqrt_nonneg _)

include s in
theorem branch_cut [Nonempty I] (r : ℝ) (hr : r = Fintype.card I) :
    ∃ P : Mat d, IsStarProjection P ∧
      (Matrix.trace (score m w ψ * score m w ψ)).re ≤
        10 * r * Real.sqrt r + 2 * ∑ i, ψ.R (V m w o i * w.put i (m.transfer P)) := by
  let u := univ.filter fun a => Real.sqrt r < |s.ev a|
  have hrp : 0 < r := hr.symm ▸ (by positivity : 0 < (Fintype.card I : ℝ))
  refine ⟨s.cut u, s.cut_projection u, ?_⟩
  rw [s.square_trace]
  apply (discard_cost s r hr).trans
  have h := cutblock o s u
  rw [← hr] at h
  have hc : (u.card : ℝ) ≤ 2 * Real.sqrt r := kept_card s r hr hrp
  linarith only [h, mul_le_mul_of_nonneg_right hc (show 0 ≤ 4 * r by positivity)]

variable (m w ψ)

/-- Uniform scaled branch estimate. The only remaining branch-dependent terms
on the right are the second moments of the causally oriented swap sums. -/
theorem branch_estimate [Nonempty I] (r : ℝ) (hr : r = Fintype.card I) :
    2 * Real.sqrt r * (Matrix.trace (score m w ψ * score m w ψ)).re ≤
      32 * r ^ 2 + ∑ i, ψ.R (V m w o i * V m w o i) := by
  have hrp : 0 < r := hr.symm ▸ (by positivity : 0 < (Fintype.card I : ℝ))
  let s := Resolution.ofHermitian (score_hermitian m w ψ)
  obtain ⟨P, hp, h⟩ := branch_cut o s r hr
  let t := 2 * Real.sqrt r
  have ht : 0 ≤ t := by unfold t; positivity
  have hy (i : I) : ‖w.put i (m.transfer P)‖ ^ 2 ≤ 3 := by
    apply le_trans _ (m.norm_transfer_sq hp)
    exact pow_le_pow_left₀ (norm_nonneg _) (NonUnitalStarAlgHom.norm_apply_le _ _) 2
  have hb := sum_le_sum (s := univ) fun i _ => ψ.young t ht (V_self m w o i) (hy i)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← hr, ← Finset.mul_sum,
    ← Finset.mul_sum] at hb
  apply (mul_le_mul_of_nonneg_left h ht).trans
  unfold t at hb ht ⊢
  linarith only [hb, congrArg (fun x => x * r) (Real.sq_sqrt hrp.le)]


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
