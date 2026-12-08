/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.QuadraticDiscrimination

/-!
# Pointwise sharpness of the quadratic lower bound

The extremal priors in Section 6.1 of arXiv:2611.30220v1 attain every feasible statistic
when the signals are identical and pure. Adapted from the author's Lean companion.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Quadratic

open Matrix Set
open scoped BigOperators ComplexOrder

variable {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

/-- Subnormalized copies of the same pure basis state. -/
@[expose] def identicalPure (w : X → ℝ) (b : B) (x : X) : Matrix B B ℂ :=
  w x • QuantumCounterexample.basisProjector b

private theorem pointer_trace (b : B) : (QuantumCounterexample.basisProjector b).trace = 1 := by
  simp [QuantumCounterexample.basisProjector, Matrix.trace]

private theorem pointer_square (b : B) : QuantumCounterexample.basisProjector b *
    QuantumCounterexample.basisProjector b = QuantumCounterexample.basisProjector b := by
  unfold QuantumCounterexample.basisProjector
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg diagonal
  funext j
  by_cases h : j = b <;> simp [h]

omit [Fintype X] [DecidableEq X] in
theorem identicalPure_trace (w : X → ℝ) (b : B) (x : X) :
    ((identicalPure w b x).trace).re = w x := by
  simp [identicalPure, Matrix.trace_smul, pointer_trace]

omit [Fintype X] [DecidableEq X] [Fintype B] in
theorem identicalPure_pos (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (b : B) (x : X) :
    (identicalPure w b x).PosSemidef := by
  apply Matrix.PosSemidef.smul _ (hw x)
  apply Matrix.PosSemidef.diagonal
  intro j
  by_cases h : j = b <;> simp [h]

theorem identicalPure_statistic (w : X → ℝ) (hs : ∑ x, w x = 1) (b : B) :
    statistic (identicalPure w b) = collisionGap w := by
  have ho (x z : X) : overlap (identicalPure w b) x z = w x * w z := by
    simp [overlap, identicalPure, pointer_square, Matrix.trace_smul, pointer_trace, mul_comm]
  rw [statistic_eq_overlaps]
  simp only [ho]
  rw [distinct_sum (fun x z ↦ w x * w z)]
  simp only [← Finset.mul_sum, hs, mul_one, ← sq, collisionGap]

private theorem sum_one_distinguished (m : ℕ) (hn : Fintype.card X = m + 2) (i : X) (a b : ℝ) :
    (∑ x : X, if x = i then a else b) = a + (m + 1 : ℝ) * b := by
  let s := Finset.univ.erase i
  have hcard : (s.card : ℝ) = (m : ℝ) + 1 := by simp [s, Finset.card_erase_of_mem, hn]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have h : (∑ x ∈ s, if x = i then a else b) = ∑ _x ∈ s, b := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [(Finset.mem_erase.mp hx).1]
  change (∑ x ∈ s, if x = i then a else b) + _ = _
  rw [h]
  simp [hcard, add_comm]

/-- Every feasible statistic is attained in every positive signal dimension.
The distinguished prior is `1-e` and the other `m+1` priors equal `e/(m+1)`. -/
theorem quadratic_attainment [Nonempty B] (m : ℕ) (hn : Fintype.card X = m + 2)
    (s : ℝ) (hs : s ∈ Icc 0 (radius m / 2)) :
    ∃ (w : X → ℝ) (i : X) (b : B), (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = 1 ∧
      (∀ x, w x = if x = i then 1 - inverse m s else inverse m s / (m + 1)) ∧
      statistic (identicalPure w b) = s ∧ optimalError (identicalPure w b) = inverse m s := by
  let e := inverse m s
  obtain ⟨he, hval⟩ := inverse_spec m s hs
  have hX : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  let i : X := Classical.choice hX
  let b : B := Classical.arbitrary B
  let w (x : X) : ℝ := if x = i then 1 - e else e / (m + 1)
  have hr : radius m ≤ 1 := by unfold radius; exact (div_le_one (by positivity)).2 (by linarith)
  have hw (x : X) : 0 ≤ w x := by
    by_cases h : x = i
    · simpa [w, h] using sub_nonneg.mpr (he.2.trans hr)
    · simpa [w, h] using div_nonneg he.1 (show 0 ≤ (m : ℝ) + 1 by positivity)
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hsum : ∑ x, w x = 1 := by
    rw [show (∑ x, w x) = _ from sum_one_distinguished m hn i _ _]
    field_simp
    ring
  have hsq (x : X) : w x ^ 2 = if x = i then (1 - e) ^ 2 else (e / (m + 1)) ^ 2 := by
    by_cases h : x = i <;> simp [w, h]
  have hc : statistic (identicalPure w b) = s := by
    rw [identicalPure_statistic _ hsum, ← hval, curve_formula]
    unfold collisionGap
    simp_rw [hsq]
    rw [sum_one_distinguished m hn i]
    change _ = e - ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1)) * e ^ 2
    field_simp
    ring
  let A := identicalPure w b
  have hA x : (A x).PosSemidef := identicalPure_pos w hw b x
  have ht : (∑ x, (A x).trace.re) = 1 := by simpa only [A, identicalPure_trace] using hsum
  have hlow := (optimal_error_bound m hn A hA ht).2.2
  rw [show statistic A = s from hc] at hlow
  refine ⟨w, i, b, hw, hsum, fun _ ↦ rfl, hc, le_antisymm ?_ hlow⟩
  have hbd : BddBelow (errors A) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, M, g, hp, rfl⟩
    have hu := finite_error_bound m hn A hA ht M hp g
    have hz := (optimal_error_bound m hn A hA ht).1
    exact hz.trans (hu.trans (sub_le_self _ (div_nonneg (sq_nonneg _)
      (mul_nonneg (by norm_num) (radius_pos m).le))))
  have hx := csInf_le hbd (constant_guess_mem A i)
  simpa [A, identicalPure_trace, w, e, optimalError] using hx

/-- Proposition 24. For any finite CQ ensemble with at least two labels, the difference
of purities bounds the optimal error by the increasing inverse of the quadratic curve.
At each feasible value identical pure signals attain the bound in the same signal space. -/
theorem complementary_quadratic_bound (m : ℕ) (hn : Fintype.card X = m + 2)
    (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef) (ht : ∑ x, (A x).trace.re = 1) :
    (0 ≤ statistic A ∧ statistic A ≤ curve m (optimalError A) ∧
      inverse m (statistic A) ≤ optimalError A) ∧
    ∀ s ∈ Icc 0 (radius m / 2), ∃ (w : X → ℝ) (b : B), (∀ x, 0 ≤ w x) ∧
      (∑ x, w x) = 1 ∧ statistic (identicalPure w b) = s ∧
        optimalError (identicalPure w b) = inverse m s := by
  have : Nonempty B := by
    by_contra h
    have : IsEmpty B := not_nonempty_iff.mp h
    simp [Matrix.trace] at ht
  refine ⟨optimal_error_bound m hn A hA ht, ?_⟩
  intro s hs
  obtain ⟨w, _, b, hw, hsum, _, hc, he⟩ := quadratic_attainment (B := B) m hn s hs
  exact ⟨w, b, hw, hsum, hc, he⟩

end Papers.arxiv_2611_30220.Quadratic
