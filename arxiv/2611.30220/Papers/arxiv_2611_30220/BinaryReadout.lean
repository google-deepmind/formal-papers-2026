/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CounterexampleState
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Binary discrimination for the measurement example in Section 5

Adapted from the author's Lean companion for arXiv:2611.30220v1. The two signal matrices
include their priors. Finite measurements may have any number of outcomes and any decoding
to the two guesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.QuantumCounterexample

open Matrix Set
open scoped BigOperators ComplexOrder

variable {D Y : Type*} [Fintype D] [DecidableEq D] [Fintype Y]

/-- A finite family of positive semidefinite effects summing to the identity. -/
@[expose] def IsPOVM (M : Y → Matrix D D ℂ) : Prop :=
  (∀ y, (M y).PosSemidef) ∧ ∑ y, M y = 1

/-- Success probability when the outcome `y` is decoded as `g y`.
Each matrix `W a` is the state for label `a` multiplied by its prior. -/
@[expose] def readoutSuccess (W : Bit → Matrix D D ℂ) (M : Y → Matrix D D ℂ) (g : Y → Bit) : ℝ :=
  ∑ y, ((M y * W (g y)).trace).re

/-- The optimal guessing probability over finite POVMs and binary decision rules.
We number the outcomes of each finite measurement from zero. -/
@[expose] def optimalGuess (W : Bit → Matrix D D ℂ) : ℝ :=
  sSup {p : ℝ | ∃ (n : ℕ) (M : Fin n → Matrix D D ℂ) (g : Fin n → Bit),
    IsPOVM M ∧ readoutSuccess W M g = p}

/-- Read a binary function of the computational basis outcome. -/
@[expose] def basisReadout (read : D → Bit) (a : Bit) : Matrix D D ℂ :=
  diagonal (fun i ↦ if read i = a then 1 else 0)

omit [Fintype D] in
/-- The two coarse-grained computational basis projections form a POVM. -/
theorem basisReadout_isPOVM (read : D → Bit) : IsPOVM (basisReadout read) := by
  constructor
  · intro a
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases hi : read i = a <;> simp [hi]
  · rw [Fin.sum_univ_two]
    ext i j
    by_cases hij : i = j
    · subst j
      have h (x : Bit) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
      rcases h (read i) with hi | hi <;> simp [basisReadout, hi]
    · simp [basisReadout, hij]

/-- The rank-one projection onto a specified basis vector. -/
@[expose] def basisProjector (u : D) : Matrix D D ℂ := diagonal (fun i ↦ if i = u then 1 else 0)

private theorem trace_projector (M : Matrix D D ℂ) (u : D) :
    (M * basisProjector u).trace = M u u := by
  simp [Matrix.trace, basisProjector, Matrix.mul_diagonal]

private theorem success_binary (W M : Bit → Matrix D D ℂ) (u v : D)
    (ht : (W 1).trace = 1 / 2)
    (hd : W 0 - W 1 = (3 / 10 : ℂ) • (basisProjector u - basisProjector v))
    (hs : ∑ x, M x = 1) :
    readoutSuccess W M id = 1 / 2 + 3 / 10 * ((M 0 u u).re - (M 0 v v).re) := by
  rw [Fin.sum_univ_two] at hs
  have hm : M 1 = 1 - M 0 := by rw [← hs]; abel
  have h : (M 0 * W 0).trace + (M 1 * W 1).trace =
      1 / 2 + (3 / 10 : ℂ) * (M 0 u u - M 0 v v) := by
    rw [hm, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, ht,
      show ∀ a b : ℂ, a + (1 / 2 - b) = 1 / 2 + (a - b) by intros; ring,
      ← Matrix.trace_sub, ← Matrix.mul_sub, hd, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.mul_sub, Matrix.trace_sub, trace_projector, trace_projector, smul_eq_mul]
  have hr := congrArg Complex.re h
  simpa [readoutSuccess, Fin.sum_univ_two, Complex.mul_re] using hr

/-- Every finite measurement and decoding obeys the same bound as a binary POVM:
sum the effects of all outcomes decoded to the same label. -/
theorem finite_readout_le (W : Bit → Matrix D D ℂ) (u v : D)
    (ht : (W 1).trace = 1 / 2)
    (hd : W 0 - W 1 = (3 / 10 : ℂ) • (basisProjector u - basisProjector v))
    (M : Y → Matrix D D ℂ) (g : Y → Bit) (hM : IsPOVM M) :
    readoutSuccess W M g ≤ 4 / 5 := by
  classical
  let E (a : Bit) := ∑ y ∈ Finset.univ.filter (fun i ↦ g i = a), M y
  have hs : ∑ a, E a = 1 := (Finset.sum_fiberwise Finset.univ g M).trans hM.2
  have hp (a : Bit) : (E a).PosSemidef := Matrix.posSemidef_sum _ (fun y _ ↦ hM.1 y)
  have he : readoutSuccess W E id = readoutSuccess W M g := by
    unfold readoutSuccess
    rw [← Finset.sum_fiberwise Finset.univ g (fun y ↦ (M y * W (g y)).trace.re)]
    apply Finset.sum_congr rfl
    intro a _
    simp only [E, id_eq, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro y hy
    rw [(Finset.mem_filter.mp hy).2]
  rw [← he, success_binary W E u v ht hd hs]
  have hz (a : Bit) (i : D) : 0 ≤ (E a i i).re :=
    (RCLike.nonneg_iff.mp ((hp a).diag_nonneg (i := i))).1
  rw [Fin.sum_univ_two] at hs
  have hnorm := congrArg (fun N : Matrix D D ℂ ↦ (N u u).re) hs
  simp only [Matrix.add_apply, Complex.add_re, Matrix.one_apply_eq, Complex.one_re] at hnorm
  linarith [hz 1 u, hz 0 v]

/-- A basis readout distinguishing the positive and negative coordinates of the
weighted difference attains the optimum for this pair of equal priors and weights. -/
theorem optimal_basis_readout (W : Bit → Matrix D D ℂ) (u v : D)
    (ht : (W 1).trace = 1 / 2)
    (hd : W 0 - W 1 = (3 / 10 : ℂ) • (basisProjector u - basisProjector v))
    (read : D → Bit) (hu : read u = 0) (hv : read v = 1) :
    readoutSuccess W (basisReadout read) id = 4 / 5 ∧ optimalGuess W = 4 / 5 := by
  have hM := basisReadout_isPOVM read
  have att : readoutSuccess W (basisReadout read) id = 4 / 5 := by
    rw [success_binary W _ u v ht hd hM.2]
    norm_num [basisReadout, hu, hv]
  refine ⟨att, IsGreatest.csSup_eq ⟨⟨2, basisReadout read, id, hM, att⟩, ?_⟩⟩
  rintro _ ⟨n, M, g, h, rfl⟩
  exact finite_readout_le W u v ht hd M g h

end Papers.arxiv_2611_30220.QuantumCounterexample
