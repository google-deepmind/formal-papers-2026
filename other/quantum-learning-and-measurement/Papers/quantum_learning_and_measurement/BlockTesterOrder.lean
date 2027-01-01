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

public import Papers.quantum_learning_and_measurement.BlockTraceTests
public import Papers.quantum_learning_and_measurement.BlockDeterministic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The order bound on a tester's total effect

The identity process is deterministic, so a normalized tester has total
effect of trace one. Every positive matrix of trace at most one lies in
the operator interval [0,I]. This yields finite strategy norms without
compactness assumptions.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

variable {D Ω : Type*} [Fintype D] [DecidableEq D] [Fintype Ω] {X : Mat D}

theorem trace_le_one {E : Mat D} (hp : 0 ≤ E) (ht : (Matrix.trace E).re ≤ 1) :
    E ≤ 1 := by
  let s := Resolution.ofHermitian hp.isSelfAdjoint.isHermitian
  let b := fun i => (s.ev i : ℂ)
  have hs : s.rotate b = E := by
    rw [Resolution.rotate]
    change s.U * diagonal (fun i => (s.ev i : ℂ)) * star s.U = E
    rw [← s.eig, mul_assoc, s.right, mul_one]
  have he (i : D) : 0 ≤ s.ev i :=
    (Matrix.nonneg_iff_posSemidef.mp hp).eigenvalues_nonneg i
  have hsum : ∑ i, s.ev i ≤ 1 := by
    have hh := traceNorm_eq hp.isSelfAdjoint s
    simp only [traceNorm, CFC.abs_of_nonneg E hp, abs_of_nonneg (he _)] at hh
    exact hh.symm.le.trans ht
  have h₁ (i : D) : s.ev i ≤ 1 :=
    (single_le_sum (f := s.ev) (fun j _ => he j) (mem_univ i)).trans hsum
  have hd : 0 ≤ (fun i => (1 : ℂ) - b i) := fun i => by
    change (0 : ℂ) ≤ 1 - b i
    apply sub_nonneg.mpr
    simp [b, Complex.le_def, h₁]
  have ha : s.rotate (fun i => 1 - b i) = 1 - E := by
    have h₀ : s.rotate (fun _ => 1) = 1 := by
      rw [Resolution.rotate, diagonal_one, mul_one, s.right]
    exact (show s.rotate (fun i => 1 - b i) = s.rotate (fun _ => 1) - s.rotate b from by
      simp only [Resolution.rotate, ← sub_mul, ← mul_sub, diagonal_sub]).trans
        (congrArg₂ (· - ·) h₀ hs)
  rw [← sub_nonneg, ← ha]
  exact ((Matrix.PosSemidef.diagonal hd).mul_mul_conjTranspose_same s.U).nonneg

theorem sub_contraction {E F : Mat D} (he : 0 ≤ E) (hf : 0 ≤ F) (h : E + F ≤ 1) :
    ‖E - F‖ ≤ 1 := by
  apply interval_contraction
  · have h₀ := (le_add_of_nonneg_left he).trans h
    exact (neg_le_neg h₀).trans (neg_le_sub_iff_le_add.mpr (by simpa using he))
  · exact (sub_le_self _ hf).trans ((le_add_of_nonneg_right hf).trans h)

theorem sum_bound {E F : Mat D} (he : 0 ≤ E) (hf : 0 ≤ F) (h : E + F ≤ 1) (X : Mat D) :
    |pair E X| + |pair F X| ≤ traceNorm X := by
  have h₁ : ‖E + F‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (add_nonneg he hf)).mpr h
  have h₂ := sub_contraction he hf h
  have hp : pair (E + F) X = pair E X + pair F X := by
    rw [pair, add_mul, trace_add, Complex.add_re, pair, pair]
  have hn (K : Mat D) : pair (-K) X = -pair K X := by
    rw [pair, neg_mul, trace_neg, Complex.neg_re, pair]
  rcases le_total 0 (pair E X) with hE | hE <;>
    rcases le_total 0 (pair F X) with hF | hF
  · rw [abs_of_nonneg hE, abs_of_nonneg hF, ← hp]
    exact trace_dual_bound _ h₁
  · rw [abs_of_nonneg hE, abs_of_nonpos hF, ← sub_eq_add_neg, ← pair_sub_left]
    exact trace_dual_bound _ h₂
  · rw [abs_of_nonpos hE, abs_of_nonneg hF, add_comm, ← sub_eq_add_neg, ← neg_sub, ← pair_sub_left,
      ← hn]
    exact trace_dual_bound _ (by rwa [norm_neg])
  · rw [abs_of_nonpos hE, abs_of_nonpos hF, ← neg_add, ← hp, ← hn]
    exact trace_dual_bound _ (by rwa [norm_neg])

end Lower


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
