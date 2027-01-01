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

public import Papers.quantum_learning_and_measurement.BlockPolar

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Full trace-norm testing converse

An arbitrary matrix estimate, including a non-Hermitian one, which is
accurate in trace norm passes every finite POVM test in real trace pairing.
On Hermitian output differences the binary and trace-norm criteria agree
exactly. No rank or invertibility hypotheses are used.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

variable {D Ω : Type*} [Fintype D] [DecidableEq D] [Fintype Ω] {X : Mat D}

theorem interval_contraction {K : Mat D} (hl : -1 ≤ K) (hu : K ≤ 1) : ‖K‖ ≤ 1 := by
  have h₁ := neg_le_iff_add_nonneg'.mp hl
  have h₂ := sub_nonneg.mpr hu
  have hs : IsSelfAdjoint K := by
    simpa only [add_sub_cancel_left] using
      ((IsSelfAdjoint.of_nonneg h₁).sub (IsSelfAdjoint.one (Mat D)))
  have hc : Commute (1 + K) (1 - K) :=
    (Commute.one_left _).add_left ((Commute.one_right K).sub_right (Commute.refl K))
  have hp := hc.mul_nonneg h₁ h₂
  rw [← (Commute.one_left K).mul_self_sub_mul_self_eq, one_mul, sub_nonneg] at hp
  exact norm_contraction (by rwa [hs.star_eq])

theorem povm_trace_bound (X : Mat D) (F : Ω → Mat D) (hf : ∀ y, 0 ≤ F y)
    (ht : ∑ y, F y = 1) : ∑ y, |pair (F y) X| ≤ traceNorm X := by
  let G := fun y => if 0 ≤ pair (F y) X then F y else -F y
  have hu : ∑ y, G y ≤ 1 := by
    rw [← ht]
    refine sum_le_sum fun y _ => ?_
    unfold G
    split
    · exact le_rfl
    · exact (neg_nonpos.mpr (hf y)).trans (hf y)
  have hl : -1 ≤ ∑ y, G y := by
    rw [← ht, ← sum_neg_distrib]
    refine sum_le_sum fun y _ => ?_
    unfold G
    split
    · exact (neg_nonpos.mpr (hf y)).trans (hf y)
    · exact le_rfl
  have he : pair (∑ y, G y) X = ∑ y, |pair (F y) X| := by
    unfold pair
    rw [Finset.sum_mul, trace_sum, Complex.re_sum]
    refine sum_congr rfl fun y _ => ?_
    unfold G pair
    split
    · exact (abs_of_nonneg ‹_›).symm
    · rw [neg_mul, trace_neg, Complex.neg_re, abs_of_neg (lt_of_not_ge ‹_›)]
  rw [← he]
  exact trace_dual_bound X (interval_contraction hl hu)

theorem traceNorm_add_le (X Y : Mat D) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨K, hk, he⟩ := trace_dual (X + Y)
  have ha : pair K (X + Y) = pair K X + pair K Y := map_add (pairL K) X Y
  rw [← he, ha]
  exact add_le_add (trace_dual_bound _ hk) (trace_dual_bound _ hk)

theorem traceNorm_smul (X : Mat D) {a : ℝ} (ha : 0 ≤ a) :
    traceNorm (a • X) = a * traceNorm X := by
  have h (K : Mat D) : pair K (a • X) = a * pair K X := map_smul (pairL K) a X
  apply le_antisymm
  · obtain ⟨K, hk, he⟩ := trace_dual (a • X)
    rw [← he, h]
    exact mul_le_mul_of_nonneg_left (trace_dual_bound _ hk) ha
  · obtain ⟨K, hk, he⟩ := trace_dual X
    rw [← he, ← h]
    exact trace_dual_bound _ hk

end Lower

namespace Last

open Lower

variable {D : Type*} [Fintype D] [DecidableEq D] {ρ σ : Mat D} {ε : ℝ}

theorem traceNorm_close (h : traceNorm (ρ - σ) ≤ ε) : Close ρ σ ε := by
  intro E F he hf ht
  have h₀ := povm_trace_bound (ρ - σ) (fun b : Bool => if b then E else F)
    (by intro b; cases b <;> assumption) (by simpa [Fintype.sum_bool] using ht)
  rw [← pair_sub, ← pair_sub]
  simpa only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] using h₀.trans h

theorem traceNorm_iff (h : IsSelfAdjoint (ρ - σ)) :
    Close ρ σ ε ↔ traceNorm (ρ - σ) ≤ ε := by
  refine ⟨fun hc => ?_, traceNorm_close⟩
  obtain ⟨E, he, hh⟩ := helstrom h
  rw [← hh, pair_sub, pair_sub]
  exact hc E _ he.nonneg he.one_sub_nonneg (add_sub_cancel _ _)

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
