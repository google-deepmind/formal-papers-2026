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

public import Papers.quantum_learning_and_measurement.CombFactorSeries
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact finite sampling by squared Dirichlet kernels

The sample count 2L+1 separates all frequencies needed to reproduce
monomials of degree less than L. The calculation is a finite geometric sum.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Topology ComplexConjugate

/-- `sampleCount` is given by `2 * L + 1`. -/
def sampleCount (L : ℕ) := 2 * L + 1

/-- `generator` is given by `Complex.exp (2 * Real.pi * Complex.I / sampleCount L)`. -/
def generator (L : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / sampleCount L)

theorem generator_primitive (L : ℕ) : IsPrimitiveRoot (generator L) (sampleCount L) :=
  Complex.isPrimitiveRoot_exp _ (by unfold sampleCount; omega)

/-- `sample` has type `boundary` in exact finite sampling by squared Dirichlet kernels. -/
def sample (L : ℕ) (t : Fin (sampleCount L)) : boundary :=
  ⟨generator L ^ t.val, mem_boundary.mpr (by
    rw [norm_pow, (generator_primitive L).norm'_eq_one (by unfold sampleCount; omega), one_pow])⟩

theorem sample_orthogonal {L i j : ℕ} (hi : i < sampleCount L) (hj : j < sampleCount L) :
    ∑ t : Fin (sampleCount L), (sample L t : ℂ)^i * conj ((sample L t : ℂ)^j) =
      if i = j then (sampleCount L : ℂ) else 0 := by
  have hp := generator_primitive L
  have hh : generator L ^ j * conj (generator L ^ j) = 1 := by
    rw [Complex.mul_conj', norm_pow, hp.norm'_eq_one (by unfold sampleCount; omega), one_pow]
    simp
  by_cases h : i = j
  · subst j
    simp only [ite_true, Complex.mul_conj', norm_pow, fun t => mem_boundary.mp (sample L
        t).property,
      one_pow, Complex.ofReal_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [ite_eq_right h]
  let b := generator L ^ i * conj (generator L ^ j)
  have hb : b ≠ 1 := by
    intro he
    have h' : generator L ^ i = generator L ^ j :=
      mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hh) (he.trans hh.symm)
    exact h (hp.pow_inj hi hj h')
  have ht : b ^ sampleCount L = 1 := by
    unfold b
    rw [mul_pow, ← map_pow, pow_right_comm (generator L) i, pow_right_comm (generator L) j,
      hp.pow_eq_one, one_pow, one_pow, map_one, mul_one]
  have hgeom : ∑ t ∈ range (sampleCount L), b^t = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hb)
    rw [geom_sum_mul, ht, sub_self]
  rw [← hgeom, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro t _
  change (generator L ^ t.val)^i * conj ((generator L ^ t.val)^j) = b ^ t.val
  rw [pow_right_comm, pow_right_comm (generator L) t.val j, map_pow _ _ t.val, ← mul_pow]

/-- `dirichlet` is given by `∑ i ∈ range L, z^i * conj (w^i)`. -/
def dirichlet (L : ℕ) (z w : ℂ) : ℂ :=
  ∑ i ∈ range L, z^i * conj (w^i)

/-- `kernel` is given by `dirichlet L z w * conj (dirichlet L z w)`. -/
def kernel (L : ℕ) (z w : ℂ) : ℂ :=
  dirichlet L z w * conj (dirichlet L z w)

theorem kernel_real (L : ℕ) (z w : ℂ) : conj (kernel L z w) = kernel L z w := by
  rw [kernel, map_mul, Complex.conj_conj, mul_comm]

theorem kernel_expansion (L k : ℕ) (z w : ℂ) :
    kernel L z w * w^k =
      ∑ j ∈ range L, ∑ i ∈ range L, z^i * conj (z^j) * (w^(j+k) * conj (w^i)) := by
  unfold kernel dirichlet
  rw [map_sum, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  rw [map_mul, Complex.conj_conj, pow_add]
  ring

theorem kernel_sum {L k : ℕ} (hk : k < L) (z : ℂ) (hz : ‖z‖ = 1) :
    ∑ t : Fin (sampleCount L), kernel L z (sample L t) * (sample L t : ℂ)^k =
      (sampleCount L : ℂ) * ↑(L - k : ℕ) * z^k := by
  simp_rw [kernel_expansion]
  rw [Finset.sum_comm]
  have hterm (j : ℕ) (hj : j ∈ range L) :
      ∑ t : Fin (sampleCount L), ∑ i ∈ range L, z^i * conj (z^j) *
        ((sample L t : ℂ)^(j+k) * conj ((sample L t : ℂ)^i)) =
        if j+k < L then (sampleCount L : ℂ) * z^k else 0 := by
    rw [Finset.sum_comm]
    have hj' := mem_range.mp hj
    have hnj : j + k < sampleCount L := by unfold sampleCount; omega
    calc
      _ = ∑ i ∈ range L, if j+k = i then z^i * conj (z^j) * (sampleCount L : ℂ) else 0 := by
        refine sum_congr rfl (fun i hi => ?_)
        have hi' := mem_range.mp hi
        rw [← Finset.mul_sum, sample_orthogonal hnj (by unfold sampleCount; omega), mul_ite,
            mul_zero]
      _ = _ := by
        simp only [sum_ite_eq, mem_range]
        split
        · have h : z^j * conj (z^j) = 1 := by rw [Complex.mul_conj', norm_pow, hz, one_pow]; simp
          rw [pow_add, mul_comm (z^j), mul_assoc (z^k) (z^j), h, mul_one, mul_comm]
        · rfl
  rw [sum_congr rfl hterm, ← sum_filter,
    show (range L).filter (fun j => j+k < L) = range (L-k) by
      ext n; simp only [mem_filter, mem_range]; omega,
    sum_const, card_range, nsmul_eq_mul]
  ring

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
