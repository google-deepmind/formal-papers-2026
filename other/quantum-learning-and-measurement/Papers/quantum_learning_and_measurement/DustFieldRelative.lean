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

public import Papers.quantum_learning_and_measurement.DustFieldPairs

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The unordered pair formula and the Jacobi term
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate


variable {ι : Type*}

/-- `pairs` is given by `∑ i ∈ s, ∑ j ∈ s, if i < j then pair m z i j else 0`. -/
def pairs [LinearOrder ι] (s : Finset ι) (m z : ι → ℂ) :=
  ∑ i ∈ s, ∑ j ∈ s, if i < j then pair m z i j else 0

theorem pair_exchange [LinearOrder ι] (s : Finset ι) (m z : ι → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, pair m z i j) = 2 * pairs s m z := by
  let f := fun i j => if i < j then pair m z i j else 0
  have hp (i j : ι) : pair m z i j = f i j + f j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [f,h,h.not_gt]
    · simp [f,pair]
    · simp [f,h,h.not_gt,pair]
      ring
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, (f i j + f j i) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hp i j))
    _ = (∑ i ∈ s, ∑ j ∈ s, f i j) + (∑ i ∈ s, ∑ j ∈ s, f j i) := by
        simp only [Finset.sum_add_distrib]
    _ = _ := by rw [Finset.sum_comm (f := fun i j => f j i),two_mul]; rfl

theorem barycentre [LinearOrder ι] (s : Finset ι) (m z : ι → ℂ)
    (hm : mass s m ≠ 0) (hz : dipole s m z = 0) :
    quad s m z = pairs s m z / mass s m := by
  have hc := centered_pairs s m z hm
  rw [pair_exchange,hz] at hc
  simp only [zero_div,sub_zero] at hc
  exact hc.trans (by field_simp)

theorem internal_sum (s : Finset ι) (m z : ι → ℂ) (hz : dipole s m z = 0) (a : ℂ) :
    quad s m (fun i => a + z i) = a^2*mass s m + quad s m z := by
  have h := split_origin s m z (-a)
  simpa only [sub_neg_eq_add,hz,mul_zero,sub_zero,neg_sq,add_comm]
    using h

theorem jacobi (m M z w : ℂ) (h : m * z + (M - m) * w = 0) (hr : M - m ≠ 0) (ht : M ≠ 0) :
    z-w = M*z/(M-m) ∧ m*(M-m)/M * (z-w)^2 = m*M/(M-m)*z^2 ∧
    m*z^2+(M-m)*w^2 = m*M/(M-m)*z^2 := by
  have hw : w = -(m*z)/(M-m) := by
    rw [eq_div_iff hr]
    linear_combination h
  rw [hw]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
