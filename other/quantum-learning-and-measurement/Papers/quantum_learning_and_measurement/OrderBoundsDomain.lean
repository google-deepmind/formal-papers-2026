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

public import Papers.quantum_learning_and_measurement.OrderParallelExtension

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalization of physical parallel and fixed-order extensions
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



theorem parallel_valid {v : Ix → ℂ} (p : Prepared v) :
    NormalOnChannels ((parallelPorts v)ᴴ * parallelPorts v) := by
  intro X Y Z hx hy hz
  let G := tensor3 X Y Z
  let M := (parallelPorts v)ᴴ * parallelPorts v
  have h := tp3 hx.2 hy.2 hz.2
  have t (i j : Triple) : (M * G) i j = ∑ k, M i k * G k j := Matrix.mul_apply
  have e (i j : Triple) : M i j = if i.1 = j.1 then conj (v i.2) * v j.2 else 0 :=
    parallel_entry v i j
  change (M * G).trace = 1
  simp only [Matrix.trace,Matrix.diag_apply,t,e,Fintype.sum_prod_type,ite_mul,zero_mul,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.sum_comm, ← show ∑ i, conj (v i)*v i = 1 from p]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  change TP G at h
  unfold TP at h
  simp only [← Finset.mul_sum,h,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem extend_par {B : CM} (p : Parallel B) :
    ∃ D : Matrix Ix Triple ℂ, D * copyBasis Ix = B ∧ NormalOnChannels (Dᴴ * D) ∧
      noCross (Dᴴ * D) := by
  obtain ⟨v,hv,rfl⟩ := p
  refine ⟨parallelPorts v,?_,parallel_valid hv,?_⟩
  · ext i j
    simp [Matrix.mul_apply,copyBasis,mul_ite,parallelPorts,diagonal_apply]
    split <;> simp_all
  · intro i j h
    rw [parallel_entry,ite_eq_right h]

theorem extend_last {B : Matrix Lab Ix ℂ} (p : HasLast B) :
    ∃ D : Matrix Lab Triple ℂ, D * copyBasis Ix = B ∧ NormalOnChannels (Dᴴ * D) ∧
      noLast (Dᴴ * D) := by
  obtain ⟨v,U,hv,hu,rfl⟩ := p
  refine ⟨_,whole_diagonal v U,?_,?_⟩
  · intro X Y Z hx hy hz
    rw [whole_normal v hu hx.2 hy.2 hz.2]
    exact hv
  · intro i j h
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases e : a.1 = low i.1
    · have k : a.1 ≠ low j.1 := fun g => h (e.symm.trans g)
      simp [whole,k]
    · simp [whole,e]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
