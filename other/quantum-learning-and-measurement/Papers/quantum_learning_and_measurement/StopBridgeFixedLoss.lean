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

public import Papers.quantum_learning_and_measurement.StopBridgeDecrease
public import Papers.quantum_learning_and_measurement.StopBridgeSurvive

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}


variable {a : Counter p} {k j l : ℕ} {ks : List ℕ}
open Filter Topology

theorem fixed_multiplier (p k j : ℕ) :
    multiplier p (List.replicate j k) =
      (p:ℝ) * ((j+1 : ℕ) : ℝ)^2 / f p (min p k) (j+1) := by
  rw [multiplier,List.length_replicate,precision_fixed]

theorem classical_multiplier (hp : 0 < p) (j : ℕ) :
    multiplier p (List.replicate j 0) = (j:ℝ)+1 := by
  rw [fixed_multiplier,Nat.min_zero,f_classical,Nat.cast_add,Nat.cast_one]
  field_simp

theorem full_multiplier (hp : 0 < p) (hk : p ≤ k) (j : ℕ) :
    multiplier p (List.replicate j k) = 1 := by
  rw [fixed_multiplier,min_eq_left hk,f_full,div_self (by positivity)]

theorem one_qubit (j : ℕ) : multiplier 1 (List.replicate j 1) = 1 :=
  full_multiplier (by decide) le_rfl _

theorem fixed_limit (hk : 0 < k) (h : k ≤ p) :
    Tendsto (fun j : ℕ => multiplier p (List.replicate j k)) atTop (𝓝 ((p:ℝ)/k)) := by
  have hp := hk.trans_le h
  have hh := ((limit_fraction (hk.trans_le h) h).inv₀ (by positivity)).comp
    (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,inv_div,min_eq_right h,fixed_multiplier] using hh

theorem increment_identity (hk : 0 < k) (j p : ℕ) :
    Real.sqrt (f p k (j+1)) - Real.sqrt (f p k j) =
      Real.sqrt k + ((p:ℝ)-k) /
        (Real.sqrt (f p k (j+1)) + Real.sqrt (f p k j) + Real.sqrt k) := by
  have hu := Real.sq_sqrt (f_nonneg p k (j+1))
  have hv := Real.sq_sqrt (f_nonneg p k j)
  have hw := Real.sq_sqrt (show (0:ℝ) ≤ k by positivity)
  have hh := f_succ p k j
  rw [Real.sqrt_mul (by positivity)] at hh
  rw [← sub_eq_iff_eq_add' ,eq_div_iff (by positivity)]
  linarith only [hu,hv,hw,hh]

theorem increment_limit (hk : 0 < k) (hp : 0 < p) :
    Tendsto (fun j => Real.sqrt (f p k (j+1)) - Real.sqrt (f p k j))
      atTop (𝓝 (Real.sqrt k)) := by
  have hf : Tendsto (f p k) atTop atTop :=
    tendsto_atTop_mono (fun j => jf_linear p k j)
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have hg : Tendsto
      (fun j => Real.sqrt (f p k (j+1)) + Real.sqrt (f p k j) + Real.sqrt k) atTop atTop :=
    tendsto_atTop_mono (fun j => (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))) (Real.tendsto_sqrt_atTop.comp hf)
  have hh := (tendsto_const_nhds (x:=Real.sqrt k)).add
    ((tendsto_const_nhds (x:=(p:ℝ)-k)).div_atTop hg)
  rw [add_zero] at hh
  simp_rw [increment_identity hk]
  exact hh

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
