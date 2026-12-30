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

public import Papers.quantum_learning_and_measurement.EchoDistance
public import Papers.quantum_learning_and_measurement.BlockPolar

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A complex observable as a test on a collective quantum state
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory



open QuantumLearning.Block.Lower
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y E F : Mat ι}

theorem witness_trace (X : Mat ι) (he : ‖E‖ ≤ 1) :
    ‖(E * X).trace‖ ≤ traceNorm X := by
  let z := (E * X).trace
  by_cases h : z = 0
  · change ‖z‖ ≤ _
    rw [h,norm_zero]
    exact traceNorm_nonneg X
  let u := star z / (‖z‖:ℂ)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]
  have hs : u*z = (‖z‖:ℂ) := by
    unfold u
    rw [div_mul_eq_mul_div,div_eq_iff (by exact_mod_cast norm_ne_zero_iff.mpr h)]
    rw [← Complex.ofReal_mul,← sq,Complex.sq_norm,Complex.star_def,mul_comm,Complex.mul_conj]
  have hn : ‖u • E‖ ≤ 1 := by rw [norm_smul,hu,one_mul]; exact he
  have ht := trace_dual_bound X hn
  change ((u • E * X).trace).re ≤ traceNorm X at ht
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul] at ht
  change (u*z).re ≤ traceNorm X at ht
  rwa [hs,Complex.ofReal_re] at ht

theorem powers_unitary (he : Eᴴ * E = 1) (m : ℕ) :
    (copies m E)ᴴ * copies m E = 1 := by
  rw [← copies_adj,copies_multiply,he]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [copies_apply]
  have hn : ∃ k, i k ≠ j k := not_forall.mp (fun h => hij (funext h))
  obtain ⟨k,hk⟩ := hn
  rw [Matrix.one_apply,ite_eq_right hij,copies_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem powers_test (he : Eᴴ * E = 1) (m : ℕ) (X Y : Mat ι) :
    ‖(E*X).trace^m - (E*Y).trace^m‖ ≤ traceNorm (copies m X - copies m Y) := by
  have h := witness_trace (copies m X - copies m Y)
    (norm_contraction (Y:=copies m E) (powers_unitary he m).le)
  rwa [Matrix.mul_sub,trace_sub,copies_multiply,copies_multiply,copies_trace,copies_trace] at h

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
