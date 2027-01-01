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

public import Papers.quantum_learning_and_measurement.CertFiniteSigned

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The prepared coherence and the probability of the negative sign
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}
open Module (finrank)
open QuantumLearning.CombFactor (act_mul)
variable {V : Matrix D J ℂ} {K : κ → Mat D} {r : Ket D}

variable {ρ : Mat (Lab J)} {o : Aux D → Lab J}

/-- `launch` is given by `project (probe (Sum.inl ()) (Sum.inr i) 1)`. -/
def launch (i : J) : Mat (Lab J) :=
  project (probe (Sum.inl ()) (Sum.inr i) 1)

theorem launch_state (i : J) : (launch i).PosSemidef ∧ (launch i).trace = 1 := by
  refine ⟨outer_pos _,?_⟩
  rw [launch,outer_trace,probe_unit (by simp) norm_one,Complex.ofReal_one]

omit [Fintype J] in
theorem launch_signal (i : J) : signal (launch i) = (2:ℂ)⁻¹ • basis i := by
  have hh : (Real.sqrt 2:ℂ) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]
  ext a j : 1
  change (launch i) (.inr a) (.inl j) = _
  simp [launch,project,probe,basis,Matrix.mul_apply,Matrix.one_apply]
  split_ifs <;> simp [← mul_inv,hh]

theorem read_formula (i : J) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    rp (minusEffect (.inl ()) (.inr i)) ρ = (1-2*(signal ρ i ()).re) / 2 := by
  have hh : ρ (.inl ()) (.inr i) = conj (ρ (.inr i) (.inl ())) := by
    exact congrArg (fun M : Mat (Lab J) => M (.inl ()) (.inr i)) hp.isHermitian.eq.symm
  rw [rp,minusEffect,Matrix.smul_mul,trace_smul,Matrix.sub_mul,Matrix.one_mul,
    trace_sub,ht,swapPair,Matrix.add_mul,trace_add,trace_single_mul,trace_single_mul,
    one_smul,one_smul,hh,smul_eq_mul,inv_mul_eq_div,Complex.div_ofNat_re,
    Complex.sub_re,Complex.add_re,Complex.conj_re,Complex.one_re,two_mul]
  rfl

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
