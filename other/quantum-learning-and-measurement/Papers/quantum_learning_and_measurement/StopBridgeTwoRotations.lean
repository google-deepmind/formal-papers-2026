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

public import Papers.quantum_learning_and_measurement.StopBridgeSpare

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}
open Phase.Operations

theorem Driven.rotate {F : Mat Qubit → Matrix Qubit A ℂ} (h : Driven Qubit A m F)
    {a : ℂ} (ha : ‖a‖ = 1) (j : ℕ) :
    Driven Qubit A (m+j) (fun V => echoGroup j a V * F V) := by
  have hu := echoBasis_unitary ha
  have hw := ((h.change (Q:=(echoBasis a)ᴴ) (by
    rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hu)).power j).change hu
  simpa only [echoGroup, Matrix.mul_assoc] using hw

theorem two_rotations (m : ℕ) :
    Driven Qubit Qubit m (fun V => padded 0 (V^(m%2)) (echoTwo m V)) := by
  have h0 : Driven Qubit Qubit 0 (fun _ => (1 : Mat Qubit)) := .start (by simp)
  have ha := echoTwoAxis_norm (sign:=1) (Or.inr rfl)
  have hb := echoTwoAxis_norm (sign:=-1) (Or.inl rfl)
  have h := ((h0.rotate ha (m/2)).rotate hb (m/2)).spare 0 (m%2)
  rw [show 0 + m/2 + m/2 + m%2 = m by omega] at h
  simpa only [Matrix.mul_one,echoTwo] using h

theorem two_tester (m : ℕ) :
    ∃ K : Matrix (Qubit × Qubit) (Slots m Qubit × Qubit) ℂ, ChannelTest K ∧
      ∀ V, Vᴴ * V = 1 → output K V = choiOp (echoTwo m V) := by
  obtain ⟨K,hk,he⟩ := (two_rotations m).tester
  refine ⟨K,hk,fun V hv => ?_⟩
  rw [output,he,padded_reduced _ (powered_unitary hv _)]
  rfl

/-- `plus` is given by `WithLp.toLp 2 (fun _ => (⟨1/2,1/2⟩ : ℂ))`. -/
def plus : Ket Qubit := WithLp.toLp 2 (fun _ => (⟨1/2,1/2⟩ : ℂ))

lemma plus_outer : outerKet plus = echoPlus := by
  ext i j
  norm_num [outerKet,plus,Matrix.vecMulVec_apply,echoPlus,Complex.ext_iff,Complex.star_def]

lemma plus_unit : ‖plus‖ = 1 := by
  have h := outer_normal plus
  rw [plus_outer,Matrix.trace_fin_two] at h
  have h1 : ((1:ℝ) : ℂ) = (↑(‖plus‖^2) : ℂ) := by
    rw [← h]; norm_num [echoPlus]
  have h2 := Complex.ofReal_injective h1
  nlinarith [norm_nonneg plus]

omit [DecidableEq ι] in
lemma plus_reduction (Y : Matrix (Qubit × ι) Qubit ℂ) :
    omitEnv (outerKet (act Y plus)) = echoTwoPlus (reduced Y) := by
  have he : outerKet (act Y plus) = Y * echoPlus * Yᴴ := by
    rw [← plus_outer,outerKet,outerKet,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
        ← Matrix.star_mulVec]
    rfl
  rw [he]
  ext i j
  rw [omitEnv_apply,echoTwoPlus_apply]
  simp only [reduced,operator_apply,split,Matrix.of_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,echoPlus,Fin.sum_univ_two,Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq D] [DecidableEq ι] in
lemma plus_output (K : Matrix (Qubit × ι) (Slots m D × Qubit) ℂ) (V : Mat D) :
    state (channelSlice K plus) V = echoTwoPlus (output K V) := by
  rw [state,← channelOutput_act,plus_reduction]
  rfl

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
