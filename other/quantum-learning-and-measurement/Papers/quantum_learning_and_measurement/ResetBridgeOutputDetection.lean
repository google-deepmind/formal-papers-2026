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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputTwoAxes

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
open _root_.Papers.quantum_learning_and_measurement.Phase.Radius QuantumLearning.Block.Lower
variable {C T : Mat (b × a)} {U V : Mat n} {k j : ℕ} {δ ε : ℝ}
open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open NormedSpace
variable {X Y : Mat Qubit} {u t v : ℝ} {z : ℂ}

theorem equator_unitary (hz : ‖z‖ = 1) : (equator z)ᴴ * equator z = 1 := by
  rw [← equator_basis z]
  have he := echoBasis_unitary hz
  have hu : ((echoBasis z)ᴴ)ᴴ * (echoBasis z)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp he]
  exact mem_unitaryGroup_iff'.mp (mul_mem (mul_mem (mem_unitaryGroup_iff'.mpr he)
    (mem_unitaryGroup_iff'.mpr echoPauliZ_unitary)) (mem_unitaryGroup_iff'.mpr hu))

theorem equator_eval (hx : X.IsHermitian) (z : ℂ) :
    (equator z * X).trace = ((2 * (z * X 0 1).re : ℝ) : ℂ) := by
  have he : X 1 0 = conj (X 0 1) :=
    (Matrix.ext_iff.mpr hx.eq 1 0).symm
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,he]
  apply Complex.ext <;> simp [equator] <;> ring

theorem align_complex (w : ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z*w = (‖w‖:ℂ) := by
  by_cases h : w = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  refine ⟨star w / (‖w‖:ℂ),?_,?_⟩
  · rw [norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]
  rw [div_mul_eq_mul_div,div_eq_iff (by exact_mod_cast norm_ne_zero_iff.mpr h),
    mul_comm (star w),Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,sq]

theorem equator_optimal (hx : X.IsHermitian) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (equator z)ᴴ * equator z = 1 ∧
      (equator z * X).trace = ((‖2 * X 0 1‖ : ℝ) : ℂ) := by
  obtain ⟨z,hz,he⟩ := align_complex (X 0 1)
  refine ⟨z,hz,equator_unitary hz,?_⟩
  rw [equator_eval hx,he,Complex.ofReal_re,norm_mul,Complex.norm_ofNat]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
