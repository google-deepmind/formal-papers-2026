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

public import Papers.quantum_learning_and_measurement.ResetBridgeResidual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Centered amplitudes of an arbitrary fresh block output

A spectral measurement of the output supplies the least energy
derivative.  Removing its complex component along the state centers
the derivative and cancels the cross term against any archive.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open scoped Kronecker
namespace Archive

variable {n α β γ ι : Type} [Fintype n] [DecidableEq n]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype ι]
variable {V : Submodule ℝ (Mat n)} {X Y E R : Mat n} {M : ℕ}

variable {κ : Type} [Fintype κ]

/-- `mass` is given by `(U * Uᴴ).trace.re`. -/
def mass (U : Matrix α κ ℂ) : ℝ := (U * Uᴴ).trace.re

/-- `velocityOf` is given by `W * Uᴴ + U * Wᴴ`. -/
def velocityOf (U W : Matrix α κ ℂ) : Mat α := W * Uᴴ + U * Wᴴ

/-- `center` is given by `W - (W*Uᴴ).trace • U`. -/
def center (U W : Matrix α κ ℂ) : Matrix α κ ℂ := W - (W*Uᴴ).trace • U

omit [DecidableEq α] in
lemma mass_nonneg (U : Matrix α κ ℂ) : 0 ≤ mass U :=
  (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose U).trace_nonneg).1

omit [DecidableEq α] in
lemma swap_trace (U W : Matrix α κ ℂ) : (U*Wᴴ).trace = conj (W*Uᴴ).trace := by
  rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]

omit [DecidableEq α] in
theorem center_law {U : Matrix α κ ℂ} (hu : (U * Uᴴ).trace = 1) (W : Matrix α κ ℂ) :
    (center U W * Uᴴ).trace = 0 ∧
    velocityOf U (center U W) + (velocityOf U W).trace.re • (U * Uᴴ) = velocityOf U W ∧
    mass (center U W) ≤ mass W := by
  have h := swap_trace U W
  refine ⟨?_,?_,?_⟩
  · rw [center,Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,hu,smul_eq_mul,
      mul_one,sub_self]
  · have he : ((velocityOf U W).trace.re : ℂ) = (W*Uᴴ).trace + conj (W*Uᴴ).trace := by
      rw [velocityOf,trace_add,h]
      apply Complex.ext <;> simp
    rw [← Complex.coe_smul,he]
    simp only [velocityOf,center,conjTranspose_sub,conjTranspose_smul,Complex.star_def,
      Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_smul,add_smul]
    abel
  · rw [mass,mass,center,conjTranspose_sub,conjTranspose_smul,Complex.star_def,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.mul_smul,trace_sub,trace_sub,trace_smul,trace_smul,trace_sub,
      trace_smul,hu,h]
    simp only [smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im]
    nlinarith only [sq_nonneg (W*Uᴴ).trace.re,sq_nonneg (W*Uᴴ).trace.im]

omit [DecidableEq α] [DecidableEq β] [Fintype β] in
lemma transport_rect (B : Matrix β α ℂ) (U W : Matrix α κ ℂ) :
    B * (W * Uᴴ) * Bᴴ = (B * W) * (B * U)ᴴ := by
  rw [conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

variable {B : Matrix γ (Fin M → n) ℂ}

omit [DecidableEq n] [DecidableEq γ] [Fintype γ] in
lemma block_amplitude (B : Matrix γ (Fin M → n) ℂ) {U W : Mat n}
    (hU : X = U * Uᴴ) (hW : E = W * Uᴴ + U * Wᴴ) :
    output B X = (B * amplitude M U) * (B * amplitude M U)ᴴ ∧
    change B X E = velocityOf (B * amplitude M U) (B * velocity M U W) := by
  constructor
  · rw [output,hU,← amplitude_gram,transport_rect]
  · have h : tangent M (U*Uᴴ) (U*Wᴴ) = amplitude M U * (velocity M U W)ᴴ := by
      have h' := congrArg Matrix.conjTranspose (velocity_overlap M U W)
      rwa [tangent_adj,conjTranspose_mul,conjTranspose_conjTranspose,
        conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
        conjTranspose_conjTranspose,eq_comm] at h'
    rw [change,hU,hW,tangent_add,← velocity_overlap,h,Matrix.mul_add,Matrix.add_mul,
      transport_rect,transport_rect,velocityOf]

omit [DecidableEq α] [DecidableEq γ] in
lemma pull_rp (B : Matrix γ α ℂ) (H : Mat γ) (Z : Mat α) :
    rp (Bᴴ * H * B) Z = rp H (B * Z * Bᴴ) := by
  rw [rp,rp,Matrix.mul_assoc,Matrix.mul_assoc Bᴴ,trace_mul_comm Bᴴ,
    Matrix.mul_assoc H,Matrix.mul_assoc B Z]

omit [DecidableEq n] [DecidableEq γ] in
lemma output_information (B : Matrix γ (Fin M → n) ℂ) (H : γ → Mat γ) (X E : Mat n) :
    fisher (fun i => Bᴴ * H i * B) X E = oneFisher H (output B X) (change B X E) := by
  simp only [oneFisher,fisher,pull_rp,output,change]

omit [DecidableEq γ] in
theorem fresh_lift (hb : normalized V (Bᴴ * B)) (hx : proc V X)
    (hs : respects X E) (he : E.IsHermitian) {b : ℝ}
    (h : ∀ H : γ → Mat (Fin M → n), (∀ i, (H i).PosSemidef) →
      normalized V (∑ i, H i) → Real.sqrt (fisher H X E) ≤ b) :
    ∃ U W : Matrix γ (Fin M → n) ℂ, output B X = U*Uᴴ ∧ (U*Uᴴ).trace = 1 ∧
      (W*Uᴴ).trace = 0 ∧
      change B X E = velocityOf U W + (change B X E).trace.re • output B X ∧
      4 * mass W ≤ b^2 := by
  classical
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hx.1.nonneg
  rw [star_eq_conjTranspose] at hA
  obtain ⟨T,hT⟩ := hs.lift hx.1.isHermitian he hA
  obtain ⟨hU,hW⟩ := block_amplitude B hA hT
  obtain ⟨D,H,hD,hH,h₁,h₂⟩ := optimal_at_test PosDef.one hU ⟨_,hW⟩
  have hu := (congrArg Matrix.trace hU.symm).trans (output_trace hb hx)
  obtain ⟨ht,hc,hm⟩ := center_law hu D
  refine ⟨_,_,hU,hu,ht,?_,?_⟩
  · rw [hU,hD]
    exact hc.symm
  · have ht' : normalized V (∑ i, Bᴴ * H i * B) := by
      rw [← Matrix.sum_mul,← Matrix.mul_sum,h₁,Matrix.mul_one]
      exact hb
    have hf := h _ (fun i => (hH i).conjTranspose_mul_mul_same B) ht'
    rw [output_information,h₂,rp_one_left] at hf
    have h' := (Real.sqrt_le_iff.mp hf).2
    exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4)).trans h'

end Archive
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
