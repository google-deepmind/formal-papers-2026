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

public import Papers.quantum_learning_and_measurement.FisherObservable

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Private alignment through a positive functional

If two private states have close diagonal laws in every orthonormal
basis, the dual cost of coupling their purifications is at least their
unit overlap less half the squared Hellinger bound. The proof uses the
basis of the first diagonal block of the dual variable.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology


variable {k : Type*} [Fintype k] [DecidableEq k]
variable {P Q A D : Mat k} {s d : ℝ} {U : unitaryGroup k ℂ} {f : k → ℝ}

/-- `privateClose` is given by `P.PosSemidef ∧ Q.PosSemidef ∧ P.trace.re = 1 ∧ Q.trace.re = 1 ∧ d
≤ 2 ∧ ∀ U : unitaryGroup k ℂ, ∑ i, (Real.sqrt (basisMass U P i)-Real.sqrt (basisMass U Q i))^2 ≤
d`. -/
def privateClose (P Q : Mat k) (d : ℝ) : Prop :=
  P.PosSemidef ∧ Q.PosSemidef ∧ P.trace.re = 1 ∧ Q.trace.re = 1 ∧ d ≤ 2 ∧
  ∀ U : unitaryGroup k ℂ, ∑ i, (Real.sqrt (basisMass U P i)-Real.sqrt (basisMass U Q i))^2 ≤ d

theorem privateClose.mean (h : privateClose P Q d) (U : unitaryGroup k ℂ) :
    2-d ≤ 2 * ∑ i, Real.sqrt (basisMass U P i) * Real.sqrt (basisMass U Q i) := by
  obtain ⟨hp,hq,hp1,hq1,_,hd⟩ := h
  have he (i : k) : (Real.sqrt (basisMass U P i)-Real.sqrt (basisMass U Q i))^2 =
      basisMass U P i + basisMass U Q i -
        2 * (Real.sqrt (basisMass U P i)*Real.sqrt (basisMass U Q i)) := by
    nlinarith only [Real.sq_sqrt (basisMass_nonneg U hp i),
      Real.sq_sqrt (basisMass_nonneg U hq i)]
  have hu := hd U
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    basisMass_total, hp1, hq1] at hu
  linarith

theorem dual_rotate (hp : P.PosSemidef) (hq : Q.PosSemidef) (hf : ∀ i, 0 ≤ f i)
    (hc : (fromBlocks (basisOp U f) (s • 1) (s • 1) D).PosSemidef) :
    0 ≤ rp P (basisOp U f) + rp Q D +
      2*s * ∑ i, Real.sqrt (basisMass U P i) * Real.sqrt (basisMass U Q i) := by
  let g := fun i => diagRatio (basisMass U P i) (basisMass U Q i)
  have ht := rp_nonneg hq (weighted_compress (basisOp_adj U g) hc)
  rw [rp_add,rp_add,rp_smul,basisOp_mul,basisOp_mul,basisOp_rp,basisOp_rp] at ht
  have hs : ∀ i, basisMass U Q i * g i =
      Real.sqrt (basisMass U P i)*Real.sqrt (basisMass U Q i) :=
    fun i => diagRatio_first (basisMass_nonneg U hq i)
  simp_rw [hs] at ht
  have hle : ∑ i, basisMass U Q i*(g i*f i*g i) ≤ rp P (basisOp U f) := by
    rw [basisOp_rp]
    apply Finset.sum_le_sum
    intro i _
    have hl : basisMass U Q i * g i ^2 ≤ basisMass U P i :=
      diagRatio_second (basisMass_nonneg U hp i) (basisMass_nonneg U hq i)
    rw [show basisMass U Q i * (g i*f i*g i) = basisMass U Q i * g i ^2 * f i by ring]
    exact mul_le_mul_of_nonneg_right hl (hf i)
  linarith only [ht,hle]

theorem privateClose.dual_bound (h : privateClose P Q d)
    (hc : (fromBlocks A (s • 1) (s • 1) D).PosSemidef) :
    0 ≤ rp P A + rp Q D + s*(2-d) := by
  obtain ⟨U,f,hf,he⟩ := basisOp_diagonal (psd_corner_left hc)
  rcases le_total 0 s with ht|ht
  · exact add_nonneg (add_nonneg (rp_nonneg h.1 (psd_corner_left hc))
      (rp_nonneg h.2.1 (psd_corner_right hc))) (mul_nonneg ht (sub_nonneg.mpr h.2.2.2.2.1))
  rw [he] at hc ⊢
  have h1 := dual_rotate h.1 h.2.1 hf hc
  have h2 := mul_le_mul_of_nonpos_left (h.mean U) ht
  linarith only [h1,h2]

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
