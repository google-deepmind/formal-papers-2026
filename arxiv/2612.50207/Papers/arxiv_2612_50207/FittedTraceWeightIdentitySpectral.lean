/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignalColumnTraceIdentity
import Mathlib.Tactic

/-! # A weighted resolvent trace in an ordered orthonormal eigenbasis -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix

/-- The real part of the weighted resolvent of a symmetric matrix is a sum of
quadratic forms in any orthonormal eigenbasis. With the convention
`(H - (t+iη)I)⁻¹`, its weights have a minus sign. -/
theorem OrderedPencilBasis.weighted_resolvent_trace_re {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℝ} (G : OrderedPencilBasis H 1) (n : ℕ) (W : Matrix d d ℝ)
    (t : ℝ) {η : ℝ} (hη : 0 < η) :
    (((n:ℂ)⁻¹ * ((H.map Complex.ofReal - ((t:ℂ) + (η:ℂ)*Complex.I) • 1)⁻¹ *
        W.map Complex.ofReal).trace)).re =
      -((n:ℝ)⁻¹ * ∑ k, smoothedInverseWeight η (t-G.root k) * (G.basis k ⬝ᵥ (W *ᵥ G.basis k))) := by
  let z : ℂ := t + η * Complex.I
  let φ := Complex.ofRealHom.mapMatrix (m := d)
  let V := fun k ↦ vecMulVec (G.basis k) (G.basis k)
  have hz : z.im ≠ 0 := by simpa [z] using hη.ne'
  have hinv := G.complex_shifted_inverse_eq_sum z hz
  have hone : (1 : Matrix d d ℝ).map Complex.ofReal = 1 := map_one φ
  rw [hone] at hinv
  have tr (k) : (φ (V k) * φ W).trace = ((G.basis k ⬝ᵥ (W *ᵥ G.basis k) : ℝ) : ℂ) := by
    rw [← map_mul]
    calc
      _ = (((V k * W).trace : ℝ) : ℂ) := (AddMonoidHom.map_trace Complex.ofRealHom _).symm
      _ = _ := by
        dsimp only [V]
        rw [vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec, dotProduct_comm]
  have hweight (a : ℝ) : (((a:ℂ)-z)⁻¹).re = -smoothedInverseWeight η (t-a) := by
    simp [Complex.inv_re, Complex.normSq_apply, z, smoothedInverseWeight, sq]
    ring_nf
  change ((n:ℂ)⁻¹ * ((H.map Complex.ofReal - z • 1)⁻¹ * φ W).trace).re = _
  rw [hinv]
  change ((n:ℂ)⁻¹ * ((∑ k, ((G.root k:ℂ)-z)⁻¹ • φ (V k)) * φ W).trace).re = _
  simp only [Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul, tr,
    Finset.mul_sum, Complex.re_sum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp [Complex.mul_re, hweight]

end Papers.arxiv_2612_50207
