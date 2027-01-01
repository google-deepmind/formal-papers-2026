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

public import Papers.quantum_learning_and_measurement.FisherFactor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Joint information bounds, designs, and interior curves

These results use one common amplitude certificate for all finite
cardinalities of the joint record. The last two statements start with a
curve of deterministic processes on an open real interval and require
no prior factorization or choice of an amplitude derivative.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
  {V : Submodule ℝ (Mat n)} {U W : Matrix n k ℂ}
  {X D : Mat n} {a β r : ℝ}

omit [DecidableEq n] [Fintype n] in
/-- Every Hermitian perturbation at a positive definite X admits a lift.
Here the perturbation may violate the normalization equations. -/
theorem admissible_of_posDef [Finite n] (hx : X.PosDef) (hd : D.IsHermitian)
    (hX : X = U * Uᴴ) : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ := by
  classical
  let _ := Fintype.ofFinite n
  have hz (R : Mat n) (hr : X * R = 0) : Rᴴ * D * R = 0 := by
    have h := congrArg (fun A => X⁻¹ * A) hr
    rw [← Matrix.mul_assoc, nonsing_inv_mul X ((isUnit_iff_isUnit_det _).mp hx.isUnit),
      one_mul, mul_zero] at h
    rw [h,mul_zero]
  obtain ⟨L,hL⟩ := lift_perturbation hx.posSemidef.isHermitian hd hz
  exact ⟨L * U,by rw [hL, hX, conjTranspose_mul, ← Matrix.mul_assoc L,
    ← Matrix.mul_assoc U]⟩

variable [Nonempty n]

/-- The supremum over all finite outcome sets is controlled uniformly
by the same maximum of the tested derivative amplitude. -/
theorem jAll_le_amplitude (hv : traceless V)
    (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ) (M : ℕ) :
    Real.sqrt (jAll V M X D) ≤ 2 * maxAmplitude V M U W := by
  have hn := maxAmplitude_nonneg hv M U W
  refine Real.sqrt_le_iff.mpr ⟨by positivity,jAll_le hv ?_⟩
  intro m G hG ht
  exact (Real.sqrt_le_iff.mp (fisher_le_amplitude hv hX hD hG ht)).2

theorem jAll_envelope (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hau : ∀ F, tester V F → rp F (W * Wᴴ) ≤ a ^ 2)
    (hb : ∀ F, tester V F → |(Wᴴ * F * U).trace.im| ≤ β)
    (hr : ∀ F, tester V F → |rp F D| ≤ 2 * r) (M : ℕ) :
    Real.sqrt (jAll V M X D) ≤
      2 * (M * (β+r) + Real.sqrt (M * a ^ 2 + 2 * (M : ℝ) ^ 2 * (β+r) ^ 2)) := by
  obtain ⟨hs,he⟩ := gauge_visible hv hD hb hr
  exact (jAll_le_amplitude hv hX hD M).trans
    (mul_le_mul_of_nonneg_left (amplitude_envelope hv (hX ▸ hx) hau hs he M) (by norm_num))

theorem jAll_envelope_q (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (ha : 0 ≤ a) (hau : ∀ F, tester V F → rp F (W * Wᴴ) ≤ a ^ 2)
    (hb : ∀ F, tester V F → |(Wᴴ * F * U).trace.im| ≤ β)
    (hr : ∀ F, tester V F → |rp F D| ≤ 2 * r) (M : ℕ) :
    ∃ q ∈ Set.Icc (0 : ℝ) 1, Real.sqrt (jAll V M X D) ≤
      2 * (q * Real.sqrt M * a + (1 + Real.sqrt (2 * (1 - q ^ 2))) * M * (β+r)) := by
  obtain ⟨q,hq,he⟩ := uniform_envelope_q hv hx hX hD ha hau hb hr M
  exact ⟨q,hq,(jAll_le_amplitude hv hX hD M).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))⟩

variable {f : ℝ → Mat n} {t l u : ℝ}

/-- The independent-column purification and minimizing velocity at an
interior point of an arbitrary differentiable family. -/
theorem interior_amplitude (hv : traceless V)
    (ht : t ∈ Set.Ioo l u) (hp : ∀ x ∈ Set.Ioo l u, proc V (f x))
    (hf : HasDerivAt f D t) :
    ∃ (m : ℕ) (_ : 0 < m) (U W : Matrix n (Fin m) ℂ) (s : ℝ),
      f t = U * Uᴴ ∧ Function.Injective U.mulVec ∧ LinearIndependent ℂ U.col ∧
      D = W * Uᴴ + U * Wᴴ ∧ 0 ≤ s ∧
      (∀ F, tester V F → rp F (W * Wᴴ) ≤ s ^ 2) ∧ 4 * s ^ 2 = jOne V (f t) D ∧
      (∀ F, tester V F → rp F D = 0) := by
  obtain ⟨m,hm,U,_,hX,_,hi,hlin⟩ := process_factor hv (hp t ht)
  obtain ⟨_,_,_,_,hz,had⟩ := curve_data ht hp hf hX
  obtain ⟨W,s,hd,hs,hu,he⟩ := optimal_amplitude hv hX had
  exact ⟨m,hm,U,W,s,hX,hi,hlin,hd,hs,hu,he,hz⟩

/-- Independent measurements on the original process curve. For every
copy count the single chosen finite experiment has the asserted value
when its actual outcome probabilities are differentiated. -/
theorem independent_design (hv : traceless V)
    (ht : t ∈ Set.Ioo l u) (hp : ∀ x ∈ Set.Ioo l u, proc V (f x))
    (hf : HasDerivAt f D t) :
    ∃ G : n → Mat n, (∀ i, (G i).PosSemidef) ∧ tester V (∑ i, G i) ∧
      testerFloor n ≤ ∑ i, G i ∧ oneFisher G (f t) D = jStar V (f t) D ∧
      ∀ M : ℕ, (∀ y, (independent M G y).PosSemidef) ∧
        normalized V (∑ y, independent M G y) ∧
        lawInformation (independent M G) f t = M * jStar V (f t) D ∧
        (499/500 : ℝ) * (M * jOne V (f t) D) ≤ lawInformation (independent M G) f t ∧
        M * jOne V (f t) D ≤ jAll V M (f t) D := by
  obtain ⟨m,_,U,_,hX,_,_,_⟩ := process_factor hv (hp t ht)
  obtain ⟨_,hx,_,_,hz,had⟩ := curve_data ht hp hf hX
  obtain ⟨G,hG,hg,hfloor,hv',h⟩ := regular_product hv hx hX had hz
  refine ⟨G,hG,hg,hfloor,hv',fun M => ?_⟩
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h M
  rw [lawInformation_eq hx.1 hf h₀]
  exact ⟨h₀,h₁,h₂,h₃,independent_lower hv hx hX had M⟩


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
