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

public import Papers.quantum_learning_and_measurement.UnitaryAdapted

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# First-order response of a real controller around an arbitrary complex sensor
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {r p m h : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
  {E F H : Type} [Fintype E]
  {X : (Fin p → ℝ) → E → ℂ} {x : E → ℝ} {b : Fin r → E → ℝ}

/-- A real nominal amplitude with first-order changes described by the
columns of D. Imaginary derivatives can be discarded between real operations. -/
structure RealResponse (D : Matrix (Fin r) (Fin p) ℝ)
    (X : (Fin p → ℝ) → E → ℂ) (x : E → ℝ) (b : Fin r → E → ℝ) : Prop where
  /-- `RealResponse.nominal` has type `∀ j, X 0 j = (x j : ℂ)`. -/
  nominal : ∀ j, X 0 j = (x j : ℂ)
  /-- `RealResponse.diff` in first-order response of a real controller around an arbitrary
  complex sensor. -/
  diff : ∀ i j, ∃ v : ℂ, HasDerivAt (fun t : ℝ => X (Pi.single i t) j) v 0 ∧
      v.re = ∑ a, b a j * D a i

/-- `realAction` is given by `fun θ => (R.map Complex.ofReal) *ᵥ X θ`. -/
def realAction (R : Matrix F E ℝ) (X : (Fin p → ℝ) → E → ℂ) :=
  fun θ => (R.map Complex.ofReal) *ᵥ X θ

theorem RealResponse.fixed (hx : RealResponse D X x b) (R : Matrix F E ℝ) :
    RealResponse D (realAction R X) (R *ᵥ x) (fun a => R *ᵥ b a) := by
  constructor
  · intro j
    simp [realAction,Matrix.mulVec,dotProduct,hx.nominal,Complex.ofReal_sum]
  intro i j
  choose v hd hr using hx.diff i
  have he := HasDerivAt.fun_sum (u := Finset.univ)
    (fun a _ => (hd a).const_mul ((R j a : ℝ) : ℂ))
  refine ⟨_,he,?_⟩
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,hr,Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem RealResponse.signal {X : (Fin p → ℝ) → Direction r → ℂ} {a : ℝ}
    {b : Fin r → Direction r → ℝ}
    (hx : RealResponse D X (a • basis none) b) (hk : Adapted K D) :
    RealResponse D (fun θ => K θ *ᵥ X θ) (a • basis none)
      (fun t => a • basis (some t) + b t) := by
  constructor
  · intro j
    rw [hk.nominal,one_mulVec,hx.nominal]
  intro i j
  choose v hd hr using hx.diff i
  obtain ⟨W,hw,h0,hs⟩ := hk.slopes i
  have he := HasDerivAt.fun_sum (u := Finset.univ)
    (fun q _ => (hw j q).mul (hd q))
  refine ⟨_,he,?_⟩
  simp only [Finset.sum_add_distrib,Pi.single_zero,hx.nominal,hk.nominal,Matrix.one_apply,
    Pi.smul_apply,smul_eq_mul,basis,Pi.add_apply]
  simp [ite_mul,mul_ite,Complex.add_re,Complex.mul_re,hr,add_mul,Finset.sum_add_distrib]
  cases j <;> simp [h0,hs,mul_comm]

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
