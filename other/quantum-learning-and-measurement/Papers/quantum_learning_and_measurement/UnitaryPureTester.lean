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

public import Papers.quantum_learning_and_measurement.UnitaryPureCircuit
public import Papers.quantum_learning_and_measurement.UnitaryPure

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Joint effects of the fixed order circuit

Taking the outer product of the conjugate of each row gives positive
effects on the unscaled product Choi space. Their sum is exactly the
Gram matrix of the transfer. Hence this tester has the same law for
every sensor value, including away from the nominal parameter.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {Ω h : Type}

/-- `pureEffect` is given by `vecMulVec (star (D.row y)) (D.row y)`. -/
def pureEffect (D : Matrix Ω h ℂ) (y : Ω) : Mat h :=
  vecMulVec (star (D.row y)) (D.row y)

lemma pureEffect_positive (D : Matrix Ω h ℂ) (y : Ω) : (pureEffect D y).PosSemidef := by
  simpa only [pureEffect, star_star] using posSemidef_vecMulVec_self_star (star (D.row y))

lemma pureEffect_sum [Fintype Ω] (D : Matrix Ω h ℂ) : ∑ y, pureEffect D y = Dᴴ * D := by
  ext i j
  rw [Matrix.sum_apply, Matrix.mul_apply]
  rfl

lemma pureEffect_eval [Fintype h] (D : Matrix Ω h ℂ) (v : h → ℂ) (y : Ω) :
    rp (pureEffect D y) (vecMulVec v (star v)) = ‖(D *ᵥ v) y‖ ^ 2 := by
  have hstar : star v ⬝ᵥ star (D.row y) = star (D.row y ⬝ᵥ v) := by
    simp only [dotProduct, star_sum, star_mul, Pi.star_apply]
  rw [rp, trace_outer, pureEffect, vecMulVec_mulVec, dotProduct_smul, hstar, Matrix.mulVec_apply]
  change (star (D.row y ⬝ᵥ v) * (D.row y ⬝ᵥ v)).re = _
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
    Complex.normSq_apply]
  ring

variable {n q : Type} [Fintype n] [DecidableEq n] [Fintype Ω]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n}

theorem PureNormalized.tester {D : Matrix Ω (Slots m n) ℂ} (hn : PureNormalized D) :
    JointTester (pureEffect D) := by
  refine ⟨pureEffect_positive D, fun C hc => ?_⟩
  rw [pureEffect_sum]
  exact hn C hc

variable [Fintype q] [DecidableEq q]

/-- The pure strategy is a genuine joint tester on the same outcome set.
Normalization holds for every independent choice of input channels. -/
theorem pureLaw_joint (hm : 0 < m) (hu : (f 0)ᴴ * f 0 = 1)
    {B : Matrix n q ℂ} (hb : ‖pureVec B‖ = 1)
    {R : Matrix Ω (n × q) ℂ} (hr : Rᴴ * R = 1) :
    ∃ H : Ω → Mat (Slots m n), JointTester H ∧ outputLaw H f = pureLaw m f B R := by
  obtain ⟨W,hn,hw⟩ := pure_transfer hu hb hm
  refine ⟨pureEffect (R * W),(hn.compose hr).tester,?_⟩
  funext θ y
  rw [outputLaw, product_outer, pureEffect_eval, ← Matrix.mulVec_mulVec, hw]
  rfl


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
