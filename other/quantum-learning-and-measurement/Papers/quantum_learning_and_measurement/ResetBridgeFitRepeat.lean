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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitTrial

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

variable {α β γ ι : Type} {R N M : ℕ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : E} {a : Ω → E} {p : Eval n E}


/-- `repeatSum` in the companion construction. -/
def repeatSum (p : Eval n E) : ℕ → Eval n E
  | 0 => ret 0
  | k+1 => bind (repeatSum p k) (fun x => mapped p (fun y => x+y))

/-- `average` is given by `mapped (repeatSum p k) (fun x => (k:ℝ)⁻¹ • x)`. -/
def average (p : Eval n E) (k : ℕ) : Eval n E :=
  mapped (repeatSum p k) (fun x => (k:ℝ)⁻¹ • x)

omit [Nonempty n] [InnerProductSpace ℝ E] in
theorem Lab.repeatSum (hp : Lab V R N p) (k : ℕ) :
    Lab V R (k*N) (Fit.repeatSum p k) := by
  induction k with
  | zero =>
    rw [zero_mul,Fit.repeatSum]
    exact Lab.pure _
  | succ k ih =>
    rw [Nat.succ_mul,Fit.repeatSum]
    exact Lab.chain ih (fun _ => hp.map _)

omit [Nonempty n] in
theorem Lab.average (hp : Lab V R N p) (k : ℕ) :
    Lab V R (k*N) (Fit.average p k) := (hp.repeatSum k).map _

lemma add_risk {L : (E → ℝ) → ℝ} (hL : Expectation L) (hm : Centered L μ) (x a : E) :
    L (fun y => risk (a+μ) (x+y)) = risk a x + L (risk μ) := by
  have he (y : E) : risk (a+μ) (x+y) =
      (risk a x + 2 * inner ℝ (x-a) (y-μ)) + risk μ y := by
    simp only [risk,add_sub_add_comm,norm_add_sq_real]
  simp only [he]
  rw [hL.add,hL.const_add,hL.smul,hm,mul_zero,add_zero]

omit [Nonempty n] in
theorem Lab.sum_risk (hp : Lab V R N p) (hx : proc V X) (hm : Centered (p X) μ) (k : ℕ) :
    Fit.repeatSum p k X (risk ((k:ℝ) • μ)) = k * p X (risk μ) := by
  induction k with
  | zero => simp [Fit.repeatSum,ret,risk]
  | succ k ih =>
    rw [Fit.repeatSum,bind,Nat.cast_succ,add_smul,one_smul]
    simp only [mapped, add_risk (hp.expectation hx) hm]
    rw [((hp.repeatSum k).expectation hx).add_const,ih,add_mul,one_mul]

omit [Nonempty n] in
theorem Lab.avg_risk (hp : Lab V R N p) (hx : proc V X) (hm : Centered (p X) μ) (hk : 0 < k) :
    Fit.average p k X (risk μ) = p X (risk μ) / k := by
  have hk' : 0 < (k:ℝ) := by positivity
  have h (y : E) :
      risk μ ((k:ℝ)⁻¹ • y) = ((k:ℝ)⁻¹)^2 * risk ((k:ℝ) • μ) y := by
    rw [risk,risk,← mul_pow,← Real.norm_of_nonneg (inv_nonneg.mpr hk'.le),← norm_smul,
      smul_sub,inv_smul_smul₀ hk'.ne',Real.norm_of_nonneg (inv_nonneg.mpr hk'.le)]
  simp only [Fit.average,mapped,h]
  rw [((hp.repeatSum k).expectation hx).smul,hp.sum_risk hx hm]
  field_simp

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
