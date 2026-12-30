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

public import Papers.quantum_learning_and_measurement.CombFactorBounded
public import Papers.quantum_learning_and_measurement.CombFactorRational

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The tester dual and converse for bounded analytic amplitudes

The trial class is specified in the original real frequency variable.
We integrate the exact completed square, including the mixed term, for
rectangular amplitudes with arbitrary reference. This does not assume
nonsingularity or continuity at the distinguished point at infinity.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix MeasureTheory Real
open scoped Matrix ComplexOrder

variable {I R : Type} {κ : ℝ}

/-- `Admissible` is given by `∀ i j, FrequencyTrial (fun x => Z x i j)`. -/
def Admissible (Z : ℝ → Matrix I I ℂ) : Prop :=
  ∀ i j, FrequencyTrial (fun x => Z x i j)

/-- `RationalMatrix` is given by `∀ i r, DiskRational (fun z => M z i r)`. -/
def RationalMatrix (M : ℂ → Matrix I R ℂ) : Prop :=
  ∀ i r, DiskRational (fun z => M z i r)

/-- `pullback` is given by `(cayley κ x - 1)^2 • M (cayley κ x)`. -/
def pullback (κ : ℝ) (M : ℂ → Matrix I R ℂ) (x : ℝ) : Matrix I R ℂ :=
  (cayley κ x - 1)^2 • M (cayley κ x)

theorem RationalMatrix.analytic {M : ℂ → Matrix I R ℂ} (hm : RationalMatrix M) :
    AnalyticMatrix M :=
  fun i r _ hz => (hm i r).analytic (mem_disk.mp hz)

theorem RationalMatrix.admissible {M : ℂ → Matrix I I ℂ} (hm : RationalMatrix M)
    (hk : 0 < κ) : Admissible (pullback κ M) :=
  fun i j => FrequencyTrial.of_disk hk (hm i j)

theorem Admissible.factor {Z : ℝ → Matrix I I ℂ} (hz : Admissible Z) (hk : 0 < κ) :
    ∃ M, RationalMatrix M ∧ Z = pullback κ M := by
  choose f hf he using fun i j => (hz i j).to_disk hk
  refine ⟨fun z => of (fun i j => f i j z), hf, ?_⟩
  funext x
  ext i j
  exact congrFun (he i j) x

theorem AnalyticMatrix.times_zero {M : ℂ → Matrix I R ℂ} (hm : AnalyticMatrix M) :
    AnalyticMatrix (fun z => (z - 1)^2 • M z) := by
  intro i r z hz
  simp only [Matrix.smul_apply, smul_eq_mul]
  have h : AnalyticAt ℂ (fun y : ℂ => y - 1) z := analyticAt_id.sub analyticAt_const
  exact (h.pow 2).mul (hm i r z hz)

variable [Fintype I] [Fintype R]

/-- Dual integrand from the Choi response alone. -/
def dualPoint (F J Z : Matrix I I ℂ) : ℝ :=
  (trace (F * (Z * J + J * Zᴴ - Z * J * Zᴴ))).re

/-- `score` is given by `(∫ x : ℝ, dualPoint F (J (cayley κ x)) (Z x)) / (2 * π)`. -/
def score (κ : ℝ) (F : Matrix I I ℂ) (J : ℂ → Matrix I I ℂ)
    (Z : ℝ → Matrix I I ℂ) : ℝ :=
  (∫ x : ℝ, dualPoint F (J (cayley κ x)) (Z x)) / (2 * π)

/-- `dualValues` is given by `{a | ∃ Z, Admissible Z ∧ score κ F J Z = a}`. -/
def dualValues (κ : ℝ) (F : Matrix I I ℂ) (J : ℂ → Matrix I I ℂ) : Set ℝ :=
  {a | ∃ Z, Admissible Z ∧ score κ F J Z = a}

/-- Pointwise squared residual in the purified amplitude. -/
def residual (κ : ℝ) (F : Matrix I I ℂ) (V : ℂ → Matrix I R ℂ)
    (L : Matrix I R ℂ) (Z : ℝ → Matrix I I ℂ) (x : ℝ) : ℝ :=
  weight F (V (cayley κ x) - L - Z x * V (cayley κ x))

variable {F : Matrix I I ℂ}

theorem dualPoint_gram (hf : F.PosSemidef) (V : Matrix I R ℂ) (Z : Matrix I I ℂ) :
    dualPoint F (V * Vᴴ) Z =
      2 * (trace (F * (Z * V) * Vᴴ)).re - weight F (Z * V) := by
  rw [dualPoint, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add,
    Complex.sub_re, Complex.add_re, ← Matrix.mul_assoc Z, ← Matrix.mul_assoc F,
    Matrix.mul_assoc V, ← conjTranspose_mul, ← Matrix.mul_assoc F V,
    trace_swap_re hf V (Z * V), weight, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  ring

theorem completed_square (hf : F.PosSemidef) (V L : Matrix I R ℂ) (Z : Matrix I I ℂ) :
    dualPoint F (V * Vᴴ) Z + weight F (V - L - Z * V) =
      weight F (V - L) + 2 * (trace (F * (Z * V) * Lᴴ)).re := by
  rw [dualPoint_gram hf, weight_sub hf (V - L), trace_swap_re hf (V - L) (Z * V),
    conjTranspose_sub, Matrix.mul_sub, trace_sub, Complex.sub_re]
  ring

theorem tested_integrable (hk : 0 < κ) (F : Matrix I I ℂ)
    {M : ℂ → Matrix I I ℂ} (hm : AnalyticMatrix M)
    {V W : ℂ → Matrix I R ℂ} (hv : BoundedMatrix V) (hw : BoundedMatrix W) :
    Integrable (fun x =>
      (trace (F * (pullback κ M x * V (cayley κ x)) * (W (cayley κ x))ᴴ)).re) := by
  have h := (((analytic_const F).transfer.bounded.mul (hm.transfer.bounded.mul hv)).mul
    hw.adjoint).trace.integrable hk
  simp only [pullback, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  exact h.re

theorem dual_integrable (hk : 0 < κ) (hf : F.PosSemidef)
    {V : ℂ → Matrix I R ℂ} (hv : BoundedMatrix V)
    {Z : ℝ → Matrix I I ℂ} (hz : Admissible Z) :
    Integrable (fun x => dualPoint F (V (cayley κ x) * (V (cayley κ x))ᴴ) (Z x)) := by
  obtain ⟨M, hm, rfl⟩ := hz.factor hk
  simp only [dualPoint_gram hf, weight]
  have h := tested_integrable hk F hm.analytic hv hv
  have h' := tested_integrable hk F hm.analytic hv (hm.analytic.times_zero.transfer.bounded.mul hv)
  simp only [pullback] at h h' ⊢
  exact (h.const_mul (2 : ℝ)).sub h'

/-- The reference mixed term integrates to zero by lower-half-plane
analyticity. No invertibility or boundary value at infinity is used. -/
theorem mixed_zero (hk : 0 < κ) (F : Matrix I I ℂ)
    {V : ℂ → Matrix I R ℂ} (hv : Transfer V) (L : Matrix I R ℂ)
    {Z : ℝ → Matrix I I ℂ} (hz : Admissible Z) :
    let g := fun x => (trace (F * (Z x * V (cayley κ x)) * Lᴴ)).re
    Integrable g ∧ (∫ x, g x) = 0 := by
  obtain ⟨M, hm, rfl⟩ := hz.factor hk
  let f := fun z => trace (F * (M z * V z) * Lᴴ)
  have hf : TransferEntry f := (((analytic_const F).transfer.mul
    (hm.analytic.transfer.mul hv)).mul (analytic_const Lᴴ).transfer).trace
  have hr : (∫ x, (weighted κ f x).re) = 0 := by
    calc
      _ = (∫ x, weighted κ f x).re := integral_re (hf.integrable hk)
      _ = 0 := by rw [hf.integral_zero hk, Complex.zero_re]
  have hi : Integrable (fun x => (weighted κ f x).re) := (hf.integrable hk).re
  have he : (fun x => (trace (F * (pullback κ M x * V (cayley κ x)) * Lᴴ)).re) =
      fun x => (weighted κ f x).re := by
    funext x
    simp only [pullback, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
      weighted, f]
  dsimp only
  rw [he]
  exact ⟨hi, hr⟩

/-- Integrate the completed square. The energy input here is precisely
integrability of the reference displacement, not a dual inequality. -/
theorem dual_identity (hk : 0 < κ) (hf : F.PosSemidef)
    {V : ℂ → Matrix I R ℂ} (hv : Transfer V) (L : Matrix I R ℂ)
    (he : Integrable (fun x => weight F (V (cayley κ x) - L)))
    {J : ℂ → Matrix I I ℂ}
    (hj : ∀ x, V (cayley κ x) * (V (cayley κ x))ᴴ = J (cayley κ x))
    {Z : ℝ → Matrix I I ℂ} (hz : Admissible Z) :
    Integrable (residual κ F V L Z) ∧
    score κ F J Z = energy κ F V L - (∫ x, residual κ F V L Z x) / (2 * π) := by
  let s := fun x => dualPoint F (J (cayley κ x)) (Z x)
  let a := fun x => weight F (V (cayley κ x) - L)
  let b := fun x => (trace (F * (Z x * V (cayley κ x)) * Lᴴ)).re
  have hs : Integrable s := by
    simp only [s, ← hj]
    exact dual_integrable hk hf hv.bounded hz
  obtain ⟨hb, hb0⟩ := mixed_zero hk F hv L hz
  have hab : Integrable (fun x => a x + 2 * b x) := he.add (hb.const_mul 2)
  have hp : residual κ F V L Z = fun x => a x + 2 * b x - s x := by
    funext x
    dsimp only [residual, a, b, s]
    rw [← hj, eq_sub_iff_add_eq, add_comm]
    exact completed_square hf _ _ _
  refine ⟨hp.symm ▸ hab.sub hs, ?_⟩
  have hr : (∫ x, residual κ F V L Z x) = (∫ x, a x) - ∫ x, s x := by
    rw [hp, integral_sub hab hs, integral_add he (hb.const_mul 2), integral_const_mul, hb0]
    simp [a]
  change (∫ x, s x) / (2 * π) = (∫ x, a x) / (2 * π) - _
  rw [hr, sub_div, sub_sub_cancel]

theorem converse (hk : 0 < κ) (hf : F.PosSemidef)
    {V : ℂ → Matrix I R ℂ} (hv : Transfer V) (L : Matrix I R ℂ)
    (he : Integrable (fun x => weight F (V (cayley κ x) - L)))
    {J : ℂ → Matrix I I ℂ}
    (hj : ∀ x, V (cayley κ x) * (V (cayley κ x))ᴴ = J (cayley κ x)) :
    energy κ F V L ∈ upperBounds (dualValues κ F J) := by
  rintro _ ⟨Z, hz, rfl⟩
  rw [(dual_identity hk hf hv L he hj hz).2]
  apply sub_le_self
  exact div_nonneg (integral_nonneg (fun _ => weight_nonneg hf _)) (by positivity)

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
