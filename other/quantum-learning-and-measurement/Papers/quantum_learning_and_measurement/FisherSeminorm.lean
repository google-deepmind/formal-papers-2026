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

public import Papers.quantum_learning_and_measurement.FisherChange
public import Papers.quantum_learning_and_measurement.FisherMinimax

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Convexity of the amplitude seminorm and concavity in the tester
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

omit [DecidableEq n] [DecidableEq k] in
theorem amp_nonneg (F : Mat n) (A : Matrix n k ℂ) : 0 ≤ amp F A :=
  Real.sqrt_nonneg _

omit [DecidableEq n] [DecidableEq k] in
theorem amp_triangle (hf : F.PosSemidef) (A B : Matrix n k ℂ) :
    amp F (A+B) ≤ amp F A + amp F B := by
  have hz := join_gram Aᴴ Bᴴ
  simp only [conjTranspose_conjTranspose] at hz
  have h1 := block_cauchy hf hz
  have h2 : rp F (A*Bᴴ) ≤ amp F A*amp F B := by
    apply (Complex.re_le_norm _).trans
    apply le_of_sq_le_sq _ (mul_nonneg (amp_nonneg _ _) (amp_nonneg _ _))
    rw [mul_pow,amp_sq hf,amp_sq hf]
    exact h1
  have h3 : rp F (B*Aᴴ) = rp F (A*Bᴴ) := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
      rp_conj hf.isHermitian (A*Bᴴ)
  apply le_of_sq_le_sq _ (add_nonneg (amp_nonneg _ _) (amp_nonneg _ _))
  rw [amp_sq hf,add_sq,amp_sq hf,amp_sq hf]
  simp only [ampSq,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,rp_add,h3]
  linarith

omit [DecidableEq n] [DecidableEq k] in
theorem amp_scale (hf : F.PosSemidef) (A : Matrix n k ℂ) {a : ℝ} (ha : 0 ≤ a) :
    amp F (a • A) = a*amp F A := by
  apply (sq_eq_sq₀ (amp_nonneg _ _) (mul_nonneg ha (amp_nonneg _ _))).mp
  rw [amp_sq hf,mul_pow,amp_sq hf]
  simp only [ampSq,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,rp_smul]
  ring

omit [DecidableEq n] [DecidableEq k] in
theorem amp_I (F : Mat n) (A : Matrix n k ℂ) :
    amp F (Complex.I • A) = amp F A := by
  unfold amp ampSq
  simp only [conjTranspose_smul,Complex.star_def,Complex.conj_I,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem mixture_square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1) (x y : ℝ) :
    (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
  have h : (a*x+b*y)^2 + a*b*(x-y)^2 = (a+b)*(a*x^2+b*y^2) := by ring
  rw [he,one_mul] at h
  exact h ▸ le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y)))

omit [DecidableEq k] in
theorem amp_concave (hf : tester V F) (hg : tester V G) (A : Matrix n k ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1) :
    a*amp F A + b*amp G A ≤ amp (a • F + b • G) A := by
  apply le_of_sq_le_sq _ (amp_nonneg _ _)
  apply (mixture_square ha hb he _ _).trans
  rw [amp_sq hf.1,amp_sq hg.1,amp_sq (tester.mix hf hg ha hb he).1]
  simp only [ampSq, rp_comm _ (A*Aᴴ),rp_add,rp_smul]
  exact le_rfl


omit [Fintype n] [DecidableEq n] [DecidableEq k] in
theorem twist_mix (U W : Matrix n k ℂ) (h g : Mat k) {a b : ℝ} (he : a + b = 1) :
    twist U W (a • h + b • g) = a • twist U W h + b • twist U W g := by
  have hz : a • W + b • W = W := by rw [← add_smul,he,one_smul]
  simp only [twist,Matrix.mul_add,Matrix.mul_smul, smul_add,smul_comm Complex.I a,
    smul_comm Complex.I b]
  rw [add_add_add_comm (a • W),hz]

omit [DecidableEq n] [DecidableEq k] in
theorem twist_tag_mix (U W : Matrix n k ℂ) (S : Mat n) (h g : Mat k)
    {a b : ℝ} (he : a + b = 1) :
    tag U (twist U W (a • h+b • g)) S =
    a*tag U (twist U W h) S + b*tag U (twist U W g) S := by
  rw [twist_mix U W h g he]
  simp [tag,Matrix.add_mul,Matrix.smul_mul]

omit [DecidableEq n] [DecidableEq k] in
theorem twist_amp_mix (hf : F.PosSemidef) (U W : Matrix n k ℂ) (h g : Mat k)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1) :
    amp F (twist U W (a • h+b • g)) ≤
    a*amp F (twist U W h) + b*amp F (twist U W g) := by
  rw [twist_mix U W h g he,← amp_scale hf _ ha,← amp_scale hf _ hb]
  exact amp_triangle hf _ _

theorem all_gauges (k : Type) : Convex ℝ {h : Mat k | h.IsHermitian} :=
  fun _ hh _ hg _ _ _ _ _ => Matrix.IsHermitian.add (Matrix.IsHermitian.smul hh (by simp
      [IsSelfAdjoint]))
    (Matrix.IsHermitian.smul hg (by simp [IsSelfAdjoint]))

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
