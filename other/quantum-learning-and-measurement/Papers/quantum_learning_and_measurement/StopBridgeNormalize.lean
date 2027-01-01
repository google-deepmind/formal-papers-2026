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

public import Papers.quantum_learning_and_measurement.StopBridgeDeficit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}
variable {P : Matrix b a ℂ} {W : ι → Matrix b a ℂ} {G : Mat ι}

/-- `normalize` is given by `((Real.sqrt (Fintype.card a) : ℂ)⁻¹) • WithLp.toLp 2 ((ket X)ᵀ ())`.
-/
def normalize (X : Matrix b a ℂ) : EuclideanSpace ℂ (b × a) :=
  ((Real.sqrt (Fintype.card a) : ℂ)⁻¹) • WithLp.toLp 2 ((ket X)ᵀ ())

omit [DecidableEq a] [DecidableEq b] [DecidableEq ι]

theorem normalize_inner (X Y : Matrix b a ℂ) :
    ⟪normalize X, normalize Y⟫_ℂ = hs X Y / Fintype.card a := by
  have he : (Real.sqrt (Fintype.card a) : ℂ) * (Real.sqrt (Fintype.card a) : ℂ) =
      (Fintype.card a : ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  rw [normalize,normalize,inner_smul_left,inner_smul_right,inner_matrix_col_col,hs_vec,
    map_inv₀,Complex.conj_ofReal,← mul_assoc,← mul_inv,he,div_eq_mul_inv,mul_comm]

theorem normalize_norm (X : Matrix b a ℂ) :
    ‖normalize X‖ ^ 2 = (hs X X).re / Fintype.card a := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),normalize_inner,RCLike.re_to_complex,
    Complex.div_natCast_re]

omit [Fintype b] in
theorem normalize_linear (X Y : Matrix b a ℂ) (c : ℂ) :
    normalize (X - c • Y) = normalize X - c • normalize Y := by
  ext x
  simp [normalize,ket,mul_sub]
  ring

theorem pack_square (P : Matrix b a ℂ) (W : ι → Matrix b a ℂ) :
    hs (pack P W) (pack P W) = hs P P + ∑ i, hs (W i) (W i) := by
  simp only [hs,Matrix.trace,diag_apply,Fintype.sum_prod_type,Fintype.sum_option]
  rfl

omit [Fintype a] [Fintype b] [Fintype ι] in
theorem pack_linear (P X : Matrix b a ℂ) (W Y : ι → Matrix b a ℂ) (c : ℂ) :
    pack (X-c • P) (fun i => Y i - c • W i) = pack X Y - c • pack P W := by
  ext x ⟨i,j⟩
  cases i <;> rfl

theorem cut_error (P X : Matrix b a ℂ) (W Y : ι → Matrix b a ℂ) (c : ℂ)
    {j : ℕ} (hr : (pack X Y).rank ≤ j) :
    ‖c‖ ^ 2 * deficit P W j ≤ ‖normalize X - c • normalize P‖ ^ 2 +
      ∑ i, ‖normalize (Y i) - c • normalize (W i)‖ ^ 2 := by
  have hh := best_rank (pack P W) c hr
  rw [← pack_linear,pack_square,Complex.add_re,Complex.re_sum] at hh
  simp only [← normalize_linear,normalize_norm,deficit,← Finset.sum_div,
    ← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
