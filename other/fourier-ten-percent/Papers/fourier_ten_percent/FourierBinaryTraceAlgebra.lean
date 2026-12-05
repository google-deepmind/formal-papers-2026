/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierBernoulliTraceMoment
public import Papers.fourier_ten_percent.FourierAlternatingBinary

/-! Trace recurrences for the centered letters of two projections. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierBinaryTraceAlgebra
open Matrix RandomDenseCompression FourierCyclicTraceMoment FourierBernoulliTraceMoment
open scoped Matrix
variable {I : Type*} [Fintype I]

/-- The coordinate and its conjugate Fourier projection read the same selector. -/
@[expose] def raw (F : Matrix I I ℂ) (σ : I → Bool) (b : Bool) : Matrix I I ℂ :=
  if b then Fᴴ * selector σ * F else selector σ

open Classical in
/-- The coordinate or conjugate projection after subtracting its scalar mean. -/
@[expose] def cen (F : Matrix I I ℂ) (ρ : ℝ) (σ : I → Bool) (b : Bool) : Matrix I I ℂ :=
  raw F σ b - ρ • (1 : Matrix I I ℂ)

theorem normalizedTrace_add (A B : Matrix I I ℂ) :
    normalizedTrace (A+B) = normalizedTrace A + normalizedTrace B := by
  simp [normalizedTrace,Matrix.trace_add,add_div]

theorem normalizedTrace_smul (c : ℝ) (A : Matrix I I ℂ) :
    normalizedTrace (c • A) = c • normalizedTrace A := by
  simp [normalizedTrace,Matrix.trace_smul,Complex.real_smul,mul_div_assoc]

open Classical in
theorem normalizedTrace_one [Nonempty I] :
    normalizedTrace (1 : Matrix I I ℂ) = 1 := by
  simp [normalizedTrace,Fintype.card_ne_zero]

/-- The dimension-normalized matrix trace as a real-linear map. -/
@[expose] def traceL : Matrix I I ℂ →ₗ[ℝ] ℂ where
  toFun := normalizedTrace
  map_add' := normalizedTrace_add
  map_smul' := normalizedTrace_smul

theorem normalizedTrace_comm (A B : Matrix I I ℂ) : normalizedTrace (A*B) =
    normalizedTrace (B*A) := by
  rw [normalizedTrace,Matrix.trace_mul_comm]; rfl

open Classical in
theorem normalizedTrace_swap (A B : Matrix I I ℂ) (k : ℕ) :
    normalizedTrace ((B*A)^(k+1)) = normalizedTrace ((A*B)^(k+1)) := by
  rw [pow_succ, ← Matrix.mul_assoc, normalizedTrace_comm _ A,
      mul_pow_mul, ← Matrix.mul_assoc, ← pow_succ']

open Classical in
theorem raw_idempotent (F : Matrix I I ℂ) (hF : F ∈ unitary (Matrix I I ℂ))
    (σ : I → Bool) (b : Bool) :
    raw F σ b * raw F σ b = raw F σ b := by
  cases b
  · exact coordP_idempotent _
  · exact (conjugate_projection _ F hF).2

private theorem centered_square {A : Type*} [Ring A] [Algebra ℝ A] (p : A)
    (hp : p * p = p) (ρ : ℝ) :
    (p - ρ • 1) * (p - ρ • 1) = (1-2*ρ) • (p-ρ • 1) + (ρ*(1-ρ)) • 1 := by
  simp only [mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,hp,smul_sub,smul_smul]
  module

open Classical in
theorem odd_recurrence (F : Matrix I I ℂ) (hF : F ∈ unitary (Matrix I I ℂ)) (ρ : ℝ)
    (σ : I → Bool) (b : Bool) (k : ℕ) :
    let A := cen F ρ σ b
    let B := cen F ρ σ (!b)
    normalizedTrace (A*(B*A)^(k+1)) = (1-2*ρ) • normalizedTrace ((A*B)^(k+1)) +
      (ρ*(1-ρ)) • normalizedTrace (B*(A*B)^k) := by
  dsimp only
  let A := cen F ρ σ b
  let B := cen F ρ σ (!b)
  have he : A*A = (1-2*ρ) • A + (ρ*(1-ρ)) • 1 := centered_square _ (raw_idempotent F hF σ b) _
  change normalizedTrace (A*(B*A)^(k+1)) = (1-2*ρ) • normalizedTrace ((A*B)^(k+1)) + _
  calc
    _ = normalizedTrace ((A*A)*(B*(A*B)^k)) := by
      rw [pow_succ, ← Matrix.mul_assoc ((B*A)^k), ← Matrix.mul_assoc A, normalizedTrace_comm _ A]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (A*A), mul_pow_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [he,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul, ← Matrix.mul_assoc,
        ← pow_succ',normalizedTrace_add,normalizedTrace_smul,normalizedTrace_smul]

open Classical in
theorem first_traces (F : Matrix I I ℂ) (hF : F ∈ unitary (Matrix I I ℂ)) (ρ : ℝ)
    (σ : I → Bool)
        (b : Bool) : normalizedTrace (cen F ρ σ b) = normalizedTrace (diagCentered ρ σ) := by
  cases b
  · rw [diagCentered_eq]; rfl
  · have hf := Unitary.mul_star_self_of_mem hF
    change F * Fᴴ = 1 at hf
    change normalizedTrace (Fᴴ*selector σ*F - ρ • (1:Matrix I I ℂ)) = _
    rw [diagCentered_eq]
    simp only [normalizedTrace,Matrix.trace_sub]
    rw [Matrix.trace_mul_cycle, hf, Matrix.one_mul]

end FourierBinaryTraceAlgebra

end

end Papers.fourier_ten_percent
