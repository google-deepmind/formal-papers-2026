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

public import Papers.fourier_ten_percent.FourierScalarRevealPencil
public import Papers.fourier_ten_percent.FourierDilutedBinary

/-! The common-site color used in both bases of the finite reveal pencil. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Matrix FourierMatrixConcentrationHistory FourierScalarRevealPencil FourierBinaryBranch

/-- Effective, observed zero, and observed one, in the order used by the
three-atom diluted marginal. -/
@[expose] def stageAtom {N : ℕ} (stage : ℕ) (z : Fin (N + 1) × Bool) : Fin 3 :=
  (observed stage z).elim 0 (fun b => if b then 2 else 1)

/-- The identity basis for the first factor and the conjugate transpose of `U` for the
second. -/
@[expose] def stageBases {I : Type*} [DecidableEq I] (U : Matrix I I ℂ) : Bool → Matrix I I ℂ
  | false => 1
  | true => Uᴴ

theorem stageBases_unitary {I : Type*} [Fintype I] [DecidableEq I] (U : Matrix I I ℂ)
    (hu : U ∈ unitary (Matrix I I ℂ)) (s : Bool) :
    (stageBases U s)ᴴ * stageBases U s = 1 := by
  cases s
  · simp [stageBases]
  · simpa [stageBases, Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hu

theorem stageAtom_values {I : Type*} {N : ℕ} (τ : I → Fin (N + 1) × Bool)
    (ρ x : ℝ) (stage : ℕ) (i : I) :
    dilutedValues ρ (parameter ρ x) (stageAtom stage (τ i)) =
      values τ (upperEffective ρ) stage x i := by
  unfold stageAtom values
  cases h : observed stage (τ i) with
  | none => rfl
  | some b => cases b <;> rfl

end FourierFreeModel

end

end Papers.fourier_ten_percent
