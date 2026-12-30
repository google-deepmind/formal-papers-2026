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

public import Papers.quantum_learning_and_measurement.OrderRational

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Transferring the eight-by-eight certificates to complex amplitudes
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


/-- Abbreviation for `Matrix (Fin 8) (Fin 8) ℂ`. -/
abbrev CM := Matrix (Fin 8) (Fin 8) ℂ

/-- `toC` is given by `M.map (Rat.castHom ℂ)`. -/
def toC (M : QMatrix) : CM := M.map (Rat.castHom ℂ)

theorem toC_apply (M : QMatrix) (i j : Fin 8) : toC M i j = (M i j : ℂ) := rfl

theorem toC_mul (M N : QMatrix) : toC (M*N) = toC M * toC N := Matrix.map_mul

theorem toC_one : toC 1 = 1 := Matrix.map_one _ (map_zero (Rat.castHom ℂ)) (map_one _)

theorem toC_sub (M N : QMatrix) : toC (M-N) = toC M - toC N :=
  Matrix.map_sub _ (map_sub (Rat.castHom ℂ)) M N

theorem toC_neg (M : QMatrix) : toC (-M) = -toC M :=
  Matrix.map_neg _ (map_neg (Rat.castHom ℂ)) M

theorem toC_adj (M : QMatrix) : toC Mᵀ = (toC M)ᴴ := by
  ext i j
  simp [toC_apply]

theorem toC_four (M : QMatrix) : toC ((4 : ℚ) • M) = (4 : ℂ) • toC M := by
  ext i j
  simp [toC_apply]

theorem toC_diag (d : Fin 8 → ℚ) :
    toC (diagonal d) = diagonal (fun i => (d i : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [toC_apply,h]

theorem toC_pos {d : Fin 8 → ℚ} (h : ∀ i, 0 < d i) :
    (toC (diagonal d)).PosDef := by
  rw [toC_diag]
  apply PosDef.diagonal
  intro i
  rw [← Complex.ofReal_ratCast]
  exact_mod_cast h i

theorem factor_positive {C M L W : QMatrix} {d : Fin 8 → ℚ}
    (h : ∀ i, 0 < d i) (hi : L * W = 1)
    (hl : L * diagonal d = M) (hm : M * Lᵀ = C) :
    (toC C).PosDef := by
  have inv := congrArg toC hi
  rw [toC_mul,toC_one] at inv
  rw [← hm, ← hl, toC_mul, toC_mul, toC_adj]
  apply (toC_pos h).mul_mul_conjTranspose_same
  intro v w hv
  have e := congrArg (fun x : Fin 8 → ℂ => x ᵥ* toC W) hv
  change (v ᵥ* toC L) ᵥ* toC W = (w ᵥ* toC L) ᵥ* toC W at e
  rwa [vecMul_vecMul, vecMul_vecMul, inv, vecMul_one, vecMul_one] at e

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
