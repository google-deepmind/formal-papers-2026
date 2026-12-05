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

public import Papers.fourier_ten_percent.FourierFreeModelStageData
public import Papers.fourier_ten_percent.FourierFreeModelObserved
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The signed affine polynomial in the effective and true Bernoulli color
projections evaluates to the actual reveal pencil and its free counterpart. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Matrix FourierScalarRevealPencil FourierBinaryBranch FourierPencilComparison
    FourierCenteredWords
open scoped Classical

/-- The zero-valued Bernoulli color contributes no term. -/
def stageTerms (e x : ℝ) : Terms Bool (Fin 3) :=
  [(-x,[]),(e,[(false,0)]),(1,[(false,2)]),(e,[(true,0)]),(1,[(true,2)])]

theorem stageTerms_affine (e x : ℝ) : ∀ u ∈ stageTerms e x, u.2.length ≤ 1 := by
  intro u hu
  simp only [stageTerms,List.mem_cons,List.mem_nil_iff,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl <;> simp

theorem stageTerms_mass (e x : ℝ) : mass (stageTerms e x) = |x| + 2*|e|+2 := by
  simp [stageTerms,mass]
  ring

private theorem eval_terms {A : Type*} [Ring A] [Algebra ℝ A] (P : Bool×Fin 3 → A) (e x : ℝ) :
    eval P (stageTerms e x) =
      (-x) • 1 + (e • P (false,0)+P (false,2)) + (e • P (true,0)+P (true,2)) := by
  simp [stageTerms,eval,evaluate,word]
  abel

private theorem free_two_atoms (p : Mass (Fin 3)) (ρ u : ℝ) (s : Bool) :
    effective ρ u • freeAtoms (repeatedMass p) (s,0) + freeAtoms (repeatedMass p) (s,2) =
    colorOperator (repeatedMass p) s (fun j => (dilutedValues ρ u j : ℂ)) := by
  unfold freeAtoms atomProjection
  rw [← Complex.coe_smul (effective ρ u),← colorOperator_smul,← colorOperator_add]
  congr 1
  ext j
  fin_cases j <;> simp [dilutedValues,Pi.single_apply]

theorem stageTerms_free (p : Mass (Fin 3)) (ρ u x : ℝ) :
    eval (freeAtoms (repeatedMass p)) (stageTerms (effective ρ u) x) =
      scalarFreeSum p (dilutedValues ρ u) - algebraMap ℂ _ (x:ℂ) := by
  rw [eval_terms,free_two_atoms,free_two_atoms,Algebra.algebraMap_eq_smul_one,Complex.coe_smul]
  unfold scalarFreeSum
  rw [neg_smul]
  abel

variable {I : Type*} [Fintype I] {N : ℕ}

private theorem sampled_two_atoms (U : Matrix I I ℂ) (stage : ℕ) (τ : I → Fin (N+1) × Bool)
    (ρ x : ℝ) (s : Bool) :
    upperEffective ρ x • sampledAtoms (stageBases U) (fun _ _ z => stageAtom stage z) τ (s,0) +
      sampledAtoms (stageBases U) (fun _ _ z => stageAtom stage z) τ (s,2) =
      stageBases U s * RandomHermitianBorder.realDiag (values τ (upperEffective ρ) stage x) *
      (stageBases U s)ᴴ := by
  unfold sampledAtoms RandomHermitianBorder.realDiag
  simp only [← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.add_mul,← Matrix.mul_add]
  congr 2
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_diagonal,Matrix.smul_apply,Complex.real_smul]
  rw [← stageAtom_values τ ρ x stage j]
  have coeff (k : Fin 3) :
      ((upperEffective ρ x : ℂ)*stageBases U s i j*(if k=0 then 1 else 0) +
        stageBases U s i j*(if k=2 then 1 else 0)) =
        stageBases U s i j * (dilutedValues ρ (parameter ρ x) k : ℂ) := by
    fin_cases k <;> simp [dilutedValues,upperEffective,mul_comm]
  exact coeff _

theorem stageTerms_sampled (U : Matrix I I ℂ) (stage : ℕ) (τ : I → Fin (N+1) × Bool)
    (ρ x : ℝ) :
    eval (sampledAtoms (stageBases U) (fun _ _ z => stageAtom stage z) τ)
      (stageTerms (upperEffective ρ x) x) = pencil U τ (upperEffective ρ) stage x := by
  rw [eval_terms,sampled_two_atoms,sampled_two_atoms]
  simp only [stageBases,conjTranspose_one,conjTranspose_conjTranspose,Matrix.one_mul,
    Matrix.mul_one,pencil,RandomHermitianGap.shift,Complex.ofReal_neg,neg_smul,Complex.coe_smul]
  abel

end FourierFreeModel

end

end Papers.fourier_ten_percent
