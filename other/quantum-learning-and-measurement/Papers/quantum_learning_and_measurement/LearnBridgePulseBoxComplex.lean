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

public import Papers.quantum_learning_and_measurement.LearnBridgePulseBoxReal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Expansion of arbitrary bounded complex filters by their physical quadratures
-/

open Finset MeasureTheory
open scoped ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Control
namespace Spin
namespace Rectangle
open Series Probe Volterra Mesh ProductTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m d p q : ℕ} {a b T δ R : ℝ}
    {M : Bath E a} {N : Bath F a} {J : Letters n} {s : Fin n → Bool}
    {g : Fin n → ℝ → ℝ} {r : Cells n m}

open scoped Classical in
/-- `phase` is given by `if imag then Complex.I else 1`. -/
def phase (imag : Bool) : ℂ := if imag then Complex.I else 1

open scoped Classical in
/-- `project` is given by `report (b i) (u i t)`. -/
def project (u : Fin n → ℝ → ℂ) (b : Fin n → Bool) (i : Fin n) (t : ℝ) :=
  report (b i) (u i t)

open scoped Classical in
/-- `allowed` is given by `∀ i, Measurable (u i) ∧ ∀ t, ‖u i t‖ ≤ 1`. -/
def allowed (u : Fin n → ℝ → ℂ) :=
  ∀ i, Measurable (u i) ∧ ∀ t, ‖u i t‖ ≤ 1

variable {u : Fin n → ℝ → ℂ}

open scoped Classical in
theorem project_legal (hu : allowed u) (b : Fin n → Bool) : Legal (project u b) :=
  fun i => ⟨(report (b i)).continuous.measurable.comp (hu i).1,
    fun t => (abs_report _ _).trans ((hu i).2 t)⟩

open scoped Classical in
/-- `rotation` is given by `∏ i, phase (b i)`. -/
def rotation (b : Fin n → Bool) := ∏ i, phase (b i)

open scoped Classical in
theorem rotation_norm (b : Fin n → Bool) : ‖rotation b‖ = 1 := by
  rw [rotation,norm_prod]
  refine prod_eq_one fun i _ => ?_
  unfold phase
  split <;> simp

open scoped Classical in
theorem component (x : ℂ) : ∑ b, phase b * report b x = x := by
  rw [Fintype.sum_bool]
  change Complex.I * (x.im:ℂ) + (1:ℂ) * x.re = x
  rw [one_mul,mul_comm,add_comm,Complex.re_add_im]

open scoped Classical in
theorem expand (u : Fin n → ℝ → ℂ) (x : Times n) :
    ∏ i, u i (x i) = ∑ b : Fin n → Bool, rotation b * test (project u b) x := by
  refine (prod_congr rfl fun i _ => (component (u i (x i))).symm).trans ?_
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun b _ => by
    simp only [prod_mul_distrib,rotation,test,Complex.ofReal_prod,project]

open scoped Classical in
theorem combine (hu : allowed u) (r : Cells n m) (T : ℝ) (f : Times n → ℂ)
    (hf : ∀ g : Fin n → ℝ → ℝ, Legal g →
      IntegrableOn (fun x => f x * (test g x:ℂ)) (box T r))
    (he : ∀ g : Fin n → ℝ → ℝ, Legal g →
      ‖∫ x in box T r, f x * (test g x:ℂ)‖ ≤ δ) :
    ‖∫ x in box T r, f x * ∏ i, u i (x i)‖ ≤ 2^n * δ := by
  have eq (x : Times n) : f x * ∏ i, u i (x i) =
      ∑ b : Fin n → Bool, rotation b * (f x * (test (project u b) x:ℂ)) := by
    rw [expand,mul_sum]
    exact sum_congr rfl fun b _ => mul_left_comm _ _ _
  simp_rw [eq]
  rw [integral_finsetSum _ fun b _ => (hf _ (project_legal hu b)).const_mul _]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => δ) fun b _ => ?_).trans_eq ?_)
  · rw [integral_const_mul,norm_mul,rotation_norm,one_mul]
    exact he _ (project_legal hu b)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rfl


end Rectangle
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
