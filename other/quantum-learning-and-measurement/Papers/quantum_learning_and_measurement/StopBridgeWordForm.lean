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

public import Papers.quantum_learning_and_measurement.StopBridgeNoiseFamily

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}

/-- `WordForm` is given by `∃ c : Slots n D → ℂ, ∀ V : Mat D, F V = ∑ s, c s * productKet n V s`.
-/
def WordForm (F : Mat D → ℂ) (n : ℕ) :=
  ∃ c : Slots n D → ℂ, ∀ V : Mat D, F V = ∑ s, c s * productKet n V s

/-- `Expansion` is given by `∀ y, WordForm (fun V => F V y) (N y)`. -/
def Expansion (F : Mat D → Y → ℂ) (N : Y → ℕ) :=
  ∀ y, WordForm (fun V => F V y) (N y)

omit [Fintype I] [DecidableEq D] [Fintype Y] in
theorem expansion_rows (K : Y → Matrix I (Slots n D) ℂ) :
    Expansion (row K) (fun _ => n) :=
  fun u => ⟨fun s => K u.1 u.2 s,fun _ => rfl⟩

omit [Fintype D] [DecidableEq D] in
theorem product_scale (V : Mat D) (s : Slots n D) (c : ℂ) :
    productKet n (c • V) s = c^n * productKet n V s := by
  simp only [productKet,choiKet,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin]

omit [DecidableEq D] in
theorem WordForm.scale {G : Mat D → ℂ} (h : WordForm G n) (V : Mat D) (c : ℂ) :
    G (c • V) = c^n * G V := by
  obtain ⟨g,hg⟩ := h
  simp only [hg,product_scale,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype D] in
theorem product_diagonal (s : Slots n D) (u : D → ℂ) :
    productKet n (Matrix.diagonal u) s =
      productKet n (1:Mat D) s * ∏ j, u (s j).1 := by
  rw [productKet,productKet,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [choiKet,Matrix.diagonal_apply,Matrix.one_apply]
  split <;> simp

theorem Expansion.path (hf : Expansion F N)
    (hs : ∀ V : Mat D, Vᴴ * V = 1 → ∑ y, ‖F V y‖^2 = 1) : pathModel F N := by
  choose g hg using hf
  refine ⟨hs,fun y => Slots (N y) D,fun _ => inferInstance,
    fun y s => g y s * productKet (N y) (1:Mat D) s,fun _ s j => (s j).1,?_⟩
  intro u y
  simp only [hg,product_diagonal,mul_assoc]

omit [DecidableEq D] in
theorem WordForm.analytic {G : Mat D → ℂ} (h : WordForm G n)
    (V : ℂ → Mat D) (hv : ∀ i j, Differentiable ℂ fun z => V z i j) :
    Differentiable ℂ fun z => G (V z) := by
  obtain ⟨c,hc⟩ := h
  simp only [hc,productKet,choiKet]
  fun_prop

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
