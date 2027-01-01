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

public import Papers.quantum_learning_and_measurement.StopBridgeSingle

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


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}


theorem point_linear (h : Tree D k fresh S F) (J : Mat (D × D)) (y : Y) :
    IsLinearMap ℝ (fun P => F.output J P y) := by
  induction h with
  | @read B Y _ _ _ M _ _ _ _ =>
    have hd : IsLinearMap ℝ (fun X : Mat Y => (X y y).re) := by
      constructor <;> intros <;> simp
    exact Sampling.compose hd (linear_push M)
  | @branch B I _ _ _ L Z _ _ _ V G _ _ _ _ _ ih =>
    exact Sampling.compose (ih y.1 y.2) (linear_push (V y.1))
  | @call B E Y _ _ _ _ _ W G _ _ _ _ _ _ _ ih =>
    exact Sampling.compose (ih y) (Sampling.compose (linear_send J) (linear_push W))

namespace Single

theorem linear (h : Single b k fresh S Q n P₁) (hj : Channel J) : IsLinearMap ℝ (P₁ J) := by
  obtain ⟨Y,iy,F,T,hf,_,_,_,_,he⟩ := h
  rw [← funext (he J hj)]
  refine Sampling.total (F := fun y X => F.output J X y * T y) (fun y => ?_)
  have hm : IsLinearMap ℝ (fun x : ℝ => x * T y) :=
    ⟨fun _ _ => add_mul _ _ _,fun _ _ => mul_assoc _ _ _⟩
  exact Sampling.compose (g := fun x : ℝ => x * T y) (f := fun X => F.output J X y)
    hm (point_linear hf J y)

theorem through (hs : 0 ≤ S) (hq : 0 ≤ Q) (hv : Complete V)
    {G : Mat (D × D) → Mat C → ℝ} (hg : Single b k fresh S Q n G) :
    Single b k fresh S Q n (fun J X => G J (Operation.pass V X)) := by
  refine (branch hs hq hv (G := fun _ => G) (fun _ => hg)).congr ?_
  intro J hj X
  exact (map_sum (IsLinearMap.mk' _ (hg.linear hj)) (fun i => push (V i) X) univ).symm

end Single
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
