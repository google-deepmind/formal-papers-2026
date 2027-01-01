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

public import Papers.quantum_learning_and_measurement.StopBridgeFixedSingle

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

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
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
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}



namespace Engine
variable {fresh : Bool} {s : ℝ} {F' : Flow D (D × E) Y}
  {Y' : I → Type} [∀ i, Fintype (Y' i)] {P' : ∀ i, Flow D (L' i) (Y' i)}
  {M' : Matrix Y B ℂ} {u₀ : Col B} {G₀ : ∀ y, Run D (Z y)}

variable {v₀ : Y → Value D} {v₁ v₂ : Value D} {P₁ P₂ : Response D B}

variable {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Machine
open Sequential
variable {X₁ : Type} [Fintype X₁] {B₁ : Register} {C₁ : X₁ → Register}
  {V₁ : ∀ x : X₁, Matrix (C₁ x).X B₁.X ℂ}

variable {H₀ H₁ : Type} {r₁ : Meter} {slots₀ : H₀ → Meter} {g₁ : Gate D H₀ r₁ slots₀}
  {M₀ : Graph D} {h₀ : M₀.H} {V₀ : Value D}


variable {U : Deck D B} {U₁ : Deck D (D × E)} {U₂ : ∀ i, Deck D (L' i)}
  {v₃ : ∀ i, Response D (L' i)} {P₃ : Response D (D × E)}
variable {k t : ℕ} {l : Loop.Limit} {G₁ : X₁ → Graph D}

namespace Rigid

variable {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {V : I → Matrix C B ℂ}
  {P R : Mat (D × D) → ℝ} {U : Run D Y}


namespace Single
variable {A : Mat B}

theorem measurement (hs : 0 ≤ S) (ha : A.PosSemidef)
    (hc : (1 - A).PosSemidef) :
    Single k fresh S n (fun (_ : Mat (D × D)) (X : Mat B) => rp A X) := by
  let M : Bool → Mat B := fun i => if i then CFC.sqrt A else CFC.sqrt (1-A)
  let t : Bool → ℝ := fun i => if i then 1 else 0
  have hm : Complete M := by
    simp only [Complete,Fintype.sum_bool,M,ite_true,ite_false,Bool.false_eq_true,Build.Single.root
        ha,Build.Single.root hc]
    abel
  have ht (i : Bool) : t i ∈ Set.Icc (0:ℝ) 1 := by cases i <;> simp [t]
  have hf := branch (D := D) (k := k) (fresh := fresh) (n := n) hs hm
    (G := fun i _ X => X.trace.re * t i) (fun i => constant hs (ht i))
  refine hf.congr (fun _ _ X => ?_)
  simp only [Fintype.sum_bool,t,M,Bool.false_eq_true,ite_true,ite_false,mul_one,mul_zero,add_zero]
  rw [push,trace_mul_cycle,Build.Single.root ha]
  rfl

theorem inverse (hs : 0 ≤ S) (ha : A.PosSemidef)
    (hc : (1 - A).PosSemidef) :
    Single k fresh S n (fun (_ : Mat (D × D)) (X : Mat B) => X.trace.re - rp A X) := by
  refine (measurement hs hc (by simpa only [sub_sub_cancel] using ha)).congr
    (fun _ _ X => ?_)
  rw [rp,rp,Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re]

theorem linear (h : Single k fresh S n P₁) (hj : Channel J) : IsLinearMap ℝ (P₁ J) := by
  obtain ⟨Y,iy,F,T,hf,_,_,he⟩ := h
  rw [← funext (he J hj)]
  refine Sampling.total (F := fun y X => F.output J X y * T y) (fun y => ?_)
  have hm : IsLinearMap ℝ (fun x : ℝ => x * T y) :=
    ⟨fun _ _ => add_mul _ _ _,fun _ _ => mul_assoc _ _ _⟩
  exact Sampling.compose (g := fun x : ℝ => x * T y) (f := fun X => F.output J X y)
    hm (Build.point_linear hf.tree J y)

theorem through (hs : 0 ≤ S) (hv : Complete V)
    {G : Mat (D × D) → Mat C → ℝ} (hg : Single k fresh S n G) :
    Single k fresh S n (fun J X => G J (Operation.pass V X)) := by
  refine (branch hs hv (G := fun _ => G) (fun _ => hg)).congr ?_
  intro J hj X
  exact (map_sum (IsLinearMap.mk' _ (hg.linear hj)) (fun i => push (V i) X) univ).symm

end Single
end Rigid
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
