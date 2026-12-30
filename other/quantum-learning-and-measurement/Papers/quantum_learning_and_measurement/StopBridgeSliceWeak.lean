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

public import Papers.quantum_learning_and_measurement.StopBridgeSliceMinimax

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

open Operation

open QuantumLearning.Reset.Reuse

namespace Sequential
namespace Instruments

variable {I : Type} {B : Register} {C : I → Register}

open Loop
namespace Slice

variable {H : Type} {M : Loop D H} {h : H} {x : (M.choice h).X}
  {P : M.State h} {Q : Mat (M.Output h x)} {b : Bool}
  {T : Mat D} {A : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}
  {U : Known.Test T H} {R : Board.Trial T} {w₀ : Option ℕ}

open Known Build Weak Asymptotics
variable {ι : Type} {l₀ : Filter ι} {e : ι → ℝ}

/-- `Separation` in the companion construction. -/
def Separation (l₀ : Filter ι) (D : ι → Type) [∀ x, Fintype (D x)]
    [∀ x, DecidableEq (D x)] (T : ∀ x, Mat (D x))
    (A : ∀ x, Mat (D x × D x) → Prop) (e : ι → ℝ) :=
  let η := fun x => miss (dim (D x))
  let seq := fun x w => sInf (Price.budgets (T x) true (A x) (η x) w)
  let any := fun x => sInf (Known.joint (T x) true (A x) (η x))
  let wide := fun x => seq x (some (Fintype.card (D x) + 1))
  let free := fun x => seq x none
  let one := fun x => seq x (some 2)
  any =Θ[l₀] (fun x => 1 / e x) ∧ wide =Θ[l₀] (fun x => 1 / e x) ∧
    free =Θ[l₀] (fun x => 1 / e x) ∧ one =Θ[l₀] (fun x => 1 / (e x)^2) ∧ any =o[l₀] one

theorem separation {D : ι → Type} [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    {T : ∀ x, Mat (D x)} {A : ∀ x, Mat (D x × D x) → Prop}
    (ht : ∀ x, (T x)ᴴ * T x = 1) (ha : ∀ x, Physical (A x))
    (hs : Known.Separation l₀ D T A e) : Separation l₀ D T A e := by
  have h (x : ι) : Price.budgets (T x) true (A x) = Known.budgets (T x) true (A x) :=
    funext fun η => funext fun w => budgets_eq (ht x) (ha x) _ η w
  simp only [Separation,h]
  exact hs

theorem distinct (D : ι → Type) [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    (T : ∀ x, Mat (D x)) (ht : ∀ x, (T x)ᴴ * T x = 1)
    (he : Tendsto e l₀ (𝓝[>] 0)) (hd : Tendsto (fun x => dim (D x) * (e x) ^ 2) l₀ atTop) :
    Separation l₀ D T (fun x => noise (T x) (e x)) e ∧
    Separation l₀ D T (fun x => gates (T x) (e x)) e := by
  obtain ⟨h₁,h₂⟩ := Known.distinct D T ht he hd
  exact ⟨separation ht (fun x => (Price.all_channels (ht x) _).physical) h₁,
    separation ht (fun x => (Price.all_unitaries (ht x) _).physical) h₂⟩

end Slice
end Instruments
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
