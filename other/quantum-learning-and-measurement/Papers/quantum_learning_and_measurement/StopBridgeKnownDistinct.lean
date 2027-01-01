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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownWeak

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
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}




namespace Sequential
variable {f : ℕ → Ledger} {H : Type} {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Loop
variable {M : Loop D H} {root h : H} {x : (M.choice h).X}
  {y : (M.record h x).X} {P : M.State h} {cuts : List ℕ} {b k L : ℕ} {Q : ℝ}

open Phase.Certification.Finite
variable {T₁ V₁ : Mat D} {T₂ : Mat B} {K₁ : Fin n → Mat (D × D)}

namespace Known
variable {T V W : Mat D} {A B : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}

open Build
variable {w₀ : Option ℕ}

variable {M : Set ℝ}

variable {U : Test T H} {R₀ : ℝ≥0∞}

open Weak Asymptotics
variable {ι : Type} {l₀ : Filter ι} {e : ι → ℝ}


/-- `Separation` in the companion construction. -/
def Separation (l₀ : Filter ι) (D : ι → Type) [∀ x, Fintype (D x)]
    [∀ x, DecidableEq (D x)] (T : ∀ x, Mat (D x))
    (A : ∀ x, Mat (D x × D x) → Prop) (e : ι → ℝ) :=
  let η := fun x => miss (dim (D x))
  let seq := fun x w => sInf (budgets (T x) true (A x) (η x) w)
  let any := fun x => sInf (joint (T x) true (A x) (η x))
  let wide := fun x => seq x (some (Fintype.card (D x) + 1))
  let free := fun x => seq x none
  let one := fun x => seq x (some 2)
  any =Θ[l₀] (fun x => 1 / e x) ∧ wide =Θ[l₀] (fun x => 1 / e x) ∧
    free =Θ[l₀] (fun x => 1 / e x) ∧ one =Θ[l₀] (fun x => 1 / (e x)^2) ∧ any =o[l₀] one

theorem separation (D : ι → Type) [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    (T : ∀ x, Mat (D x)) (A B : ∀ x, Mat (D x × D x) → Prop)
    (h₀ : ∀ x, Pair (T x) (A x) (B x)) (he : Tendsto e l₀ (𝓝[>] 0))
    (hd : Tendsto (fun x => dim (D x) * (e x) ^ 2) l₀ atTop)
    (ha : ∀ᶠ x in l₀, Standard (B x) (e x) ∧ ∀ J, B x J → ChannelFault (D x) (e x) J) :
    Separation l₀ D T A e := by
  have hp : ∀ᶠ x in l₀, 0 < e x := (tendsto_nhdsWithin_iff.mp he).2
  have h₁ := Weak.range_theta (show 0 < 12 * π by positivity) hp
    (ha.mono fun x h => (h₀ x).joint_weak h.1 h.2)
  have h₂ := Weak.range_theta (show 0 < 12 * π by positivity) hp
    (ha.mono fun x h => (h₀ x).width_weak h.1 h.2)
  obtain ⟨h₃,h₄,_⟩ := Experiment.Path.rates D B he hd ha
  refine ⟨h₁,h₂,?_,?_,?_⟩
  · simp only [fun x => (h₀ x).budgets_eq]
    exact h₃
  · simp only [fun x => (h₀ x).budgets_eq]
    exact h₄
  simp only [fun x => (h₀ x).budgets_eq]
  exact (h₁.trans_isLittleO (Weak.reciprocal he)).trans_isTheta h₄.symm

theorem distinct (D : ι → Type) [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]
    (T : ∀ x, Mat (D x)) (ht : ∀ x, (T x)ᴴ * T x = 1)
    (he : Tendsto e l₀ (𝓝[>] 0)) (hd : Tendsto (fun x => dim (D x) * (e x) ^ 2) l₀ atTop) :
    Separation l₀ D T (fun x => noise (T x) (e x)) e ∧
    Separation l₀ D T (fun x => gates (T x) (e x)) e := by
  have hv := Experiment.Path.eventual_size D he hd
  refine ⟨separation D T _ _ (fun x => noise_pair (ht x) _) he hd ?_,
    separation D T _ _ (fun x => gates_pair (ht x) _) he hd ?_⟩
  · exact hv.mono fun _ h => ⟨Standard.channels h.1 h.2.1 (h.2.2.trans (by norm_num)),fun _ u => u⟩
  exact hv.mono fun _ h =>
    ⟨Standard.gates ⟨h.1,h.2.1,h.2.2.trans (by norm_num),.inl h.2.2⟩,Build.unit_fault⟩

end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
