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

public import Papers.quantum_learning_and_measurement.StopBridgeFixedAverage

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

open Phase.Certification.Finite
open Build hiding Plan Single Trial
variable {A : Type} [Fintype A] [DecidableEq A] {r₀ : Ket D} {V₀ : Matrix D A ℂ}
  {K : I → Mat D} {o : Aux D → Lab A} {ρ : Mat (Lab A)}
  {F₀ : Samples D → Matrix D A ℂ} {L : ℕ}


theorem bell_trial [Nonempty D] (hs : 0 ≤ S) : Trial k S 1 (accepts (D := D)) := by
  have hx : (bell (1:Mat D)).PosSemidef := bell_psd _
  have hc := complement_pos hx (bell_idem (by simp : (1:Mat D)ᴴ * 1 = 1))
  have hh : Single k true S 1 (fun (J : Mat (D × D)) X =>
      rp (bell (1:Mat D)) (send J (push (1:Mat (D × D)) X))) := by
    refine Single.call (n := 0) (W := (1:Mat (D × D))) inferInstance (.inl rfl) (.inl rfl)
      (by simp [edge]) (by simp) (G := fun _ X => rp (bell (1:Mat D)) X) ?_
    exact Single.measurement (by simpa [edge]) hx hc
  refine hh.trial hs hx (bell_trace (by simp)) (fun J _ => ?_)
  simp only [push,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
  rfl

theorem bell_plan [Nonempty D] (hs : 0 ≤ S) (n : ℕ) :
    Plan k S n (fun J : Mat (D × D) => accepts J ^ n) := by
  have ht : Plan k S 1 (accepts (D := D)) := (bell_trial hs).plan
  simpa only [mul_one] using ht.power hs n

theorem compile [Nonempty D] (h : Finite.Laboratory D n L k S P) :
    Plan k S n P := by
  cases h with
  | independent _ _ hs => exact bell_plan hs _
  | coherent r W hr hw hk t ht _ _ hs =>
    have h₀ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    exact flagged hr hw (Fintype.card_fin _) ht hs _

theorem physical [Nonempty D]
    (h : Finite.Laboratory D n l.lifetime (l.size D) (l.room D) P)
    (hv : l.Valid) (ha : Physical A') (ht : P (choiOp 1) = 1)
    (hf : ∀ J, A' J → P J ≤ η) : η ∈ Loop.Experiment.misses A' l n :=
  (compile h).misses hv ha ht hf

end Rigid
end Machine
end Engine
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
