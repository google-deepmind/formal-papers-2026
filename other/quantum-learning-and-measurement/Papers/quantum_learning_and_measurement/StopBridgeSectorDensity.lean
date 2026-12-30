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

public import Papers.quantum_learning_and_measurement.StopBridgeSector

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

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

open QuantumLearning.Reset.Reuse
variable {t₀ : Set Ω}


namespace Sector

variable (M : Sector Ω B C)

/-- `density` is given by `M.exists_density.choose`. -/
def density := M.exists_density.choose

theorem integrable : Integrable M.density M.mass := M.exists_density.choose_spec.1

theorem measurable : StronglyMeasurable M.density := M.exists_density.choose_spec.2.1

theorem positive_density (x : Ω) : (M.density x).PosSemidef :=
  M.exists_density.choose_spec.2.2.1 x

theorem recover (ht : MeasurableSet t₀) :
    (∫ x in t₀, M.density x ∂M.mass) = M.op t₀ :=
  M.exists_density.choose_spec.2.2.2 _ ht

/-- `kraus` is given by `(Records.factor (M.density x)).op`. -/
def kraus (x : Ω) : C × B → Matrix C B ℂ := (Records.factor (M.density x)).op

theorem op_eq (x : Ω) :
    effect (M.kraus x) = Records.back (1:Mat C) (M.density x) := by
  rw [← Records.factor_back (M.positive_density x)]
  simp only [QuantumLearning.StopBridge.Operation.pull,Matrix.mul_one]
  rfl

theorem pass_eq (x : Ω) (P : Mat B) :
    pass (M.kraus x) P = Records.forward P (M.density x) :=
  Records.factor_forward (M.positive_density x) _

theorem effect_integrable : Integrable (fun x => effect (M.kraus x)) M.mass := by
  simp only [M.op_eq]
  exact (Records.back (α := B) (1:Mat C)).toContinuousLinearMap.integrable_comp M.integrable

theorem output_integrable (P : Mat B) :
    Integrable (fun x => pass (M.kraus x) P) M.mass := by
  simp only [M.pass_eq]
  exact (Records.forward (β := C) P).toContinuousLinearMap.integrable_comp M.integrable

theorem effect_event (ht : MeasurableSet t₀) :
    (∫ x in t₀, effect (M.kraus x) ∂M.mass) = traceOut (M.op t₀) := by
  let L := (Records.back (α := B) (1:Mat C)).toContinuousLinearMap
  simp only [M.op_eq,← Records.factor_effect (M.positive _ ht),
    Records.factor_back (M.positive _ ht)]
  have h := L.integral_comp_comm (M.integrable.integrableOn (s := t₀))
  rw [M.recover ht] at h
  exact h

theorem output_event (ht : MeasurableSet t₀) (P : Mat B) :
    (∫ x in t₀, pass (M.kraus x) P ∂M.mass) = Records.forward P (M.op t₀) := by
  let L := (Records.forward (β := C) P).toContinuousLinearMap
  simp only [M.pass_eq]
  have h := L.integral_comp_comm (M.integrable.integrableOn (s := t₀))
  rw [M.recover ht] at h
  exact h

end Sector
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
