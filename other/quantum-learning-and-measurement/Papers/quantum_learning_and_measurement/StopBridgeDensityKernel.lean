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

public import Papers.quantum_learning_and_measurement.StopBridgeSectorKernel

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

namespace Sequential
variable {a : ℝ}


open QuantumLearning.Reset.Reuse ProbabilityTheory

omit [DecidableEq B] [DecidableEq C] [Fintype C] in
theorem measurable_forward {P : Ω → Mat B} {T : Ω → Mat (C × B)}
    (hp : Measurable P) (ht : Measurable T) :
    Measurable (fun x => Records.forward (P x) (T x)) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [Records.forward,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
  exact Finset.measurable_fun_sum _ fun y _ => Finset.measurable_fun_sum _ fun z _ =>
    ((Matrix.measurable_iff.mp hp) z y).mul ((Matrix.measurable_iff.mp ht) _ _)

omit [DecidableEq D] [DecidableEq E] [Fintype E] in
theorem measurable_send (J : Mat (D × D)) :
    Measurable (fun P : Mat (D × E) => send J P) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [send,Matrix.of_apply]
  exact Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
    measurable_const.mul Matrix.measurable_apply

variable {A Z : Type} [MeasurableSpace A] [MeasurableSpace Z]

omit [DecidableEq B] [DecidableEq C] [Fintype C] in
theorem Transition.of_density (κ : Kernel A Ω) [IsSFiniteKernel κ]
    [∀ s, IsFiniteMeasure (κ s)] {P : A → Mat B}
    {T : A → Ω → Mat (C × B)} {g : A × Ω × Mat C → Z}
    (hp : Measurable P) (ht : Measurable (Function.uncurry T)) (hg : Measurable g) :
    Transition (fun s => Events.fixed (κ s))
      (fun s x => g (s,x,Records.forward (P s) (T s x))) := by
  apply Transition.of_kernel
  exact hg.comp (measurable_fst.prodMk (measurable_snd.prodMk
    (measurable_forward (hp.comp measurable_fst) ht)))

theorem Transition.of_sector (M : Sector Ω B C) {P : A → Mat B}
    {g : A × Ω × Mat C → Z} (hp : Measurable P) (hg : Measurable g) :
    Transition (fun _ : A => Events.fixed M.mass)
      (fun s x => g (s,x,pass (M.kraus x) (P s))) := by
  apply Transition.of_fixed (μ := M.mass) (G := fun (s : A) (x : Ω) => g (s,x,pass (M.kraus x) (P
      s)))
  simp only [M.pass_eq]
  exact hg.comp (measurable_fst.prodMk (measurable_snd.prodMk
    (measurable_forward (hp.comp measurable_fst) (M.measurable.measurable.comp measurable_snd))))

end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
