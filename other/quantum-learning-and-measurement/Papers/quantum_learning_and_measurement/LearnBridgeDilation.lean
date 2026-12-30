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

public import Papers.quantum_learning_and_measurement.LearnBridgeBranchRun

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Single coherent settings for a sequence of instruments and its event of interest
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Probe Setting Joint
open Readout Volterra
namespace Feedback

variable {l r b : ℝ} {ι : Type} [Fintype ι] {R U : ι → Type}
  [∀ i, NormedAddCommGroup (R i)] [∀ i, InnerProductSpace ℂ (R i)]
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℂ (U i)]

/-- Fields of `Dilation` for single coherent settings for a sequence of instruments and its event
of interest: `R`, `G`, `embed`, `system`, `accept`, `small`. -/
structure Dilation (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- `Dilation.R` has type `Type`. -/
  R : Type
  /-- `Dilation.G` has type `Type`. -/
  G : Type
  [normR : NormedAddCommGroup R]
  [innerR : InnerProductSpace ℂ R]
  [completeR : CompleteSpace R]
  [finiteR : FiniteDimensional ℂ R]
  [normG : NormedAddCommGroup G]
  [innerG : InnerProductSpace ℂ G]
  /-- `Dilation.embed` has type `H →ₗᵢ[ℂ] R`. -/
  embed : H →ₗᵢ[ℂ] R
  /-- `Dilation.system` has type `Bath R 1`. -/
  system : Bath R 1
  /-- `Dilation.accept` has type `R →L[ℂ] G`. -/
  accept : R →L[ℂ] G
  /-- `Dilation.small` has type `‖accept‖ ≤ 1`. -/
  small : ‖accept‖ ≤ 1

attribute [instance] Dilation.normR Dilation.innerR Dilation.completeR Dilation.finiteR
  Dilation.normG Dilation.innerG

/-- `outgoing` is given by `evolve (interaction S M) l r v`. -/
def outgoing (M : Bath E a) (S : Bath H 1) (l r : ℝ) (v : Joint E H) :=
  evolve (interaction S M) l r v

namespace Dilation

/-- `run` is given by `‖send D.accept (outgoing M D.system l r (send D.embed.toContinuousLinearMap
v))‖^2`. -/
def run (D : Dilation H) (M : Bath E a) (l r : ℝ) (v : Joint E H) :=
  ‖send D.accept (outgoing M D.system l r (send D.embed.toContinuousLinearMap v))‖^2

/-- `single` in single coherent settings for a sequence of instruments and its event of interest.
-/
def single [CompleteSpace H] [FiniteDimensional ℂ H]
    (S : Bath H 1) (B : H →L[ℂ] G) (hb : ‖B‖ ≤ 1) : Dilation H where
  R := H
  G := G
  embed := LinearIsometry.id
  system := S
  accept := B
  small := hb

theorem single_run [CompleteSpace H] [FiniteDimensional ℂ H] (M : Bath E a)
    (S : Bath H 1) (B : H →L[ℂ] G) (hb : ‖B‖ ≤ 1) (v : Joint E H) :
    (single S B hb).run M l r v = ‖send B (outgoing M S l r v)‖^2 := by
  change ‖send B (outgoing M S l r (send (1:Op H) v))‖^2 = _
  rw [send_one]

/-- `trial` in single coherent settings for a sequence of instruments and its event of interest.
-/
def trial (D : Dilation H) {u : H} (hu : ‖u‖ = 1) : Trial where
  H := D.R
  G := D.G
  setting := ⟨{D.system with e := D.embed u, unit := (D.embed.norm_map _).trans hu},
    D.accept,D.small⟩

theorem trial_run (D : Dilation H) (M : Bath E a) {u : H} (hu : ‖u‖ = 1)
    (ha : 0 ≤ a) (hT : 0 ≤ T) :
    (D.trial hu).read T M = D.run M 0 T (atom M.e u) := by
  refine ((D.trial hu).setting.born_mass M ha hT).trans ?_
  rw [run,send_atom]
  rfl


end Dilation
end Feedback
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
