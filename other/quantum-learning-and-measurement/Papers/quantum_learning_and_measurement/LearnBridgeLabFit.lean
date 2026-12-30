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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabBinary

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A proper finite spectral fit on the full moment class
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Lab
open Control (Joint)
open Control.Joint (atom atom_norm)
open Control.Readout (Detector)
open Control.Feedback (Instrument)
open Control.Setting (send)
open Control.Cq (State Test Post release)
open Wick (Receiver)
open Wick.Readout (Budget Tuning Setup Levels)
open Wick.During (Program Recorded)
open Boson (Space vacuum transit Exposure Collected prepared)
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    {X : Type} {ι : Type} [Fintype ι] {M G l b r : ℝ}
    {A : Budget ι G} {D : X → Spectrum ι M}
    {v : ∀ x, Joint (Space (D x).Space) H} {Q : X → State Ω I}
    {μ : X → Measure Ω} {ν : Measure Y} {n d : ℕ}

open Calibration ProductTest Info
open Operational (Target clean real_record recover)
open Bands (Model)

variable {U V : Type} [Fintype U]
    {S R : Rule.{0, 0} X} {p s ε : ℝ} {B : BinaryDevice} {N k j : ℕ}

open scoped Classical in
/-- Abbreviation for `(Subtype.val : Target ι M s → Spectrum ι M)`. -/
abbrev Class (ι : Type) [Fintype ι] (M s : ℝ) := (Subtype.val : Target ι M s → Spectrum ι M)

open scoped Classical in
/-- `accepted` is given by `if distance G id P Q ≤ ε then 1 else 0`. -/
def accepted (G ε : ℝ) (P Q : Spectrum ι M) : ℝ :=
  if distance G id P Q ≤ ε then 1 else 0

open scoped Classical in
theorem accepted_eq : accepted (ι := ι) (M := M) G ε = Operational.accepted G ε := by
  funext P Q
  rw [accepted,Operational.accepted,distance_exact]
  rfl

open scoped Classical in
/-- `Fitted` is given by `∃ K : Target ι M s → (Model ι M s → ℝ) → ℝ, Policy (BitTrial (small G
(Class ι M s)) B) (fun f : Model ι M s → ℝ => f) j N K ∧ ∀ P, p ≤ K P (fun W => accepted G ε P.val
W.val)`. -/
def Fitted (ι : Type) [Fintype ι] (M s G ε p : ℝ) (B : BinaryDevice) (j N : ℕ) :=
  ∃ K : Target ι M s → (Model ι M s → ℝ) → ℝ,
    Policy (BitTrial (small G (Class ι M s)) B) (fun f : Model ι M s → ℝ => f) j N K ∧
    ∀ P, p ≤ K P (fun W => accepted G ε P.val W.val)

open scoped Classical in
/-- `Solves` is given by `∃ K, Policy (BitTrial (receiver G (Class ι M s)) B) (fun P : Target ι M
s => accepted G ε P.val) j N K ∧ ∀ P, p ≤ K P P`. -/
def Solves (ι : Type) [Fintype ι] (M s G ε p : ℝ) (B : BinaryDevice) (j N : ℕ) :=
  ∃ K, Policy (BitTrial (receiver G (Class ι M s)) B)
    (fun P : Target ι M s => accepted G ε P.val) j N K ∧ ∀ P, p ≤ K P P

open scoped Classical in
theorem fitted (h : Dark.Achievable ι M G s (1 - p) ε B j N) :
    Fitted ι M s G ε p B j N := by
  obtain ⟨K,hK,hp⟩ := h
  refine ⟨_,hK.restrict (Class ι M s) (fun _ _ _ h => BitTrial.hardware _ h),?_⟩
  intro P
  let a := fun Q : Model ι M s => accepted G ε P.val Q.val
  let b := fun Q : Model ι M s => Dark.mark (ε < Wick.During.distance G P.val Q.val)
  have hc : K P.val a + K P.val b = 1 := by
    refine hK.complement a b ?_ _
    intro Q
    simp only [a,b,accepted_eq,Operational.accepted,Dark.mark]
    split_ifs <;> grind
  have hh : K P.val b ≤ 1-p := hp _ P.property
  change p ≤ K P.val a
  linarith

open scoped Classical in
theorem Fitted.solves (h : Fitted ι M s G ε p B j N) : Solves ι M s G ε p B j N := by
  obtain ⟨K,hK,hp⟩ := h
  let a (P : Target ι M s) (Q : Model ι M s) := accepted G ε P.val Q.val
  have hf := (hK.observe a).restrict (T := BitTrial (receiver G (Class ι M s)) B) id
    (fun _ _ _ h => h.larger)
  exact ⟨_,hf.changeOutput (fun P => accepted G ε P.val) Subtype.val (fun _ _ => rfl),hp⟩

open scoped Classical in
theorem Solves.accurate (h : Solves ι M s G ε p B j N) :
    Operational.Accurate (Operational.noisy ι M s G B) G ε p j N := by
  obtain ⟨K,hK,hp⟩ := h
  rw [accepted_eq] at hK
  exact ⟨_,hK.restrict id (fun _ _ _ h => h.enlarge),hp⟩


end Lab
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
