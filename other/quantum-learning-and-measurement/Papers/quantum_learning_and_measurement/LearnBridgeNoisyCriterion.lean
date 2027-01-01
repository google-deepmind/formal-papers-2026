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

public import Papers.quantum_learning_and_measurement.LearnBridgeNoisySimulate
public import Papers.quantum_learning_and_measurement.LearnBridgeSimulateExtension
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkUnrestricted

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The calibration criterion on the whole moment class
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
namespace Operational
open Info ProductTest Calibration Bands Spectrum Wick

variable {X Y J O I U : Type} [Fintype J] [Fintype U]
    {D : X → Spectrum ι M} {G ε p β : ℝ} {B : BinaryDevice}
    {r N k : ℕ} {i : ι} {P : Spectrum ι M}
open Lines
open Lines.Visible (Restricted Hit)
open Dark (Hardware Achievable mark)

open scoped Classical in
/-- Abbreviation for `{P : Spectrum ι M // Moment P s}`. -/
abbrev Target (ι : Type) [Fintype ι] (M s : ℝ) := {P : Spectrum ι M // Moment P s}

open scoped Classical in
/-- `accepted` is given by `if During.distance G P Q ≤ ε then 1 else 0`. -/
def accepted (G ε : ℝ) (P Q : Spectrum ι M) : ℝ :=
  if During.distance G P Q ≤ ε then 1 else 0

open scoped Classical in
/-- `Accurate` is given by `∃ K, Policy S (fun P => accepted G ε P.val) r N K ∧ ∀ P, p ≤ K P P`.
-/
def Accurate (S : Info.Menu (Target ι M s)) (G ε p : ℝ) (r N : ℕ) : Prop :=
  ∃ K, Policy S (fun P => accepted G ε P.val) r N K ∧ ∀ P, p ≤ K P P

open scoped Classical in
/-- `noisy` is given by `Noisy G Subtype.val B`. -/
def noisy (ι : Type) [Fintype ι] (M s G : ℝ) (B : BinaryDevice) :
    Info.Menu (Target ι M s) := Noisy G Subtype.val B

open scoped Classical in
/-- `alternative` is given by `⟨spike i z.property,spike_moment i z.property⟩`. -/
def alternative (i : ι) (z : {z // admissible M s z}) : Target ι M s :=
  ⟨spike i z.property,spike_moment i z.property⟩

open scoped Classical in
theorem from_hardware (h : Achievable ι M G s (1 - p) ε B r N) :
    Accurate (noisy ι M s G B) G ε p r N := by
  obtain ⟨K,hK,hp⟩ := h
  let a (P : Target ι M s) (Q : Model ι M s) := accepted G ε P.val Q.val
  have h := (hK.observe a).restrict (T := noisy ι M s G B) Subtype.val
    (fun _ _ _ h => Noisy.hardware _ h)
  refine ⟨_,h.changeOutput (fun P => accepted G ε P.val) Subtype.val (fun _ _ => rfl),
    fun P => ?_⟩
  let b := fun Q : Model ι M s => mark (ε < During.distance G P.val Q.val)
  have hc : K P.val (a P) + K P.val b = 1 := by
    refine hK.complement (a P) b ?_ _
    intro Q
    simp only [a,b,accepted,mark]
    split_ifs <;> grind
  have hh : K P.val b ≤ 1-p := hp _ P.property
  change p ≤ K P.val (a P)
  linarith

open scoped Classical in
theorem Accurate.restrict (h : Accurate (noisy ι M s G B) G ε p r N) (i : ι) :
    Restricted i M s G (some B) ε p r N := by
  obtain ⟨K,hK,hp⟩ := h
  intro J hJ v
  let x : J → Target ι M s := fun j => alternative i (v j)
  have hs : Simulates (noisy ι M s G B) (Physical G (some B)) x (fun j => (v j).val) :=
    Noisy.simulate (i := i) (v := v) G B (fun _ => rfl)
  obtain ⟨Q,hQ,he⟩ := hs.policy hK x
  exact ⟨Q,hQ,fun j => (hp (x j)).trans_eq (he j).symm⟩

open scoped Classical in
theorem Accurate.relax {S : Info.Menu (Target ι M s)}
    (h : Accurate S G ε p r N) {r' N' : ℕ} (hr : r ≤ r') (hn : N ≤ N') :
    Accurate S G ε p r' N' := by
  obtain ⟨K,hK,hp⟩ := h
  exact ⟨K,.cap hr hn hK,hp⟩


end Operational
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
