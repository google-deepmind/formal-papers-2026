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

public import Papers.quantum_learning_and_measurement.StopBridgeDraw
public import Papers.quantum_learning_and_measurement.StopBridgeResponse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The early-stop label and the terminal sign

A Boolean is kept at every endpoint for a uniform record type. It is
deterministic at early endpoints. The outcome at the final positive
endpoint is the actual balanced quadrature measurement.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

namespace Block
open StopTail Qubit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `detector` is given by `if i = t then sign y else if y then 1 else 0`. -/
def detector (t i : ℕ) (y : Bool) : Mat Bool :=
  if i = t then sign y else if y then 1 else 0

theorem detector_povm (t i : ℕ) : POVM (detector t i) := by
  by_cases he : i = t
  · exact (show detector t i = sign from funext fun _ => ite_eq_left he).symm ▸ sign_povm
  constructor
  · intro y
    cases y
    · simpa [detector,he] using (PosSemidef.zero : (0 : Mat Bool).PosSemidef)
    simpa [detector,he] using (PosSemidef.one : (1 : Mat Bool).PosSemidef)
  simp [detector,he]

theorem detector_lift (t i : ℕ) :
    POVM (fun y => (1 : Mat Unit) ⊗ₖ detector t i y) := by
  have hp := detector_povm t i
  refine ⟨fun y => PosSemidef.one.kronecker (hp.positive y),?_⟩
  have he := hp.total
  rw [Fintype.sum_bool] at he
  rw [Fintype.sum_bool,← kronecker_add,he,one_kronecker_one]

theorem detector_eq (D X : Mat Bool) :
    rp ((1 : Mat Unit) ⊗ₖ D) ((1 : Mat Unit) ⊗ₖ X) = rp D X := by
  rw [tensor_pair isHermitian_one isHermitian_one]
  simp [rp]

variable (b : Block E) (u : b.Controls) {q : ℕ → ℝ} {t : ℕ}

/-- `state` is given by `b.emit u (tail b.count q) t i (fun j => StopHull.Unitary.matrix ((b.gates
j).U x))`. -/
def state (q : ℕ → ℝ) (t : ℕ) (i : Fin b.count) (x : E) :=
  b.emit u (tail b.count q) t i (fun j => StopHull.Unitary.matrix ((b.gates j).U x))

/-- `prob` is given by `rp (detector t i y) (b.state u q t i x)`. -/
def prob (q : ℕ → ℝ) (t : ℕ) (i : Fin b.count) (y : Bool) (x : E) : ℝ :=
  rp (detector t i y) (b.state u q t i x)

theorem state_psd (h : StopFilter.Last b.count q t) (i : Fin b.count) (x : E) :
    (b.state u q t i x).PosSemidef := by
  obtain ⟨C,_,he⟩ := b.filters u h
  rw [state,← he i x]
  exact (C i).push_psd (Stream.tensor_psd fun j =>
    (StopHull.Unitary.physical ((b.gates j).unitary x)).1)

theorem prob_total (h : StopFilter.Last b.count q t) (x : E) :
    ∑ i, ∑ y, b.prob u q t i y x = 1 := by
  have hp (i : Fin b.count) : ∑ y, b.prob u q t i y x = (b.state u q t i x).trace.re :=
    (detector_povm t i).read_total (fun _ => b.state u q t i x) 0
  simp only [hp]
  have hh := congrArg Complex.re (b.emit_normalized u h (X := fun j =>
    StopHull.Unitary.matrix ((b.gates j).U x))
    (fun j => StopHull.Unitary.physical ((b.gates j).unitary x)))
  rw [Complex.re_sum,Complex.one_re] at hh
  exact hh

/-- Abbreviation for `Σ i, Σ _ : Bool, Ω i`. -/
abbrev Labels {m : ℕ} (Ω : Fin m → Type) := Σ i, Σ _ : Bool, Ω i

/-- `combine` is given by `b.prob u q t z.1 z.2.1 x * P z.1 z.2.2 x`. -/
def combine {Ω : Fin b.count → Type} (q : ℕ → ℝ) (t : ℕ)
    (P : ∀ i, Ω i → E → ℝ) (z : Labels Ω) (x : E) :=
  b.prob u q t z.1 z.2.1 x * P z.1 z.2.2 x

theorem continue_physical (h : StopFilter.Last b.count q t) {child : Fin b.count → Layout E}
    {Ω : Fin b.count → Type} [∀ i, Fintype (Ω i)] {P : ∀ i, Ω i → E → ℝ}
    (hp : ∀ i, Starts (child i) (P i)) :
    Starts (.node b child) (b.combine u q t P) := by
  obtain ⟨C,hc,he⟩ := b.filters u h
  apply Archive.step_tag (X := fun _ => (1 : Mat Unit))
    (P := fun i (z : Σ _ : Bool, Ω i) x => b.prob u q t i z.1 x * P i z.2 x) hc
  intro i
  have he' : b.output C i = b.state u q t i := funext (he i)
  rw [he']
  have hh := Archive.read_continue (X := fun x => (1 : Mat Unit) ⊗ₖ b.state u q t i x)
    (Ω := fun _ : Bool => Ω i) (R := fun _ => P i) (detector_lift t i)
    (fun x => PosSemidef.one.kronecker (b.state_psd u h i x)) (fun _ => hp i)
  simpa only [detector_eq,prob] using hh


end Block
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
