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

public import Papers.quantum_learning_and_measurement.StopBridgeSign

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


open Declared

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace PhaseGate
variable (a : E →L[ℝ] ℝ)

/-- `basis` in the companion construction. -/
def basis : (gate a).Pair := fun b =>
  ⟨CombFactor.basisKet (A := Fin 2) (if b then 1 else 0),
    CombFactor.basisKet_norm (A := Fin 2) _⟩

theorem basis_gain : (gate a).gain (basis a) = a := by
  ext v
  change (gate a).slope (basis a false) v - (gate a).slope (basis a true) v = a v
  simp [slope,basis,CombFactor.basisKet_apply]

end PhaseGate

/-- Fields of `Pulses` for the companion construction: `phase`, `n`, `positive`. -/
structure Pulses (E I : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- `Pulses.phase` has type `I → E →L[ℝ] ℝ`. -/
  phase : I → E →L[ℝ] ℝ
  /-- `Pulses.n` has type `I → ℕ`. -/
  n : I → ℕ
  /-- `Pulses.positive` has type `∀ i, 0 < n i`. -/
  positive : ∀ i, 0 < n i

namespace Pulses
variable (p : Pulses E I)

/-- `gates` is given by `PhaseGate.gate (p.phase i)`. -/
def gates (i : I) (_ : ℕ) := PhaseGate.gate (p.phase i)

/-- `segments` is given by `⟨p.n i,p.positive i,fun j => Menu.single (p.gates i j)⟩`. -/
def segments (i : I) : Segment E :=
  ⟨p.n i,p.positive i,fun j => Menu.single (p.gates i j)⟩

/-- `inputs` is given by `fun _ => PhaseGate.basis (p.phase i)`. -/
def inputs (i : I) : ((p.segments i).fixed (p.gates i)).Controls :=
  fun _ => PhaseGate.basis (p.phase i)

theorem permitted (i : I) : (p.segments i).Permitted (p.gates i) := fun _ => rfl

theorem gain (i : I) (v : E) :
    ((p.segments i).fixed (p.gates i)).gain (p.inputs i) Sign.certain v =
      p.n i * p.phase i v := by
  rw [Segment.gain_fixed _ _ _ Sign.last.law]
  change (∑ _ ∈ range (p.n i), (PhaseGate.gate (p.phase i)).gain
    (PhaseGate.basis (p.phase i))) v = _
  rw [PhaseGate.basis_gain,sum_const,card_range]
  change ContinuousLinearMap.apply ℝ ℝ v (p.n i • p.phase i) = _
  rw [map_nsmul,nsmul_eq_mul,ContinuousLinearMap.apply_apply]

theorem price (i : I) (v : E) :
    Declared.price p.segments v i = (p.n i : ℝ)^2 * p.phase i v ^ 2 := by
  simp [Declared.price, Segment.width, segments, gates, Menu.single_width, PhaseGate.width,
    nsmul_eq_mul, mul_pow, sq_abs]

/-- `energy` is given by `cost (fun i => (p.n i : ℝ)^2) l`. -/
def energy (l : List I) := cost (fun i => (p.n i : ℝ)^2) l
/-- `signal` is given by `cost (fun i => (p.n i : ℝ)^2 * p.phase i v) l`. -/
def signal (l : List I) (v : E) := cost (fun i => (p.n i : ℝ)^2 * p.phase i v) l

/-- Series in the companion construction. -/
inductive Series : List I → (Ω : Type) → [Fintype Ω] → (Ω → E → ℝ) → (Ω → ℝ) → Prop
  | nil : Series [] Unit (fun _ _ => 1) (fun _ => 0)
  | cons {Ω : Type} [Fintype Ω] {l : List I} {P : Ω → E → ℝ} {Y : Ω → ℝ}
      (i : I) (h : Series l Ω P Y) :
      Series (i :: l) _ (Sign.record (p.segments i) (p.gates i) (p.inputs i) P)
        (Sign.update Y (p.n i))

theorem exists_series (l : List I) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ) (Y : Ω → ℝ), p.Series l Ω P Y := by
  induction l with
  | nil => exact ⟨Unit,inferInstance,_,_,.nil⟩
  | cons i l ih =>
    obtain ⟨_,_,_,_,h⟩ := ih
    exact ⟨_,_,_,_,.cons i h⟩

variable {p} {Ω : Type} [Fintype Ω] {l : List I} {P : Ω → E → ℝ} {Y : Ω → ℝ}

theorem Series.realized (h : p.Series l Ω P Y) :
    (∃ T, Fits p.segments l T ∧ QubitTree T P) ∧ Measured P Y (p.signal l) (p.energy l) := by
  induction h with
  | nil =>
    refine ⟨⟨_,.nil,.done⟩,⟨Starts.initial.physical.lawBound.toLaw,?_,?_,?_⟩⟩
    · simp
    · simp [energy,Declared.cost,second]
    · intro v; simp [signal,Declared.cost]
  | cons i _ ih =>
    obtain ⟨⟨T,hf,hp⟩,hm⟩ := ih
    refine ⟨⟨_,.cons i (p.permitted i) hf,Sign.qubit _ _ _ hp⟩,?_⟩
    have he := Sign.extend (p.segments i) (p.gates i) (p.inputs i) hp hm (p.n i)
    simp only [p.gain, ← mul_assoc,← pow_two] at he
    exact he

theorem Series.simple {S : Schedules I} (h : p.Series l Ω P Y) (hl : l ∈ S.paths) :
    S.simple p.segments Ω P := ⟨l,hl,h.realized.1⟩

end Pulses
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
