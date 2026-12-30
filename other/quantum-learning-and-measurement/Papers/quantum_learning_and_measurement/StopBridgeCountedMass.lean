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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedLabels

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
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

open QuantumLearning.Reset.Reuse
variable {t₀ : Set Ω}

variable {ι : Type} [Countable ι] {Λ : ι → Type} [∀ i, MeasurableSpace (Λ i)]
  {ν : ∀ i, Measure (Λ i)} {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F₀ : (Σ i, Λ i) → U}

variable {C₀ : ι → Type} [∀ i, Fintype (C₀ i)] [∀ i, DecidableEq (C₀ i)]
variable {A₀ : ∀ i, Sector (Λ i) B (C₀ i)}
  {Q₀ : ∀ i, Λ i → Reply D (C₀ i) n} {ok : ∀ i, Λ i → Prop}



namespace Sector.Counted


/-- `reference` is given by `union (fun i => (A i).mass)`. -/
def reference (A : ∀ i, Sector (Λ i) B (C₀ i)) :=
  union (fun i => (A i).mass)

/-- `maps` is given by `(A y.1).kraus y.2`. -/
def maps (A : ∀ i, Sector (Λ i) B (C₀ i)) (y : Σ i, Λ i) :
    C₀ y.1 × B → Matrix (C₀ y.1) B ℂ := (A y.1).kraus y.2

/-- `Normalized` is given by `HasSum (fun i => traceOut ((A i).op Set.univ)) (1 : Mat B)`. -/
def Normalized (A : ∀ i, Sector (Λ i) B (C₀ i)) :=
  HasSum (fun i => traceOut ((A i).op Set.univ)) (1 : Mat B)

omit [Countable ι]

omit [∀ i, DecidableEq (C₀ i)] in
theorem Normalized.trace (hn : Normalized A₀) :
    HasSum (fun i => (A₀ i).mass.real Set.univ) (Fintype.card B : ℝ) := by
  classical
  let L := Complex.reCLM.comp (Matrix.traceLinearMap B ℝ ℂ).toContinuousLinearMap
  have h := hn.mapL L
  have h₀ : L (1:Mat B) = (Fintype.card B:ℝ) := by
    change (Matrix.trace (1:Mat B)).re = _
    rw [Matrix.trace_one,Complex.natCast_re]
  rw [h₀] at h
  refine h.congr_fun fun i => ?_
  rw [measureReal_def,(A₀ i).mass_apply MeasurableSet.univ,
    ENNReal.toReal_ofReal ((A₀ i).size_pos MeasurableSet.univ)]
  change _ = (Matrix.trace (traceOut _)).re
  rw [foldTrace]
  rfl

omit [∀ i, DecidableEq (C₀ i)] in
theorem Normalized.mass (hn : Normalized A₀) :
    reference A₀ Set.univ = ENNReal.ofReal (Fintype.card B) := by
  classical
  rw [reference,apply _ MeasurableSet.univ,← hn.trace.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hn.trace.summable]
  exact tsum_congr fun i => by
    simp only [Set.preimage_univ,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

omit [∀ i, DecidableEq (C₀ i)] in
theorem Normalized.finite (hn : Normalized A₀) : IsFiniteMeasure (reference A₀) := by
  classical
  exact ⟨hn.mass.trans_lt ENNReal.ofReal_lt_top⟩

end Sector.Counted
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
