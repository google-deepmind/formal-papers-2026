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

public import Papers.quantum_learning_and_measurement.StopBridgeMixture

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D A : Procedures E} {K : Set (E →L[ℝ] ℝ)} {F : E → ℝ}

/-- The sharp comparison uses a simple subclass for attainability and a
possibly much larger class for the universal information bound. -/
structure Benchmark (D A : Procedures E) (K : Set (E →L[ℝ] ℝ)) (F : E → ℝ) : Prop
    extends Supports K F where
  /-- `Benchmark.realized` in the companion construction. -/
  realized : ∀ z ∈ K, ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ) (Y : Ω → ℝ),
    D Ω P ∧ Law P ∧ Moments P Y z
  /-- `Benchmark.allows` has type `∀ {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ}, Draw D Ω P → A Ω
  P`. -/
  allows : ∀ {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ}, Draw D Ω P → A Ω P
  /-- `Benchmark.upper_law` has type `∀ {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ}, A Ω P → LawBound
  P F`. -/
  upper_law : ∀ {Ω : Type} [Fintype Ω] {P : Ω → E → ℝ}, A Ω P → LawBound P F

/-- `risks` is given by `{r : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ) (Y : Ω → ℝ), A Ω P
∧ Calibrated P Y g ∧ risk P Y = r}`. -/
def risks (A : Procedures E) (g : E →L[ℝ] ℝ) :=
  {r : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ) (Y : Ω → ℝ),
    A Ω P ∧ Calibrated P Y g ∧ risk P Y = r}

variable {g : E →L[ℝ] ℝ} {v : E}

theorem Benchmark.impossible (h : Benchmark D A K F) (hv : g v = 1) (hz : F v = 0) :
    risks A g = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨_, _, _, Y, hp, hy, _⟩
  exact (h.upper_law hp).impossible hv hz Y hy

theorem Benchmark.lower (h : Benchmark D A K F) (hv : g v = 1) (hp : 0 < F v)
    {r : ℝ} (hr : r ∈ risks A g) : 1 / F v ≤ r := by
  obtain ⟨_, _, _, _, hh, hy, rfl⟩ := hr
  exact (h.upper_law hh).lower hy hv hp

variable [FiniteDimensional ℝ E]

theorem Benchmark.draw (h : Benchmark D A K F) (g : E →L[ℝ] ℝ) {p : ℝ}
    (hp : ∀ v, g v = 1 → p ≤ F v) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ) (Y : Ω → ℝ),
      Draw D Ω P ∧ Law P ∧ Moments P Y (√p • g) := by
  obtain ⟨ι, _, z, w, hc, hz, hw, ht, he⟩ := h.mixture g hp
  choose Ω f P Y hd hl hm using fun i => h.realized (z i) (hz i)
  have hw' := fun i => (hw i).le
  have hs := Moments.mix hl hm hw' ht
  rw [he] at hs
  exact ⟨Σ i, Ω i, inferInstance, _, _, .mix hc hw ht hd, Law.mix hl hw' ht, hs⟩

theorem Benchmark.attain (h : Benchmark D A K F) (hv : g v = 1) (hp : 0 < F v)
    (hm : ∀ w, g w = 1 → F v ≤ F w) : 1 / F v ∈ risks (Draw D) g := by
  obtain ⟨Ω, f, P, Y, hd, hl, hs⟩ := h.draw g hm
  obtain ⟨hy, hb⟩ := hs.rescale hl hp
  exact ⟨Ω, f, P, _, hd, hy, le_antisymm hb ((h.upper_law (h.allows hd)).lower hy hv hp)⟩

theorem Benchmark.optimal (h : Benchmark D A K F) (hv : g v = 1) (hp : 0 < F v)
    (hm : ∀ w, g w = 1 → F v ≤ F w) :
    IsLeast (risks A g) (1 / F v) ∧ 1 / F v ∈ risks (Draw D) g := by
  have ha := h.attain hv hp hm
  refine ⟨⟨?_, fun _ hr => h.lower hv hp hr⟩, ha⟩
  obtain ⟨Ω, f, P, Y, hd, hy, he⟩ := ha
  exact ⟨Ω, f, P, Y, h.allows hd, hy, he⟩

theorem Benchmark.exact (h : Benchmark D A K F) (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ v : E, g v = 1 ∧ (∀ w, g w = 1 → F v ≤ F w) ∧
      ((F v = 0 ∧ risks A g = ∅) ∨
       (0 < F v ∧ IsLeast (risks A g) (1 / F v) ∧ 1 / F v ∈ risks (Draw D) g)) := by
  obtain ⟨v, hv, hm⟩ := h.minimum g hg
  refine ⟨v, hv, hm, ?_⟩
  rcases (h.nonneg v).eq_or_lt with hz | hp
  · exact Or.inl ⟨hz.symm, h.impossible hv hz.symm⟩
  · exact Or.inr ⟨hp, h.optimal hv hp hm⟩

end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
