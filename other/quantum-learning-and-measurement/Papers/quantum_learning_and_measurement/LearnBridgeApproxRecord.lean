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

public import Papers.quantum_learning_and_measurement.LearnBridgeApproxRepresent

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Reducing arbitrary records to one finite physical experiment for selected scores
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
variable [MeasurableSpace Y] {ν : Measure Y} {q : Y → ℝ} {δ : ℝ}
open Lines
variable {x : J → X} {u : J → {q // admissible M s q}}
    {μ : X → Measure Y} {g : J → Y → ℝ}

open scoped Classical in
omit [Fintype J] in
theorem approximate [Finite J] (h : During.Recorded G D μ) (i : ι)
    (hu : ∀ j, D (x j) = spike i (u j).property)
    (hi : ∀ j, Integrable (g j) (μ (x j)))
    (hv : ∀ j y, g j y ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < δ) :
    ∃ (V : Type) (_ : Fintype V) (L : Line → Law V) (e : V → Y),
      Physical G none V L ∧ ∀ j,
        (∫ y, g j y ∂μ (x j)) ≤ (L (u j).val).avg (fun k => g j (e k)) + δ := by
  let _ := Fintype.ofFinite J
  obtain ⟨V,v,f,e,hf,he⟩ := representative (μ := fun j => μ (x j))
    (fun j => (hi j).aemeasurable) hv hd
  obtain ⟨L,hL,hm⟩ := h.partition i x u hu f hf
  refine ⟨V,v,L,e,hL,fun j => ?_⟩
  have := h.1 (x j)
  have hh := cell_integral (ν := μ (x j)) f hf (fun k => g j (e k))
  refine (integral_mono_ae (hi j) (hh.1.add (integrable_const δ)) (he j)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hh.1 (integrable_const _),hh.2,integral_const,probReal_univ,one_smul]
  simp only [Law.avg,hm]

open scoped Classical in
omit [Fintype J] in
theorem approximate_step [Finite J] {f : I → O → ℝ}
    (h : During.Recorded G D μ) (i : ι)
    (hu : ∀ j, D (x j) = spike i (u j).property)
    (hi : ∀ j, Integrable (g j) (μ (x j))) (hv : ∀ j y, g j y ∈ Set.Icc (0 : ℝ) 1)
    (hd : 0 < δ) (a : J → I)
    (hQ : ∀ y, ∃ Q, Policy (Physical G none) (fun j => f (a j)) r N Q ∧
      ∀ j, g j y ≤ Q (u j).val j + δ) :
    ∃ Q, Policy (Physical G none) (fun j => f (a j)) (r+1) (N+1) Q ∧
      ∀ j, (∫ y, g j y ∂μ (x j)) ≤ Q (u j).val j + (δ+δ) := by
  let _ := Fintype.ofFinite J
  obtain ⟨V,v,L,e,hL,he⟩ := approximate h i hu hi hv hd
  choose Q hP hb using fun k => hQ (e k)
  refine ⟨_,Policy.single hL hP,fun j => ?_⟩
  refine (he j).trans ((add_le_add (Law.mono _ (fun k => hb k j)) le_rfl).trans_eq ?_)
  rw [Law.add,Law.const,add_assoc]


end Operational
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
