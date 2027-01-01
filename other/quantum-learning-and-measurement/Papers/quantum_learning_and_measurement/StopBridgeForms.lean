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

public import Papers.quantum_learning_and_measurement.StopBridgeMulti

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter MeasureTheory Finset
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Phase.Certification.Integrated.Sampling
variable {A B C T U Ω : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    {n : ℕ} {f : A → B} {g : B → C}


theorem Flat.ofLinear (h : IsLinearMap ℝ f) : Flat f := by
  intro r x y
  rw [h.map_add,h.map_smul,h.map_zero,smul_zero,sub_zero]

theorem compose (hg : IsLinearMap ℝ g) (hf : IsLinearMap ℝ f) :
    IsLinearMap ℝ (fun x => g (f x)) := by
  constructor
  · intro x y
    rw [hf.map_add,hg.map_add]
  · intro r x
    rw [hf.map_smul,hg.map_smul]

theorem combine {g : A → B} (hf : IsLinearMap ℝ f) (hg : IsLinearMap ℝ g) :
    IsLinearMap ℝ (fun x => f x + g x) := by
  constructor
  · intro x y
    rw [hf.map_add,hg.map_add]
    abel
  · intro r x
    rw [hf.map_smul,hg.map_smul,smul_add]

theorem total [Fintype T] {F : T → A → B} (h : ∀ t, IsLinearMap ℝ (F t)) :
    IsLinearMap ℝ (fun x => ∑ t, F t x) := by
  constructor
  · intro x y
    rw [← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => (h i).map_add x y
  · intro r x
    rw [Finset.smul_sum]
    exact sum_congr rfl fun i _ => (h i).map_smul r x

theorem Multi.post {F : (Fin n → A) → B}
    (hf : Multi F) (hg : IsLinearMap ℝ g) : Multi (fun K => g (F K)) := by
  induction n with
  | zero => trivial
  | succ k ih =>
    rw [Multi] at hf ⊢
    exact ⟨fun K => (Flat.ofLinear hg).comp (hf.1 K),fun J => ih (hf.2 J)⟩

/-- Fields of `Form` for the companion construction: `linear`, `multi`. -/
structure Form (F : A → (Fin n → C) → B) : Prop where
  /-- `Form.linear` has type `∀ K, IsLinearMap ℝ (fun x => F x K)`. -/
  linear : ∀ K, IsLinearMap ℝ (fun x => F x K)
  /-- `Form.multi` has type `∀ x, Multi (F x)`. -/
  multi : ∀ x, Multi (F x)

theorem Form.small [FiniteDimensional ℝ A] [FiniteDimensional ℝ C]
    {F : Ω → A → (Fin n → C) → B} (h : ∀ x, Form (F x)) :
    Small (fun p : A × (Fin n → C) => fun x => F x p.1 p.2) := by
  apply Small.flat (F := fun P K x => F x P K)
  · exact fun P => (Multi.pi (fun x => (h x).multi P)).small
  · intro K r X Y
    funext x
    exact Flat.ofLinear ((h x).linear K) r X Y

end Phase.Certification.Integrated.Sampling
end

end Papers.quantum_learning_and_measurement
