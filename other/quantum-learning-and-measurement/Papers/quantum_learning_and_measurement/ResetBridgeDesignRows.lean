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

public import Papers.quantum_learning_and_measurement.ResetBridgeDesignSpanner

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset
open scoped Matrix

noncomputable section
namespace QuantumLearning.Reset.Reuse.Design


/-- Abbreviation for `2 * p - 1`. -/
abbrev slots (p : ℕ) : ℕ := 2 * p - 1

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
variable {β : Type} [TopologicalSpace β] {s : Set β}

theorem rows (hp : 0 < Module.finrank ℝ E) (hc : IsCompact s)
    (f : β → E →ₗ[ℝ] ℝ) (hf : ∀ x, ContinuousOn (fun a => f a x) s)
    (hsep : ∀ x, (∀ a ∈ s, f a x = 0) → x = 0) :
    ∃ v : Fin (slots (Module.finrank ℝ E)) → β, (∀ i, v i ∈ s) ∧
      ∀ a ∈ s, ∀ x, (f a x) ^ 2 ≤ ∑ i, (f (v i) x) ^ 2 := by
  let b := Module.finBasis ℝ E
  let g := fun a i => f a (b i)
  have hg (a : β) (H : Fin (Module.finrank ℝ E) → ℝ) : g a ⬝ᵥ H = f a (b.equivFun.symm H) := by
    rw [dotProduct_comm, b.equivFun_symm_apply, map_sum]
    simp only [dotProduct, g, map_smul, smul_eq_mul]
  have hsep' : Separating (g '' s) := by
    intro H h
    apply b.equivFun.symm.injective
    rw [map_zero]
    apply hsep
    intro a ha
    rw [← hg]
    exact h _ ⟨a, ha, rfl⟩
  have hc' : IsCompact (g '' s) :=
    hc.image_of_continuousOn (continuousOn_pi.mpr (fun i => hf (b i)))
  have : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0,hp⟩⟩
  obtain ⟨u, hu, hbound⟩ := spanner (κ := Fin (slots (Module.finrank ℝ E))) hc' hsep'
    (by simp [slots])
  choose v hv hval using hu
  refine ⟨v, hv, fun a ha x => ?_⟩
  have hh := hbound _ ⟨a, ha, rfl⟩ (b.equivFun x)
  simpa only [← hval, hg, b.equivFun.symm_apply_apply] using hh

end QuantumLearning.Reset.Reuse.Design

end

end Papers.quantum_learning_and_measurement
