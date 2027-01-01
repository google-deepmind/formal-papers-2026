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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralSpanning

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A simultaneous comparison in every direction of the parameter space
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E}

/-- Abbreviation for `Module.finrank ℝ (Submodule.span ℝ K)`. -/
abbrev dimension (K : Set E) := Module.finrank ℝ (Submodule.span ℝ K)

theorem covering (hc : IsCompact K) (hp : 0 < dimension K) :
    ∃ z : Fin (1000 * dimension K) → E, (∀ i, z i ∈ K) ∧
      ∀ g ∈ K, ∀ L : E →L[ℝ] ℝ, 999 * (L g)^2 ≤ ∑ i, (L (z i))^2 := by
  let V := Submodule.span ℝ K
  let b := Module.finBasis ℝ V
  let w := b.equivFun
  have hs := separates (K := K) w
  have hk := (restricted hc).image (show Continuous w from
      w.toLinearMap.continuous_of_finiteDimensional)
  have : Nonempty (Fin (dimension K)) := ⟨⟨0,hp⟩⟩
  obtain ⟨u,hu,ht⟩ := uniform_rows (κ := Fin (1000 * dimension K)) hk hs (by simp [dimension,V])
  choose z hz he using hu
  refine ⟨fun i => z i,hz,?_⟩
  intro g hg L
  let H := fun i => L (b i).val
  have hm (x : V) : w x ⬝ᵥ H = L x.val := by
    have hy := congrArg (fun t : V => L t.val) (b.equivFun_symm_apply (w x))
    rw [show b.equivFun.symm (w x) = x from w.symm_apply_apply x] at hy
    simpa only [dotProduct,H,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,
      smul_eq_mul] using hy.symm
  let y : V := ⟨g,Submodule.subset_span hg⟩
  have hv := ht (w y) ⟨y,hg,rfl⟩ H
  simpa only [← he,hm,y] using hv

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
