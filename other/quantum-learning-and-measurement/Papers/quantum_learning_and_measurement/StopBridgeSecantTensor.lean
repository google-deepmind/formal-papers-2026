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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantExpand

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}
namespace Contact

omit [Fintype α] [Fintype β] in
theorem tensor (hf : Contact Z F t u δ k) (hg : Contact R G t u δ l) (h : Close t u δ)
    (hk : 0 ≤ k) (hl : 0 ≤ l) :
    Contact (Z ⊗ₖ R) (fun x => F x ⊗ₖ G x) t u δ (4*k*l) := by
  have hpos := hf.positive.kronecker hg.positive
  have hs := mul_nonneg hk hl
  refine ⟨hpos,(hf.base.tensor hg.base).widen hpos (by nlinarith only [hs]),
    slope_bound hk hl hf.base hg.base hf.first hg.first hf.positive hg.positive
      h.ne₁ (h.t_le.trans h.small),
    slope_bound hk hl hf.base hg.base hf.second hg.second hf.positive hg.positive
      h.ne₂ (h.u_le.trans h.small),?_⟩
  rw [slope_difference F G h]
  have hx := (hf.error.tensor hg.base).add (hf.base.tensor hg.error)
  have ht := (hf.first.tensor hg.first).mul t
  have hu := (hf.second.tensor hg.second).mul u
  refine (hx.add (ht.sub hu)).widen hpos ?_
  nlinarith only [mul_le_mul_of_nonneg_right h.t_le hs,mul_le_mul_of_nonneg_right h.u_le hs]

omit [Fintype α] [Fintype β] in
theorem relabel (hf : Contact Z F t u δ k) (e : β → α) :
    Contact (Z.submatrix e e) (fun x => (F x).submatrix e e) t u δ k := by
  let L : Mat α →ₗ[ℝ] Mat β :=
    { toFun := fun X => X.submatrix e e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact hf.of_map L fun _ hx => hx.submatrix e

theorem read (hf : Contact Z F t u δ k) (hb : B.PosSemidef) :
    |slope (fun x => rp B (F x)) false t - slope (fun x => rp B (F x)) true u| ≤
      δ*k * rp B Z := by
  have h := hf.error.read hb
  change |pairMap B _| ≤ _ at h
  simp only [slope,map_sub,map_smul] at h
  exact h

end Contact
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
