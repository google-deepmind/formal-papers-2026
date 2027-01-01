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

public import Papers.quantum_learning_and_measurement.StopBridgeSecantProduct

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
/-- Abbreviation for `Option Bool`. -/
abbrev Time := Option Bool
variable {F : Time → Mat α} {G : Time → Mat β}
/-- `sample` in the companion construction. -/
def sample [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) (t u : ℝ) : Time → E
  | none => 0
  | some false => t • v
  | some true => u • v

/-- `slope` is given by `r⁻¹ • (F (some b) - F none)`. -/
def slope {V : Type} [AddCommGroup V] [Module ℝ V] (F : Time → V) (b : Bool) (r : ℝ) :=
  r⁻¹ • (F (some b) - F none)

/-- Fields of `Close` for the companion construction: `pos`, `small`, `ne₁`, `ne₂`, `t_le`,
`u_le`. -/
structure Close (t u δ : ℝ) : Prop where
  /-- `Close.pos` has type `0 < δ`. -/
  pos : 0 < δ
  /-- `Close.small` has type `δ ≤ 1`. -/
  small : δ ≤ 1
  /-- `Close.ne₁` has type `t ≠ 0`. -/
  ne₁ : t ≠ 0
  /-- `Close.ne₂` has type `u ≠ 0`. -/
  ne₂ : u ≠ 0
  /-- `Close.t_le` has type `|t| ≤ δ`. -/
  t_le : |t| ≤ δ
  /-- `Close.u_le` has type `|u| ≤ δ`. -/
  u_le : |u| ≤ δ

/-- Fields of `Contact` for the companion construction: `positive`, `base`, `first`, `second`,
`error`. -/
structure Contact (Z : Mat α) (F : Time → Mat α) (t u δ k : ℝ) : Prop where
  /-- `Contact.positive` has type `Z.PosSemidef`. -/
  positive : Z.PosSemidef
  /-- `Contact.base` has type `Within Z (F none) k`. -/
  base : Within Z (F none) k
  /-- `Contact.first` has type `Within Z (slope F false t) k`. -/
  first : Within Z (slope F false t) k
  /-- `Contact.second` has type `Within Z (slope F true u) k`. -/
  second : Within Z (slope F true u) k
  /-- `Contact.error` has type `Within Z (slope F false t - slope F true u) (δ*k)`. -/
  error : Within Z (slope F false t - slope F true u) (δ*k)

namespace Contact

omit [Fintype α] in
theorem constant (hd : 0 ≤ δ) (hz : Z.PosSemidef) :
    Contact Z (fun _ => Z) t u δ 1 := by
  have h₀ := Within.zero hz (le_refl (0:ℝ))
  have h₁ := h₀.widen hz zero_le_one
  refine ⟨hz,.refl hz,?_,?_,?_⟩
  · simpa only [slope,sub_self,smul_zero] using h₁
  · simpa only [slope,sub_self,smul_zero] using h₁
  · simpa only [slope,sub_self,smul_zero,mul_one] using Within.zero hz hd

omit [Fintype α] in
theorem widen (h : Contact Z F t u δ k) (hd : 0 ≤ δ) (hl : k ≤ l) :
    Contact Z F t u δ l :=
  ⟨h.positive,h.base.widen h.positive hl,h.first.widen h.positive hl,
    h.second.widen h.positive hl,h.error.widen h.positive (mul_le_mul_of_nonneg_left hl hd)⟩

omit [Fintype α] [Fintype β] in
theorem of_map (h : Contact Z F t u δ k) (L : Mat α →ₗ[ℝ] Mat β)
    (hp : ∀ A, A.PosSemidef → (L A).PosSemidef) :
    Contact (L Z) (L ∘ F) t u δ k := by
  refine ⟨hp _ h.positive,h.base.of_map L hp,?_,?_,?_⟩
  · simpa only [slope,Function.comp_apply,map_smul,map_sub] using h.first.of_map L hp
  · simpa only [slope,Function.comp_apply,map_smul,map_sub] using h.second.of_map L hp
  · simpa only [slope,Function.comp_apply,map_smul,map_sub] using h.error.of_map L hp

omit [Fintype β] in
theorem push (h : Contact Z F t u δ k) (C : Operation α β) :
    Contact (C.push Z) (C.push ∘ F) t u δ k := h.of_map C.map (fun _ => C.push_psd)

omit [Fintype α] in
theorem sum [Fintype ι] {F : ι → Time → Mat α} {Z : ι → Mat α}
    (h : ∀ i, Contact (Z i) (F i) t u δ k) :
    Contact (∑ i, Z i) (fun b => ∑ i, F i b) t u δ k := by
  refine ⟨posSemidef_sum _ fun i _ => (h i).positive,
    Within.sum (fun i => (h i).base),?_,?_,?_⟩
  · simpa only [slope,Finset.sum_sub_distrib,← Finset.smul_sum] using
      Within.sum (fun i => (h i).first)
  · simpa only [slope,Finset.sum_sub_distrib,← Finset.smul_sum] using
      Within.sum (fun i => (h i).second)
  · simpa only [slope,Finset.sum_sub_distrib,← Finset.smul_sum] using
      Within.sum (fun i => (h i).error)

end Contact
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
