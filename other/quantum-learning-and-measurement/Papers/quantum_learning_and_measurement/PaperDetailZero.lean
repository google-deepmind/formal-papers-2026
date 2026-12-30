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

public import Papers.quantum_learning_and_measurement.PhaseJoint
public import Papers.quantum_learning_and_measurement.PhasePorts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Zero contrast forces identical processes
-/

noncomputable section
namespace QuantumLearning.PaperDetail

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
open scoped Matrix.Norms.L2Operator
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y : Mat n}

/-- `block` is given by `fromBlocks 0 Z Zᴴ 0`. -/
def block (Z : Mat n) : Mat (n ⊕ n) := fromBlocks 0 Z Zᴴ 0

lemma near (hv : traceless V) : ∀ᶠ Z : Mat n in 𝓝 0, cross V Z := by
  let r : ℝ := (Fintype.card n : ℝ)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hc : Continuous (fun Z : Mat n => ‖block Z‖) := by
    apply Continuous.norm
    apply continuous_matrix
    rintro (i|i) (j|j) <;>
      simp only [block, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, conjTranspose_apply] <;> fun_prop
  have h0 : ‖block (0:Mat n)‖ < r := by
    have he : block (0:Mat n) = 0 := by ext (i|i) (j|j) <;> simp [block]
    rwa [he,norm_zero]
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h0)] with Z hz
  change ‖block Z‖ < r at hz
  have hh : (block Z).IsHermitian := by
    rw [IsHermitian,block,fromBlocks_conjTranspose]
    simp
  have h := IsSelfAdjoint.neg_algebraMap_norm_le_self _ hh
  rw [Algebra.algebraMap_eq_smul_one,Matrix.le_iff,sub_neg_eq_add] at h
  have hp := h.add (PosSemidef.one.smul (sub_nonneg.mpr hz.le))
  rw [add_assoc,← add_smul,add_sub_cancel] at hp
  refine ⟨_,_,uniform_tester hv,uniform_tester hv,?_⟩
  convert hp using 1
  ext (i|i) (j|j) <;> simp [block,r,Matrix.one_apply]

theorem zero_contrast {M : ℕ} (hm : 1 ≤ M) (hv : traceless V)
    (hx : proc V X) (hy : proc V Y) (hk : kappa V M X Y = 0) : X = Y := by
  apply rp_ext
  intro Z
  have ht : Tendsto (fun t : ℝ => t • Z) (𝓝[>] 0) (𝓝 0) := by
    have hu : Continuous (fun t : ℝ => t • Z) := by fun_prop
    simpa only [zero_smul] using (hu.continuousWithinAt
      (s:=Set.Ioi 0) (x:= (0:ℝ))).tendsto
  obtain ⟨t,hz,ht⟩ := ((ht.eventually (near hv)).and self_mem_nhdsWithin).exists
  have hh := score_le_kappa M hv hx hy hz
  rw [hk,score,div_le_iff₀ (charge_pos M hx hy hz),zero_mul] at hh
  have hM : 0 < (M:ℝ) := by exact_mod_cast hm
  rw [← mul_zero (M:ℝ)] at hh
  have h0 := norm_le_zero_iff.mp (le_of_mul_le_mul_left hh hM)
  have he : rp X (t • Z) = rp Y (t • Z) := congrArg Complex.re (sub_eq_zero.mp h0).symm
  rw [rp_smul,rp_smul] at he
  exact mul_left_cancel₀ (ne_of_gt ht) he

end QuantumLearning.PaperDetail


end

end Papers.quantum_learning_and_measurement
