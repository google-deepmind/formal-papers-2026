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

public import Papers.quantum_learning_and_measurement.ResetBridgeExtension
public import Papers.quantum_learning_and_measurement.PhaseQuadrature

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The polar sets for the two prices in the split
-/
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

variable {n : Type} [Fintype n] [DecidableEq n]
variable {V : Submodule ℝ (Mat n)} {F K G Y C D : Mat n}
variable {a b s t : ℝ}

/-- `infoBall` is given by `{K | ∃ F Y, tester V F ∧ (fromBlocks F K K Y).PosSemidef ∧ rp C Y ≤
a^2}`. -/
def infoBall (V : Submodule ℝ (Mat n)) (C : Mat n) (a : ℝ) : Set (Mat n) :=
  {K | ∃ F Y, tester V F ∧ (fromBlocks F K K Y).PosSemidef ∧ rp C Y ≤ a^2}

/-- `residualBall` is given by `{K | ∃ G, tester V G ∧ (b • G+K).PosSemidef ∧ (b •
G-K).PosSemidef}`. -/
def residualBall (V : Submodule ℝ (Mat n)) (b : ℝ) : Set (Mat n) :=
  {K | ∃ G, tester V G ∧ (b • G+K).PosSemidef ∧ (b • G-K).PosSemidef}

lemma info_convex (V : Submodule ℝ (Mat n)) (C : Mat n) (a : ℝ) :
    Convex ℝ (infoBall V C a) := by
  rintro K ⟨F,Y,hF,h₁,hY⟩ L ⟨G,Z,hG,h₂,hZ⟩ u v hu hv he
  refine ⟨_,u • Y + v • Z,hF.mix hG hu hv he,?_,?_⟩
  · simpa only [fromBlocks_smul,fromBlocks_add] using (h₁.smul hu).add (h₂.smul hv)
  · rw [rp_add,rp_smul,rp_smul]
    linarith only [mul_le_mul_of_nonneg_left hY hu,mul_le_mul_of_nonneg_left hZ hv,
      congrArg (· * a^2) he]

lemma residual_convex (V : Submodule ℝ (Mat n)) (b : ℝ) :
    Convex ℝ (residualBall V b) := by
  rintro K ⟨F,hF,h₁,h₂⟩ L ⟨G,hG,h₃,h₄⟩ u v hu hv he
  refine ⟨_,hF.mix hG hu hv he,?_,?_⟩
  · convert (h₁.smul hu).add (h₃.smul hv) using 1
    module
  · convert (h₂.smul hu).add (h₄.smul hv) using 1
    module

variable [Nonempty n]

lemma info_zero (hv : traceless V) (C : Mat n) (a : ℝ) : 0 ∈ infoBall V C a :=
  ⟨_,0,uniform_tester hv,block_diag_psd (uniform_tester hv).1 PosSemidef.zero,
    by rw [rp_zero];exact sq_nonneg _⟩

lemma residual_zero (hv : traceless V) (hb : 0 ≤ b) : 0 ∈ residualBall V b :=
  ⟨_,uniform_tester hv,by rw [add_zero];exact (uniform_tester hv).1.smul hb,
    by rw [sub_zero];exact (uniform_tester hv).1.smul hb⟩

lemma residual_absorbs (hv : traceless V) (hb : 0 < b) (X : Mat n) (hx : X.IsHermitian) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ Y ∈ residualBall V b, a • Y = X := by
  by_cases he : X = 0
  · exact ⟨0,le_rfl,0,residual_zero hv hb.le,by simp [he]⟩
  have hp := norm_pos_iff.mpr he
  let t := ‖X‖ * Fintype.card n / b
  have ht : 0 < t := by unfold t; positivity
  have hs : b • ((Fintype.card n : ℝ)⁻¹ • (1 : Mat n)) =
      t⁻¹ • (‖X‖ • (1 : Mat n)) := by
    rw [smul_smul,smul_smul]
    congr 1
    unfold t
    field_simp
  refine ⟨t,ht.le,t⁻¹ • X,⟨_,uniform_tester hv,?_,?_⟩,smul_inv_smul₀ ht.ne' _⟩
  · have h := IsSelfAdjoint.neg_algebraMap_norm_le_self X hx.isSelfAdjoint
    rw [Algebra.algebraMap_eq_smul_one,Matrix.le_iff,sub_neg_eq_add,add_comm] at h
    rw [hs,← smul_add]
    exact h.smul (inv_nonneg.mpr ht.le)
  · have h := IsSelfAdjoint.le_algebraMap_norm_self X hx.isSelfAdjoint
    rw [Algebra.algebraMap_eq_smul_one,Matrix.le_iff] at h
    rw [hs,← smul_sub]
    exact h.smul (inv_nonneg.mpr ht.le)

omit [Nonempty n] in
lemma residual_of_cross {Z : Mat n} (hz : cross V Z) (hb : 0 ≤ b) :
    b • herm Z ∈ residualBall V b := by
  obtain ⟨F,G,hf,hg,h⟩ := hz
  refine ⟨_,hf.mix hg (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num),?_,?_⟩
  · have hp := (quadrature_psd h (u := 1) (by simp)).smul
      (show 0 ≤ 2*b by positivity)
    rw [quadrature,one_smul] at hp
    convert hp using 1
    unfold herm
    module
  · have hp := (quadrature_psd h (u := -1) (by simp)).smul
      (show 0 ≤ 2*b by positivity)
    rw [quadrature,neg_smul,one_smul,conjTranspose_neg] at hp
    convert hp using 1
    unfold herm
    module

theorem residual_attain (hv : traceless V) (hd : D.IsHermitian) (hb : 0 ≤ b) :
    ∃ K ∈ residualBall V b, K.IsHermitian ∧ rp D K = b * support V D := by
  obtain ⟨Z,hz,he⟩ := (support_duality hv D).1.1
  exact ⟨_,residual_of_cross hz hb,(herm_adj Z).smul (by exact star_trivial b),
    by rw [rp_smul,rp_herm hd,he]⟩

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
