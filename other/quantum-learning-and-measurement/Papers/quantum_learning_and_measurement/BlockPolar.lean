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

public import Papers.quantum_learning_and_measurement.BlockTraceNorm

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Polar decomposition and the trace dual

For arbitrary complex matrices, including singular or non-Hermitian
estimates, the trace norm equals the maximum real trace pairing over
all operator-norm contractions. We construct the maximizing contraction
by inverting only the nonzero eigenvalues of the absolute value.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Lower

variable {D Ω : Type*} [Fintype D] [DecidableEq D] [Fintype Ω] {X : Mat D}

omit [DecidableEq D] in
private theorem reciprocal (X : Mat D) :
    let _ : DecidableEq D := Classical.decEq D
    ∃ G : Mat D, IsSelfAdjoint G ∧
      G * (CFC.abs X * CFC.abs X) = CFC.abs X ∧
      IsStarProjection (CFC.abs X * G) := by
  classical
  dsimp only
  let s := Resolution.ofHermitian (CFC.abs_nonneg X).isSelfAdjoint.isHermitian
  let b := fun i => (s.ev i : ℂ)
  let f := fun i => (b i)⁻¹
  let G := s.rotate f
  have hb : CFC.abs X = s.rotate b := by
    rw [Resolution.rotate]
    exact (by rw [← s.eig, mul_assoc, s.right, mul_one] :
      CFC.abs X = s.U * diagonal (fun i => (s.ev i : ℂ)) * star s.U)
  have hg : IsSelfAdjoint G := s.rotate_star _ fun i => by simp [f, b]
  refine ⟨G, hg, ?_, ?_⟩
  · rw [hb]
    unfold G
    rw [s.rotate_mul, s.rotate_mul]
    apply congrArg s.rotate
    funext i
    by_cases h : b i = 0
    · simp [f, h]
    · exact inv_mul_cancel_left₀ h _
  · let a := univ.filter fun i => b i ≠ 0
    have he : CFC.abs X * G = s.cut a := by
      conv_lhs => lhs; rw [hb]
      rw [Resolution.cut]
      unfold G
      rw [s.rotate_mul]
      apply congrArg s.rotate
      funext i
      by_cases h : b i = 0
      · simp [a, f, h]
      · simp [a, f, h]
    rw [he]
    exact s.cut_projection a

theorem polar (X : Mat D) :
    ∃ V : Mat D, ‖V‖ ≤ 1 ∧ star V * X = CFC.abs X ∧ V * CFC.abs X = X := by
  obtain ⟨G, hg, hr, hp⟩ := reciprocal X
  let V := X * G
  have h₀ : star V * X = CFC.abs X := by
    rw [show V = X * G from rfl, star_mul, hg.star_eq, mul_assoc, ← CFC.abs_mul_abs, hr]
  have h₁ : star V * V = CFC.abs X * G := by
    change star V * (X * G) = _
    rw [← mul_assoc, h₀]
  have hn : ‖V‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), sq, ← CStarRing.norm_star_mul_self, h₁]
    exact hp.norm_le
  refine ⟨V, hn, h₀, ?_⟩
  have h₂ : star X * V = CFC.abs X := by
    rw [← (CFC.abs_nonneg X).isSelfAdjoint.star_eq]
    exact (by rw [star_mul, star_star] : star X * V = star (star V * X)).trans (congrArg star h₀)
  have h₃ : CFC.abs X * (CFC.abs X * G) = CFC.abs X := by
    rw [← mul_assoc, CFC.abs_mul_abs, mul_assoc]
    exact h₂
  apply sub_eq_zero.mp
  rw [← star_mul_self_eq_zero, star_sub, star_mul, (CFC.abs_nonneg X).star_eq, sub_mul, mul_sub,
    mul_sub, ← mul_assoc (star X) V, h₂, mul_assoc (CFC.abs X) (star V) X, h₀,
    ← mul_assoc (CFC.abs X * star V) V, mul_assoc (CFC.abs X) (star V) V, h₁, h₃,
    CFC.abs_mul_abs, sub_self]

private theorem positive_bound {P W : Mat D} (hp : 0 ≤ P) (hw : ‖W‖ ≤ 1) :
    pair W P ≤ (Matrix.trace P).re := by
  have hn := (norm_herm W).trans hw
  have h₁ : herm W ≤ 1 := by
    apply (IsSelfAdjoint.le_algebraMap_norm_self _ (herm_self W)).trans
    simpa only [map_one] using algebraMap_mono (Mat D) hn
  have h₂ := (Complex.nonneg_iff.mp (Registers.trace_positive hp (sub_nonneg.mpr h₁))).1
  rw [mul_sub, mul_one, trace_sub, Complex.sub_re] at h₂
  have h₃ : pair W P = pair P W := congrArg Complex.re (trace_mul_comm W P)
  rw [h₃, ← pair_herm hp.isSelfAdjoint W]
  exact sub_nonneg.mp h₂

theorem trace_dual_bound (X : Mat D) {K : Mat D} (hk : ‖K‖ ≤ 1) :
    pair K X ≤ traceNorm X := by
  obtain ⟨V, hv, _, he⟩ := polar X
  have hn : ‖K * V‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hk)
  have h := positive_bound (CFC.abs_nonneg X) hn
  rw [pair, mul_assoc, he] at h
  exact h

theorem trace_dual (X : Mat D) :
    ∃ K : Mat D, ‖K‖ ≤ 1 ∧ pair K X = traceNorm X := by
  obtain ⟨V, hv, he, _⟩ := polar X
  exact ⟨star V, by rwa [norm_star], by rw [pair, he, traceNorm]⟩

end Lower


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
