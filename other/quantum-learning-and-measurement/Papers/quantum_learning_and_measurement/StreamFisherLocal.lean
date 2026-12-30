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

public import Papers.quantum_learning_and_measurement.StreamFisherAlign
public import Papers.quantum_learning_and_measurement.PhaseCurve

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Local phase extraction at an arbitrary heterogeneous site

The allowance need not be small. Above 2/3 the zero gauge and a
diagonal tester already suffice.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream.ListFI

open Phase.Metrology

open QuantumLearning.CombFactor

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}
variable {p t δ b s d : ℝ}

omit [DecidableEq k] in
lemma tag_bound (hx : proc V (U * Uᴴ)) (hs : 0 ≤ s)
    (ha : ∀ F, tester V F → rp F (W * Wᴴ) ≤ s ^ 2) (hf : tester V F) :
    |tag U W F| ≤ s := by
  classical
  obtain ⟨C,rfl⟩ := constant_square hf.1
  let A := Cᴴ
  have he : Aᴴ*A = C*Cᴴ := by simp [A]
  rw [← he] at hf ⊢
  rw [tag_eq]
  have hW : ((A*W)ᴴ*(A*W)).trace.re ≤ s^2 := by
    rw [history_pairing]
    exact (rp_comm _ _).le.trans (ha _ hf)
  have hU : ((A*U)ᴴ*(A*U)).trace.re ≤ (1:ℝ)^2 := by rw [arm_mass hf hx]; norm_num
  simpa using hs_im hs zero_le_one hW hU

omit [DecidableEq k] in
lemma zero_gauge (hx : proc V (U * Uᴴ)) (hs : 0 ≤ s)
    (ha : ∀ F, tester V F → rp F (W * Wᴴ) ≤ s ^ 2)
    (hd : 0 ≤ δ) (hh : tester V H) (hS : S ∈ signedSet V)
    (hb : ∀ h : Mat k, h.IsHermitian → b ≤ fit U W δ (H,S) h) :
    b ≤ δ*s+s := by
  classical
  have h := hb 0 Matrix.isHermitian_zero
  simp only [fit,twist,Matrix.mul_zero,smul_zero,add_zero] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hd) ?_)
  · apply le_of_sq_le_sq _ hs
    rw [amp_sq hh.1]
    exact ha H hh
  obtain ⟨F,G,hf,hg,p,t,hp,ht,he,rfl⟩ := signedSet_iff.mp hS
  rw [tag_ssub]
  linarith only [congrArg (fun z => z*s) he,
    mul_le_mul_of_nonneg_left (abs_le.mp (tag_bound hx hs ha hf)).2 hp,
    mul_le_mul_of_nonneg_left (abs_le.mp (tag_bound hx hs ha hg)).1 ht]

lemma radius_conversion (hd : 0 ≤ δ) :
    (5/3)*Metrology.radius δ ≤ Real.sqrt (5/2)*δ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,radius_sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/2)]
  exact le_of_eq (by ring)

omit [DecidableEq k] in
/-- The bound retains its constants even when a single site dominates the support vector. -/
theorem site (hx : proc V X) (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hs : 0 ≤ s) (ha : ∀ F, tester V F → rp F (W * Wᴴ) ≤ s ^ 2)
    (hd : 0 ≤ δ) (hh : tester V H) (hS : S ∈ signedSet V)
    (hb : ∀ h : Mat k, h.IsHermitian → b ≤ fit U W δ (H,S) h) :
    ∃ Z, cross V Z ∧ (X*Z).trace.im = 0 ∧ 1-rp X Z ≤ (9/20)*δ^2 ∧
      b ≤ (1+Real.sqrt (5/2))*δ*s + (5/6)*(D*Z).trace.im := by
  classical
  have hx' : proc V (U*Uᴴ) := hX ▸ hx
  rcases le_total δ (2/3) with hl|hl
  · have hd' : δ^2 ≤ 4/9 := by nlinarith only [hd,hl]
    obtain ⟨F,G,hf,hg,p,t,hp,ht,he,rfl⟩ := signedSet_iff.mp hS
    obtain ⟨h1,h2,hc⟩ := branch_full hx' hf hg hh hp ht he hd hd' hb
    obtain ⟨Z,hz,hi,hr,hslope⟩ := real_slope h1 h2 hx hX hD hs
      (show 0 ≤ Metrology.radius δ from Real.sqrt_nonneg _) ha hc
    refine ⟨Z,hz,hi,?_,?_⟩
    · rw [radius_sq] at hr
      linarith only [hr]
    linarith only [branch_phase hx' hf hg hh hs (ha H hh) hd hb,hslope,
      mul_le_mul_of_nonneg_right (radius_conversion hd) hs]
  have hδ : 1 ≤ Real.sqrt (5/2)*δ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5/2)]
    nlinarith only [hl]
  have hT : D.IsHermitian := by simp [hD,Matrix.IsHermitian,add_comm]
  refine ⟨H,hh.cross_self,by rw [hh.2 _ hx,Complex.one_im],?_,?_⟩
  · rw [rp,hh.2 _ hx,Complex.one_re,sub_self]
    positivity
  rw [trace_im_zero hT hh.1.isHermitian]
  linarith only [zero_gauge hx' hs ha hd hh hS hb,mul_le_mul_of_nonneg_right hδ hs]


end Phase.Stream.ListFI
end

end Papers.quantum_learning_and_measurement
