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

public import Papers.quantum_learning_and_measurement.PhaseKappaR
public import Papers.quantum_learning_and_measurement.PhaseParityEstimate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single parity block from a maximizer of the cubic program

The chosen dilution is fixed by the scaled contrast of that same maximizer.
The two gap estimates therefore apply to one and the same bit.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase

variable {n : Type*} [Fintype n] {X₀ X₁ Z F : Mat n} {L M : ℕ}

/-- The scaled absolute contrast b₀ of an individual feasible block. -/
def absContrast (L : ℕ) (X₀ X₁ Z : Mat n) : ℝ := L * ‖((X₁-X₀)*Z).trace‖

/-- The block used to make the parity bit. The choice F is an idle tester. -/
def parityBlock (L : ℕ) (X₀ X₁ Z F : Mat n) : Mat n :=
  mixed Z F (retained (absContrast L X₀ X₁ Z))

variable [DecidableEq n] {V : Submodule ℝ (Mat n)}

lemma cross.parity_block (hz : cross V Z) (hf : tester V F) (L : ℕ) (X₀ X₁ : Mat n) :
    cross V (parityBlock L X₀ X₁ Z F) := by
  obtain ⟨ha,hb,_⟩ := retained_bounds (absContrast L X₀ X₁ Z)
  exact hz.mix hf.cross_self ha (sub_nonneg.mpr hb) (by ring)

/-- Keep the numerical estimate even for a feasible block below the optimum. -/
theorem parityBlock_estimate (h₀ : proc V X₀) (h₁ : proc V X₁) (hL : 1 ≤ L)
    (hz : cross V Z) (hf : tester V F) (hy : scaledLoss L (mid X₀ X₁) Z ≤ 1 / 2) :
    let b := phaseGap L X₀ X₁ (parityBlock L X₀ X₁ Z F)
    let b₀ := absContrast L X₀ X₁ Z
    let r := rScore L (mid X₀ X₁) (X₁-X₀) Z
    9/20 * Real.exp (-scaledLoss L (mid X₀ X₁) Z) * min b₀ (3/2) ≤ b ∧
    2/5 * min 1 r ≤ b ∧
    (b ≤ 1/32 → b₀ < 1/8 ∧ 499/1000 * r ≤ b) := by
  let W := parityBlock L X₀ X₁ Z F
  let C := mid X₀ X₁
  let y := scaledLoss L C Z
  let b₀ := absContrast L X₀ X₁ Z
  let c := (C*W).trace
  let h := ((X₁*W).trace - (X₀*W).trace)/2
  have hc : proc V C := h₀.mid h₁
  have hy0 : 0 ≤ y := hz.scaledLoss_nonneg L hc
  obtain ⟨ha,hb,he⟩ := retained_bounds b₀
  have hloss : (L:ℝ)*(1-c.re) ≤ y := by
    have heq : (L:ℝ)*(1-c.re) = retained b₀ * y := by
      change (L:ℝ)*(1-rp C (mixed Z F (retained b₀))) = retained b₀ * scaledLoss L C Z
      rw [mixed, rp_add, rp_smul, rp_smul, hf.rp_eq hc, scaledLoss]
      ring
    exact heq.trans_le (mul_le_of_le_one_left hy0 hb)
  have hh : (L:ℝ)*‖h‖ = min b₀ (3/2)/2 := by
    have hd : ((X₁*W).trace - (X₀*W).trace) =
        (retained b₀ : ℂ) * ((X₁-X₀)*Z).trace := by
      change (X₁*mixed Z F (retained b₀)).trace - (X₀*mixed Z F (retained b₀)).trace = _
      rw [mixed_trace hf h₁, mixed_trace hf h₀, sub_mul, trace_sub]
      unfold QuantumLearning.Phase.dilute
      ring
    unfold h
    rw [hd, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_of_nonneg ha,
      ← mul_div_assoc, mul_left_comm, ← he]
    rfl
  have hr : rScore L C (X₁-X₀) Z ≤ (1-y/3)^3 * b₀ := by
    have him := (le_abs_self _).trans (Complex.abs_im_le_norm ((X₁-X₀)*Z).trace)
    rw [rScore, show b₀ = L * ‖((X₁-X₀)*Z).trace‖ from rfl, mul_left_comm ((1-y/3)^3),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left him (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg hy))
  have hest := parity_estimate hL hy0 hy hloss hh hr
  have hm : c = ((X₀*W).trace + (X₁*W).trace)/2 := mid_trace X₀ X₁ W
  have hplus : c+h = (X₁*W).trace := by rw [hm]; unfold h; ring
  have hminus : c-h = (X₀*W).trace := by rw [hm]; unfold h; ring
  rw [hplus,hminus] at hest
  exact hest

/-- An arbitrary maximizer works with any idle tester. A small measured
gap forces the retained fraction to be one. -/
theorem R_parity (h₀ : proc V X₀) (h₁ : proc V X₁) (hL : 1 ≤ L)
    (hz : cross V Z) (hf : tester V F) (hy : scaledLoss L (mid X₀ X₁) Z ≤ 1 / 2)
    (he : rScore L (mid X₀ X₁) (X₁ - X₀) Z = R V L (mid X₀ X₁) (X₁ - X₀)) :
    let W := parityBlock L X₀ X₁ Z F
    let b := phaseGap L X₀ X₁ W
    let r := R V L (mid X₀ X₁) (X₁-X₀)
    cross V W ∧ 2/5 * min 1 r ≤ b ∧
      (b ≤ 1/32 → absContrast L X₀ X₁ Z < 1/8 ∧ W = Z ∧ 499/1000 * r ≤ b) := by
  obtain ⟨_,hl,hs⟩ := parityBlock_estimate h₀ h₁ hL hz hf hy
  rw [he] at hl hs
  refine ⟨hz.parity_block hf L X₀ X₁,hl,fun hb => ?_⟩
  obtain ⟨hsmall,hgap⟩ := hs hb
  refine ⟨hsmall,?_,hgap⟩
  simp [parityBlock, mixed, retained, show absContrast L X₀ X₁ Z ≤ 3/2 by linarith]

variable [Nonempty n]

/-- The optimizer, its explicit physical cross block and joint two-outcome
effects are obtained together. -/
theorem R_parity_exists (hv : traceless V) (h₀ : proc V X₀) (h₁ : proc V X₁) (hL : 1 ≤ L) :
    ∃ Z F W H K, cross V Z ∧ scaledLoss L (mid X₀ X₁) Z ≤ 1/2 ∧
      rScore L (mid X₀ X₁) (X₁-X₀) Z = R V L (mid X₀ X₁) (X₁-X₀) ∧
      tester V F ∧ W = parityBlock L X₀ X₁ Z F ∧ cross V W ∧
      joint (M := L) V H K ∧ advantage H X₀ X₁ = phaseGap L X₀ X₁ W ∧
      2/5 * min 1 (R V L (mid X₀ X₁) (X₁-X₀)) ≤ phaseGap L X₀ X₁ W ∧
      (phaseGap L X₀ X₁ W ≤ 1/32 → W = Z ∧
        499/1000 * R V L (mid X₀ X₁) (X₁-X₀) ≤ phaseGap L X₀ X₁ W) := by
  obtain ⟨Z,hz,hy,he⟩ := R_attained L hv (h₀.mid h₁) (X₁-X₀)
  have hf := uniform_tester hv
  obtain ⟨hw,hg,hs⟩ := R_parity h₀ h₁ hL hz hf hy he
  obtain ⟨H,K,hj,ha⟩ := hw.joint_advantage L h₀ h₁
  exact ⟨Z,_,_,H,K,hz,hy,he,hf,rfl,hw,hj,ha,hg,fun hb => (hs hb).2⟩

/-- When there are at most two full blocks, the unrestricted advantage
is already at most 26 times the measured advantage of one small-gap bit. -/
theorem tAll_short_parity (hv : traceless V) (h₀ : proc V X₀) (h₁ : proc V X₁)
    (hL : 1 ≤ L) (hM : L ≤ M) (hn : M / L ≤ 2)
    {b : ℝ} (hb : 499 / 1000 * R V L (mid X₀ X₁) (X₁ - X₀) ≤ b) :
    tAll V M X₀ X₁ ≤ 26 * b := by
  have hs : Real.sqrt 5 ≤ 9/4 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hr := R_nonneg L hv (h₀.mid h₁) (h₁.1.isHermitian.sub h₀.1.isHermitian)
  linarith only [hb,hr,tAll_short_R hv h₀ h₁ hL hM hn,mul_le_mul_of_nonneg_right hs hr]


end Phase
end

end Papers.quantum_learning_and_measurement
