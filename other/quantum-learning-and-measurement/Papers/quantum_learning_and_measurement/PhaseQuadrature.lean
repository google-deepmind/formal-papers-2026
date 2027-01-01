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

public import Papers.quantum_learning_and_measurement.PhaseOptimum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Matrix form of the phase measurement

Compressing the powered tester block along the two opposite quadratures
produces two positive effects. Their sum is the average of the two product
testers. This gives the middle inequality independently of any choice of
circuit realizing a single-copy tester.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase

variable {n : Type*} [Fintype n] {M : ℕ} {X X₀ X₁ F G Z : Mat n} {u : ℂ}

/-- The positive effect for one quadrature. -/
def quadrature (F Z G : Mat n) (u : ℂ) : Mat n :=
  (1/4 : ℝ) • (F + G + (u • Z + (u • Z)ᴴ))

omit [Fintype n] in
lemma quadrature_psd [Finite n] (hb : (fromBlocks F Z Zᴴ G).PosSemidef) (hu : u * conj u = 1) :
    (quadrature F Z G u).PosSemidef := by
  let _ := Fintype.ofFinite n
  classical
  have h := hb.mul_mul_conjTranspose_same (fromCols (u • (1 : Mat n)) (1 : Mat n))
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_smul, Complex.star_def,
    conjTranspose_one, fromCols_mul_fromBlocks, fromCols_mul_fromRows,
    Matrix.smul_mul, Matrix.smul_mul, one_mul, one_mul, one_mul, one_mul, add_mul,
    Matrix.mul_smul, Matrix.mul_smul, mul_one, mul_one, mul_one, smul_smul,
    mul_comm (conj u), hu, one_smul] at h
  unfold quadrature
  apply PosSemidef.smul _ (by norm_num)
  rw [conjTranspose_smul, Complex.star_def]
  convert h using 1
  ac_rfl

omit [Fintype n] in
lemma quadrature_sum (F Z G : Mat n) (u : ℂ) :
    quadrature F Z G u + quadrature F Z G (-u) = (1/2 : ℝ) • (F + G) := by
  rw [quadrature, quadrature, neg_smul, conjTranspose_neg, ← neg_add, ← smul_add,
    add_add_add_comm, add_neg_cancel, add_zero, smul_add, ← add_smul]
  norm_num

lemma quadrature_rp (hu : rp X F = 1) (hv : rp X G = 1) (hx : X.IsHermitian) :
    rp (quadrature F Z G u) X = (1 + (u * (X * Z).trace).re) / 2 := by
  rw [rp_comm, quadrature, rp_smul, rp_add, rp_add, rp_add, rp_conj hx,
    hu, hv, rp, Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

/-- Half the distance between the two powered coherence factors. -/
def phaseGap (M : ℕ) (X₀ X₁ Z : Mat n) : ℝ :=
  ‖(X₁ * Z).trace ^ M - (X₀ * Z).trace ^ M‖ / 2

variable [DecidableEq n] {V : Submodule ℝ (Mat n)}

theorem quadrature_joint (M : ℕ) (hf : tester V F) (hg : tester V G)
    (hb : (fromBlocks F Z Zᴴ G).PosSemidef) (hu : u * conj u = 1) :
    joint V (quadrature (copies M F) (copies M Z) (copies M G) u)
      (quadrature (copies M F) (copies M Z) (copies M G) (-u)) := by
  have hp := block_copies_psd M hb
  have hn : (-u) * conj (-u) = 1 := by simpa using hu
  refine ⟨quadrature_psd hp hu, quadrature_psd hp hn, ?_⟩
  rw [quadrature_sum]
  intro Y hy
  rw [Matrix.smul_mul, add_mul, trace_smul, trace_add, hf.normalized M Y hy,
    hg.normalized M Y hy, Complex.real_smul]
  norm_num

lemma quadrature_probability (M : ℕ) (hf : tester V F) (hg : tester V G)
    (hx : proc V X) (Z : Mat n) (u : ℂ) :
    rp (quadrature (copies M F) (copies M Z) (copies M G) u) (copies M X) =
      (1 + (u * (X * Z).trace ^ M).re) / 2 := by
  have hr (Y : Mat n) (hy : tester V Y) : rp (copies M X) (copies M Y) = 1 := by
    rw [rp, trace_copies_mul, hy.2 X hx, one_pow, Complex.one_re]
  rw [quadrature_rp (hr _ hf) (hr _ hg) (copies_psd M hx.1).isHermitian, trace_copies_mul]

/-- Align the last phase with the powered difference, including a zero difference. -/
theorem cross.joint_advantage (hz : cross V Z) (M : ℕ) (h₀ : proc V X₀) (h₁ : proc V X₁) :
    ∃ H K : Mat (Fin M → n), joint V H K ∧ advantage H X₀ X₁ = phaseGap M X₀ X₁ Z := by
  obtain ⟨F,G,hf,hg,hb⟩ := hz
  obtain ⟨u, hu, he⟩ := align ((X₁ * Z).trace ^ M - (X₀ * Z).trace ^ M)
  refine ⟨_, _, quadrature_joint M hf hg hb hu, ?_⟩
  rw [advantage, quadrature_probability M hf hg h₁,
    quadrature_probability M hf hg h₀, ← sub_div, add_sub_add_left_eq_sub,
    ← Complex.sub_re, ← mul_sub, he, Complex.ofReal_re, abs_of_nonneg (by positivity)]
  rfl

/-- Best feasible powered coherence gap. -/
def tCross (V : Submodule ℝ (Mat n)) (M : ℕ) (X₀ X₁ : Mat n) : ℝ :=
  sSup (phaseGap M X₀ X₁ '' {Z | cross V Z})

variable [Nonempty n]

theorem tCross_greatest (M : ℕ) (hv : traceless V) (X₀ X₁ : Mat n) :
    IsGreatest (phaseGap M X₀ X₁ '' {Z | cross V Z}) (tCross V M X₀ X₁) := by
  apply cross_attains hv
  exact (((((continuous_trace_mul X₁).pow M).sub
    ((continuous_trace_mul X₀).pow M)).norm).div_const 2).continuousOn

theorem tCross_attained (M : ℕ) (hv : traceless V) (X₀ X₁ : Mat n) :
    ∃ Z, cross V Z ∧ phaseGap M X₀ X₁ Z = tCross V M X₀ X₁ :=
  (tCross_greatest M hv X₀ X₁).1

theorem cross.le_tCross (hz : cross V Z) (M : ℕ) (hv : traceless V) (X₀ X₁ : Mat n) :
    phaseGap M X₀ X₁ Z ≤ tCross V M X₀ X₁ :=
  (tCross_greatest M hv X₀ X₁).2 ⟨Z,hz,rfl⟩

theorem tCross_le_tAll (M : ℕ) (hv : traceless V) (h₀ : proc V X₀) (h₁ : proc V X₁) :
    tCross V M X₀ X₁ ≤ tAll V M X₀ X₁ := by
  obtain ⟨Z,hz,he⟩ := tCross_attained M hv X₀ X₁
  obtain ⟨H,K,ht,hgap⟩ := hz.joint_advantage M h₀ h₁
  rw [← he, ← hgap]
  exact ht.le_tAll hv X₀ X₁


end Phase
end

end Papers.quantum_learning_and_measurement
