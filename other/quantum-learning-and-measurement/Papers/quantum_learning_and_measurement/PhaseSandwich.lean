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

public import Papers.quantum_learning_and_measurement.PhaseQuadrature
public import Papers.quantum_learning_and_measurement.PhaseAngles
public import Papers.quantum_learning_and_measurement.PhaseDilution

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The finite-budget matrix sandwich and the 32-program construction

The scalar dilution theorem is applied to actual feasible tester traces.
Mixing with the trivial tester realizes the diluted pair in the same PSD
block model. The final theorem accepts any 32 exact maximizers and uses
the best recovered score.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace Phase

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {M : ℕ} {V : Submodule ℝ (Mat n)} {X X₀ X₁ F Z : Mat n}

/-- Mix a feasible block with the trivial uniform tester. -/
def mixed (Z F : Mat n) (l : ℝ) := l • Z + (1-l) • F

lemma mixed_trace (hf : tester V F) (hx : proc V X) (Z : Mat n) (l : ℝ) :
    (X * mixed Z F l).trace = QuantumLearning.Phase.dilute l (X * Z).trace := by
  rw [mixed, mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul,
    trace_smul, hf.2 X hx, Complex.real_smul, Complex.real_smul, Complex.ofReal_sub,
    Complex.ofReal_one, QuantumLearning.Phase.dilute]
  ring

theorem cross.dilution (hz : cross V Z) (hf : tester V F) (hm : 1 ≤ M)
    (h₀ : proc V X₀) (h₁ : proc V X₁) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ cross V (mixed Z F l) ∧
      min (score M X₀ X₁ Z) (3/2) / 6 ≤ phaseGap M X₀ X₁ (mixed Z F l) := by
  obtain ⟨l,ha,hb,hgap⟩ := QuantumLearning.Phase.dilution M hm
    (X₀ * Z).trace (X₁ * Z).trace (hz.disk h₀) (hz.disk h₁)
  refine ⟨l,ha,hb,hz.mix hf.cross_self ha (sub_nonneg.mpr hb) (by ring),?_⟩
  rw [phaseGap, mixed_trace hf h₁, mixed_trace hf h₀]
  exact hgap

variable [Nonempty n]

theorem tCross_lower (hv : traceless V) (hm : 1 ≤ M) (h₀ : proc V X₀) (h₁ : proc V X₁) :
    min (kappa V M X₀ X₁) (3/2) / 6 ≤ tCross V M X₀ X₁ := by
  obtain ⟨Z,hz,he⟩ := kappa_attained M hv h₀ h₁
  obtain ⟨l,_,_,hw,hgap⟩ := hz.dilution (uniform_tester hv) hm h₀ h₁
  rw [he] at hgap
  exact hgap.trans (hw.le_tCross M hv X₀ X₁)

/-- The three inequalities of the phase-score sandwich at identical budgets. -/
theorem sandwich (hv : traceless V) (hm : 1 ≤ M) (h₀ : proc V X₀) (h₁ : proc V X₁) :
    min (kappa V M X₀ X₁) (3/2) / 6 ≤ tCross V M X₀ X₁ ∧
    tCross V M X₀ X₁ ≤ tAll V M X₀ X₁ ∧
    tAll V M X₀ X₁ ≤ min 1 (21/32 * kappa V M X₀ X₁) :=
  ⟨tCross_lower hv hm h₀ h₁, tCross_le_tAll M hv h₀ h₁, tAll_upper hv hm h₀ h₁⟩

omit [Fintype n] [DecidableEq n] [Nonempty n] in
lemma quarter_arithmetic {s k t : ℝ} (hs : 63 / 64 * k ≤ s)
    (ht : t ≤ min 1 (21 / 32 * k)) : t / 4 ≤ min s (3/2) / 6 := by
  rw [le_div_iff₀ (by norm_num)]
  exact le_min (by linarith only [hs,(le_min_iff.mp ht).2])
    (by linarith only [(le_min_iff.mp ht).1])

/-- Any family of exact solutions works. Choose the largest recovered score,
then dilute that recovered block. The certified gap is at least one quarter
of the optimum over every independently normalized joint tester. -/
theorem gridSolutions.quarter {u : Fin 32 → ℝ} {W : Fin 32 → Mat n}
    (h : gridSolutions V M X₀ X₁ u W) (hv : traceless V) (hm : 1 ≤ M)
    (h₀ : proc V X₀) (h₁ : proc V X₁) (hf : tester V F) :
    ∃ j : Fin 32, cross V ((u j)⁻¹ • W j) ∧
      (∀ i, score M X₀ X₁ ((u i)⁻¹ • W i) ≤ score M X₀ X₁ ((u j)⁻¹ • W j)) ∧
      ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ cross V (mixed ((u j)⁻¹ • W j) F l) ∧
        tAll V M X₀ X₁ / 4 ≤ phaseGap M X₀ X₁ (mixed ((u j)⁻¹ • W j) F l) := by
  obtain ⟨j,hz,hbest,hcos⟩ := h.best hv h₀ h₁
  obtain ⟨l,ha,hb,hh,hgap⟩ := hz.dilution hf hm h₀ h₁
  have hs := (mul_le_mul_of_nonneg_right cos_grid.le (kappa_nonneg M hv h₀ h₁)).trans hcos
  exact ⟨j,hz,hbest,l,ha,hb,hh,(quarter_arithmetic hs (tAll_upper hv hm h₀ h₁)).trans hgap⟩

/-- An attained single-copy block and its explicit matrix measurement
reach the one-quarter comparison. -/
theorem quarter (hv : traceless V) (hm : 1 ≤ M) (h₀ : proc V X₀) (h₁ : proc V X₁) :
    ∃ Z H K, cross V Z ∧ joint (M := M) V H K ∧
      advantage H X₀ X₁ = phaseGap M X₀ X₁ Z ∧
      tAll V M X₀ X₁ / 4 ≤ phaseGap M X₀ X₁ Z := by
  obtain ⟨u,W,h⟩ := gridSolutions_exist M hv h₀ h₁
  obtain ⟨j,_,_,l,_,_,hz,hgap⟩ := h.quarter hv hm h₀ h₁ (uniform_tester hv)
  obtain ⟨H,K,ht,he⟩ := hz.joint_advantage M h₀ h₁
  exact ⟨_,H,K,hz,ht,he,hgap⟩


end Phase
end

end Papers.quantum_learning_and_measurement
