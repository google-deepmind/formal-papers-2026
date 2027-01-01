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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitRows

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}
variable {q q' : Report n}

/-- `Accurate` is given by `∀ q ∈ reports V, (mean q X - mean q Y) ^ 2 ≤ h ^ 2 / 64 * denom q X
h`. -/
def Accurate (V : Submodule ℝ (Mat n)) (h : ℝ) (X Y : Mat n) : Prop :=
  ∀ q ∈ reports V, (mean q X - mean q Y) ^ 2 ≤ h ^ 2 / 64 * denom q X h

/-- `retain` is given by `{X | proc V X ∧ ∀ q ∈ reports V, (mean q X - mean q Y) ^ 2 ≤ h ^ 2 *
denom q Y h}`. -/
def retain (V : Submodule ℝ (Mat n)) (h : ℝ) (Y : Mat n) :=
  {X | proc V X ∧ ∀ q ∈ reports V, (mean q X - mean q Y) ^ 2 ≤ h ^ 2 * denom q Y h}

/-- `Comparable` is given by `∀ q ∈ reports V, denom q X h ≤ 2 * denom q Y h ∧ denom q Y h ≤ 2 *
denom q X h`. -/
def Comparable (V : Submodule ℝ (Mat n)) (h : ℝ) (X Y : Mat n) : Prop :=
  ∀ q ∈ reports V, denom q X h ≤ 2 * denom q Y h ∧ denom q Y h ≤ 2 * denom q X h

theorem squared (hv : traceless V) (hq : q ∈ reports V) :
    ∃ q' ∈ reports V, (∀ X, mean q' X = square q X) ∧
      ∀ X, proc V X → square q' X ≤ square q X := by
  obtain ⟨Ω, _, H, f, hp, ht, hf, rfl⟩ := realized hq
  have hs (i) : |(f i)^2| ≤ 1 := by
    rw [abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
  refine ⟨_,bundle_mem hv hp ht hs,fun _ => ?_,fun X hx => ?_⟩
  · rw [bundle_mean,bundle_square]
  rw [bundle_square,bundle_square]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (rp_nonneg (hp i) hx.1)
  exact sq_le (sq_nonneg _) (le_trans (le_abs_self _) (hs i))

omit [Nonempty n] in
theorem start (hx : proc V X) (hy : proc V Y) : Comparable V 1 X Y := by
  intro q hq
  unfold denom
  have h₁ := square_bounds hq hx
  have h₂ := square_bounds hq hy
  constructor <;> linarith

lemma scale_ineq {u v r : ℝ} (hu : 0 ≤ u)
    (h : (u - v) ^ 2 ≤ (2 * r) ^ 2 / 64 * (u + (2 * r) ^ 2)) :
    u + r^2 ≤ 2*(v+r^2) ∧ v + r^2 ≤ 2*(u+r^2) := by
  have h₁ : (u-v)^2 ≤ ((u+r^2)/2)^2 := by
    nlinarith only [h, sq_nonneg u, mul_nonneg hu (sq_nonneg r)]
  have h₂ : |u-v| ≤ (u+r^2)/2 := by
    rw [← abs_of_nonneg (show 0 ≤ (u+r^2)/2 by positivity)]
    exact sq_le_sq.mp h₁
  constructor <;> linarith [(abs_le.mp h₂).1, (abs_le.mp h₂).2, sq_nonneg r]

theorem next (hv : traceless V) (hx : proc V X)
    (ha : Accurate V (2 * h) X Y) : Comparable V h X Y := by
  intro q hq
  obtain ⟨q',hq',he,hle⟩ := squared hv hq
  have hs := ha q' hq'
  rw [he,he,denom] at hs
  exact scale_ineq (square_bounds hq hx).1 (hs.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (hle X hx) _) (by positivity)))

theorem kept (hv : traceless V) (hx : proc V X) (ha : Accurate V h X Y) :
    X ∈ retain V h Y := by
  refine ⟨hx,fun q hq => ?_⟩
  obtain ⟨q',hq',he,hle⟩ := squared hv hq
  have hs := ha q' hq'
  rw [he,he,denom] at hs
  have hu := (square_bounds hq hx).1
  have h₁ : (square q X - square q Y)^2 ≤ ((square q X+h^2)/2)^2 := by
    nlinarith only [hs,mul_le_mul_of_nonneg_left (hle X hx) (sq_nonneg h),
      sq_nonneg (square q X), mul_nonneg hu (sq_nonneg h), sq_nonneg (h^2)]
  have h₂ : denom q X h ≤ 2 * denom q Y h := by
    have ha := sq_le_sq.mp h₁
    rw [abs_of_nonneg (show 0 ≤ (square q X+h^2)/2 by positivity)] at ha
    unfold denom
    linarith [le_abs_self (square q X-square q Y)]
  apply (ha q hq).trans
  have hpos : 0 ≤ denom q X h := by unfold denom; positivity
  nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg h), mul_nonneg (sq_nonneg h) hpos]

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
