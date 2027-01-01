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

public import Papers.quantum_learning_and_measurement.PhaseCompact
public import Papers.quantum_learning_and_measurement.PhaseTensor
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The phase score and the complex disk certificate

The two endpoint traces are kept explicit to match the scalar dilution
formula. Both candidates and all feasible cross blocks are actual matrices.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace Phase

variable {n : Type*} [Fintype n] {M : ℕ}
variable {X₀ X₁ Z : Mat n} {κ : ℝ} {w : ℂ}

/-- The coherence loss term plus the fixed charge. -/
def charge (M : ℕ) (X₀ X₁ Z : Mat n) : ℝ :=
  11 / 32 + M * (1 - (((X₀ * Z).trace + (X₁ * Z).trace) / 2).re)

/-- Absolute contrast divided by the coherence charge. -/
def score (M : ℕ) (X₀ X₁ Z : Mat n) : ℝ :=
  M * ‖(X₁ * Z).trace - (X₀ * Z).trace‖ / charge M X₀ X₁ Z

/-- Centered complex affine perturbation at scale `κ`. -/
def line (X₀ X₁ : Mat n) (κ : ℝ) (w : ℂ) : Mat n :=
  (1 / 2 - w / (κ : ℂ)) • X₀ + (1 / 2 + w / (κ : ℂ)) • X₁

omit [Fintype n] in
lemma line_left (hκ : 0 < κ) :
    line X₀ X₁ κ (-((κ : ℂ) / 2)) = X₀ := by
  have hk := Complex.ofReal_ne_zero.mpr hκ.ne'
  have he : -((κ : ℂ) / 2) / κ = -(1/2 : ℂ) := by field_simp
  norm_num [line, he]

omit [Fintype n] in
lemma line_right (hκ : 0 < κ) :
    line X₀ X₁ κ ((κ : ℂ) / 2) = X₁ := by
  have hk := Complex.ofReal_ne_zero.mpr hκ.ne'
  have he : ((κ : ℂ) / 2) / κ = (1/2 : ℂ) := by field_simp
  norm_num [line, he]

lemma trace_line (X₀ X₁ Z : Mat n) (κ : ℝ) (w : ℂ) :
    (line X₀ X₁ κ w * Z).trace =
      ((X₀ * Z).trace + (X₁ * Z).trace) / 2 +
        w / κ * ((X₁ * Z).trace - (X₀ * Z).trace) := by
  simp only [line, add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
  ring

lemma continuous_charge (M : ℕ) (X₀ X₁ : Mat n) :
    Continuous (charge M X₀ X₁) :=
  continuous_const.add (continuous_const.mul (continuous_const.sub
    (Complex.continuous_re.comp (((continuous_trace_mul X₀).add
      (continuous_trace_mul X₁)).div_const 2))))

variable [DecidableEq n] {V : Submodule ℝ (Mat n)}

/-- A maximum over the single-copy PSD block program. -/
def kappa (V : Submodule ℝ (Mat n)) (M : ℕ) (X₀ X₁ : Mat n) : ℝ :=
  sSup (score M X₀ X₁ '' {Z | cross V Z})

lemma charge_pos (M : ℕ) (h₀ : proc V X₀) (h₁ : proc V X₁) (hz : cross V Z) :
    0 < charge M X₀ X₁ Z := by
  have hm : (((X₀ * Z).trace + (X₁ * Z).trace) / 2).re ≤ 1 := by
    apply le_trans (Complex.re_le_norm _)
    rw [norm_div, Complex.norm_ofNat]
    linarith only [hz.disk h₀, hz.disk h₁, norm_add_le (X₀ * Z).trace (X₁ * Z).trace]
  exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hm))

lemma score_nonneg (M : ℕ) (h₀ : proc V X₀) (h₁ : proc V X₁) (hz : cross V Z) :
    0 ≤ score M X₀ X₁ Z :=
  div_nonneg (by positivity) (charge_pos M h₀ h₁ hz).le

lemma score_continuous (M : ℕ) (h₀ : proc V X₀) (h₁ : proc V X₁) :
    ContinuousOn (score M X₀ X₁) {Z | cross V Z} :=
  (continuous_const.mul ((continuous_trace_mul X₁).sub
    (continuous_trace_mul X₀)).norm).continuousOn.div₀
    (continuous_charge M X₀ X₁).continuousOn (fun _ hz => (charge_pos M h₀ h₁ hz).ne')

lemma line_support (hm : 1 ≤ M) (h₀ : proc V X₀) (h₁ : proc V X₁)
    (hκ : 0 < κ) (hw : ‖w‖ ≤ 1) (hz : cross V Z) (hs : score M X₀ X₁ Z ≤ κ) :
    rp (line X₀ X₁ κ w) Z ≤ 1 + (11 / 32 : ℝ) / M := by
  let v := ((X₀ * Z).trace + (X₁ * Z).trace) / 2
  let x := (X₁ * Z).trace - (X₀ * Z).trace
  have hm' : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M from hm)
  have hs' := (div_le_iff₀ (charge_pos M h₀ h₁ hz)).mp hs
  change (M : ℝ) * ‖x‖ ≤ κ * (11/32 + M * (1 - v.re)) at hs'
  have hx : ‖x‖ ≤ (1 + (11 / 32 : ℝ) / M - v.re) * κ := by
    apply le_of_mul_le_mul_left _ hm'
    exact hs'.trans_eq (by field_simp; ring)
  have hpert : (w / κ * x).re ≤ ‖x‖ / κ := by
    apply le_trans (Complex.re_le_norm _)
    rw [norm_mul, norm_div, Complex.norm_of_nonneg hκ.le, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hw) hκ.le
  rw [rp, trace_line, Complex.add_re]
  change v.re + (w / κ * x).re ≤ _
  linarith only [hpert, (div_le_iff₀ hκ).mpr hx]

/-- Both outcomes obey the disk inequality, uniformly over the joint experiment. -/
theorem disk_certificate [Nonempty n] {H K : Mat (Fin M → n)}
    (hv : traceless V) (hm : 1 ≤ M) (h₀ : proc V X₀) (h₁ : proc V X₁)
    (hκ : 0 < κ) (hs : ∀ Z, cross V Z → score M X₀ X₁ Z ≤ κ)
    (ht : joint V H K) (hw : ‖w‖ ≤ 1) :
    ‖(H * copies M (line X₀ X₁ κ w)).trace‖ +
    ‖(K * copies M (line X₀ X₁ κ w)).trace‖ ≤ (1 + (11 / 32 : ℝ) / M) ^ M :=
  tensor_bound hv (fun Z hz => line_support hm h₀ h₁ hκ hw hz (hs Z hz)) ht

variable [Nonempty n]

theorem kappa_greatest (M : ℕ) (hv : traceless V) (h₀ : proc V X₀) (h₁ : proc V X₁) :
    IsGreatest (score M X₀ X₁ '' {Z | cross V Z}) (kappa V M X₀ X₁) :=
  cross_attains hv (score_continuous M h₀ h₁)

theorem kappa_attained (M : ℕ) (hv : traceless V) (h₀ : proc V X₀) (h₁ : proc V X₁) :
    ∃ Z, cross V Z ∧ score M X₀ X₁ Z = kappa V M X₀ X₁ :=
  (kappa_greatest M hv h₀ h₁).1

lemma score_le_kappa (M : ℕ) (hv : traceless V) (h₀ : proc V X₀) (h₁ : proc V X₁)
    (hz : cross V Z) : score M X₀ X₁ Z ≤ kappa V M X₀ X₁ :=
  (kappa_greatest M hv h₀ h₁).2 ⟨Z,hz,rfl⟩

lemma kappa_nonneg (M : ℕ) (hv : traceless V) (h₀ : proc V X₀) (h₁ : proc V X₁) :
    0 ≤ kappa V M X₀ X₁ := by
  obtain ⟨Z,hz,he⟩ := kappa_attained M hv h₀ h₁
  exact (score_nonneg M h₀ h₁ hz).trans_eq he


end Phase
end

end Papers.quantum_learning_and_measurement
