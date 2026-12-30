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

public import Papers.quantum_learning_and_measurement.StopBridgeArcLog

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}


namespace Arc
variable {u v s α k : ℝ}

theorem nearest (hab : a ≤ b) (z : ℂ) :
    ∃ u ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ‖circle u - z‖ ≤ ‖circle t - z‖ :=
  isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab)
    ((circle_continuous.sub continuous_const).norm.continuousOn)

theorem root_product (hp : |t - u| ≤ π) (hm : ‖circle u - z‖ ≤ ‖circle t - z‖) :
    ‖1-z‖ * |t-u| ≤ 3 * π * ‖circle t - z‖ := by
  have he : |t-u| ≤ π * ‖circle t - z‖ := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (circle t) z (circle u)
    rw [norm_sub_rev z] at hh
    have h := distance hp
    rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at h
    have h' := mul_le_mul_of_nonneg_right (hh.trans
      (show _ ≤ 2 * ‖circle t - z‖ by linarith only [hm])) pi_pos.le
    linarith only [h,h']
  have hh := norm_sub_le_norm_sub_add_norm_sub 1 (circle t) z
  have hr := norm_sub_le (1:ℂ) (circle t)
  rw [norm_one,circle_norm] at hr
  have hd := mul_le_mul_of_nonneg_right (show ‖1-z‖ ≤ 2 + ‖circle t - z‖ by
    linarith only [hh,hr]) (abs_nonneg (t-u))
  linarith only [hd,he,mul_le_mul_of_nonneg_right hp (norm_nonneg (circle t-z))]

theorem root_log (hp : |t - u| ≤ π) (hm : ‖circle u - z‖ ≤ ‖circle t - z‖)
    (hz : 1 - z ≠ 0) (ht : t ≠ u) :
    log ‖1-z‖ + log (t-u) ≤ log (3*π) + log ‖circle t - z‖ := by
  have h := root_product hp hm
  have h1 := norm_pos_iff.mpr hz
  have h2 := abs_pos.mpr (sub_ne_zero.mpr ht)
  have h3 : 0 < ‖circle t - z‖ :=
    pos_of_mul_pos_right ((mul_pos h1 h2).trans_le h) (by positivity)
  have hl := log_le_log (mul_pos h1 h2) h
  rwa [log_mul h1.ne' h2.ne',log_abs,log_mul (by positivity) h3.ne'] at hl

theorem root_ae (hab : a ≤ b) (hp : b - a ≤ π) (hz : 1 - z ≠ 0) :
    ∃ u ∈ Set.Icc a b, ∀ᵐ t ∂volume.restrict (Set.Ioc a b),
      log ‖1-z‖ + log (t-u) ≤ log (3*π) + log ‖circle t - z‖ := by
  obtain ⟨u,hu,hm⟩ := nearest hab z
  refine ⟨u,hu,?_⟩
  have hn : ∀ᵐ t ∂volume, t ≠ u := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_of_ae hn,ae_restrict_mem measurableSet_Ioc] with t ht h
  have h' : t ∈ Set.Icc a b := ⟨h.1.le,h.2⟩
  exact root_log (abs_sub_le_iff.mpr (by constructor <;> linarith [hu.1,hu.2,h'.1,h'.2]))
    (hm t h') hz ht

end Arc
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
