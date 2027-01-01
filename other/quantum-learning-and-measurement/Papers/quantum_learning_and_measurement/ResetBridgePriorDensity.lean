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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorCut

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}

open Real

/-- `amp` is given by `root h x * cut s q h x`. -/
def amp (s : Split D d) (q : Coordinates d κ) (h : ℝ) (x : κ → ℝ) :=
  root h x * cut s q h x

/-- `Z` is given by `∫ x in box κ h, amp s q h x ^ 2`. -/
def Z (s : Split D d) (q : Coordinates d κ) (h : ℝ) :=
  ∫ x in box κ h, amp s q h x ^ 2

/-- `density` is given by `amp s q h x ^ 2 / Z s q h`. -/
def density (s : Split D d) (q : Coordinates d κ) (h : ℝ) (x : κ → ℝ) :=
  amp s q h x ^ 2 / Z s q h

theorem amp_cont (s : Split D d) (q : Coordinates d κ) (h : ℝ) : Continuous (amp s q h) :=
  (root_cont _).mul (cut_cont _ _ _)

theorem amp_integrable (s : Split D d) (q : Coordinates d κ) (h : ℝ) :
    IntegrableOn (fun x => amp s q h x ^ 2) (box κ h) :=
  ((amp_cont _ _ _).pow 2).continuousOn.integrableOn_Icc

theorem Z_upper (s : Split D d) (q : Coordinates d κ) (hh : 0 < h) :
    Z s q h ≤ 1 := by
  rw [← root_sq (κ := κ) hh]
  refine setIntegral_mono_on (amp_integrable _ _ _)
    (((root_cont h).pow 2).continuousOn.integrableOn_Icc) measurableSet_Icc ?_
  intro x _
  rw [amp,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff₀
    (cut_nonneg s q h x)).mpr (cut_le _ _ _ _))

variable [Nonempty D]
theorem Z_lower (hs : s.DoublesTrace) (q : Coordinates d κ) (hh : 0 < h) :
    99/100 ≤ Z s q h := by
  have hi : IntegrableOn (fun x : κ → ℝ => root h x ^ 2) (box κ h) :=
    ((root_cont h).pow 2).continuousOn.integrableOn_Icc
  have he := hi.indicator (outside_measurable s q h)
  have hc := setIntegral_mono_on hi ((amp_integrable s q h).add he) measurableSet_Icc
    (by
      intro x _
      rw [Pi.add_apply]
      by_cases hx : x ∈ outside s q h
      · rw [indicator_of_mem hx]
        exact le_add_of_nonneg_left (sq_nonneg _)
      · rw [indicator_of_notMem hx,amp,cut_one hh hx, mul_one,add_zero])
  simp only [Pi.add_apply] at hc
  rw [integral_add (amp_integrable _ _ _) he,root_sq hh] at hc
  unfold Z
  linarith only [hc,concentration hh hs q]

theorem Z_pos (hs : s.DoublesTrace) (q : Coordinates d κ) (hh : 0 < h) :
    0 < Z s q h := lt_of_lt_of_le (by norm_num) (Z_lower hs q hh)

theorem density_one (hs : s.DoublesTrace) (q : Coordinates d κ) (hh : 0 < h) :
    (∫ x in box κ h, density s q h x) = 1 := by
  unfold density
  rw [integral_div]
  exact div_self (Z_pos hs q hh).ne'

theorem support (hs : s.DoublesTrace) (hh : 0 < h)
    (hr : 2 * radius (Fintype.card D) h ≤ 1 / 2) {x : κ → ℝ}
    (hx : amp s q h x ≠ 0) : Admissible (coord q x) := by
  refine ⟨coord_self q x, ?_⟩
  rw [← perturb_norm hs]
  exact (cut_support hh (right_ne_zero_of_mul hx)).trans hr

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
