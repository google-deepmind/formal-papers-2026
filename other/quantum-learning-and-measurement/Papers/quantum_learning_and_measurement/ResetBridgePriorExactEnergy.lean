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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorSmooth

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
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

open Real

/-- `gradientEnergy` is given by `4 * ∑ i, part f x i ^ 2`. -/
def gradientEnergy (f : (κ → ℝ) → ℝ) (x : κ → ℝ) := 4 * ∑ i, part f x i ^ 2

theorem root_part (h : ℝ) (x : κ → ℝ) (i : κ) :
    part (root h) x i = partialWave h x i := by
  have he := (has_part (root_smooth h x) i).unique (root_axis_deriv h x i (x i))
  rwa [Function.update_eq_self] at he

theorem sqrt_part (hh : 0 < h) (hx : box κ h ∈ 𝓝 x)
    (hc : DifferentiableAt ℝ (cut s q h) x) (i : κ) :
    part (fun u => √(density s q h u)) x i = grad s q h x i / √(Z s q h) := by
  have hd : DifferentiableAt ℝ (amp s q h) x := (root_smooth h x).mul hc
  have hy : DifferentiableAt ℝ (fun u => amp s q h u / √(Z s q h)) x := by
    simp only [div_eq_mul_inv]
    exact hd.mul_const _
  have hm := has_part hy i
  have he := hm.unique ((has_part hd i).div_const (√(Z s q h)))
  rw [amp_part hc] at he
  rw [part,(sqrt_near s q hh hx).fderiv_eq]
  exact he

theorem exact_product_information (hh : 0 < h) :
    (∫ x in box κ h, gradientEnergy (root h) x) = Fintype.card κ * π^2 / h^2 := by
  simp only [gradientEnergy,root_part]
  exact product_energy hh

variable [Nonempty D]
theorem exact_information (hs : s.DoublesTrace) (q : Coordinates d κ) (hh : 0 < h) :
    (∫ x in box κ h, gradientEnergy (fun u => √(density s q h u)) x) ≤
      41 * Fintype.card κ / h ^ 2 := by
  refine Eq.trans_le (integral_congr_ae ?_) (normalized_energy hs hh q)
  filter_upwards [ae_interior κ h,ae_restrict_of_ae (ae_cut s q h)] with x hx hc
  simp only [gradientEnergy,sqrt_part hh hx hc,div_pow,sq_sqrt (Z_pos hs q hh).le,
    ← Finset.sum_div,energy,mul_div_assoc]

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
