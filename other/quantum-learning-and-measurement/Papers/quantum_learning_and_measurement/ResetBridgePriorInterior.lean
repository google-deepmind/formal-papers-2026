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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorFinite
public import Mathlib.Analysis.Calculus.Rademacher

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

theorem wave_nonneg (hh : 0 < h) {u : ℝ} (hu : |u| ≤ h) : 0 ≤ wave h u := by
  apply div_nonneg _ (sqrt_nonneg _)
  apply cos_nonneg_of_mem_Icc
  apply abs_le.mp
  rw [abs_mul,abs_of_pos (by positivity : 0 < π/(2*h))]
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ π/(2*h))).trans_eq (by field_simp)

theorem amp_nonneg (s : Split D d) (q : Coordinates d κ) (hh : 0 < h) (hx : x ∈ box κ h) :
    0 ≤ amp s q h x :=
  mul_nonneg (Finset.prod_nonneg fun i _ => wave_nonneg hh (mem_box.mp hx i)) (cut_nonneg _ _ _ _)

omit [DecidableEq κ] in
theorem ae_interior (κ : Type) [Fintype κ] (h : ℝ) :
    ∀ᵐ x ∂volume.restrict (box κ h), box κ h ∈ 𝓝 x := by
  let S : Set (κ → ℝ) := Set.univ.pi (fun _ => Set.Ioo (-h) h)
  have ho : IsOpen S := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have he : S =ᵐ[volume] box κ h := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  have hi : S ⊆ box κ h := fun x hx =>
    mem_box.mpr fun i => abs_le.mpr (Ioo_subset_Icc_self (hx i (Set.mem_univ _)))
  rw [Measure.restrict_congr_set he.symm]
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  exact Filter.mem_of_superset (ho.mem_nhds hx) hi

theorem sqrt_near (s : Split D d) (q : Coordinates d κ) (hh : 0 < h)
    (hx : box κ h ∈ 𝓝 x) :
    (fun u => √(density s q h u)) =ᶠ[𝓝 x] (fun u => amp s q h u / √(Z s q h)) := by
  filter_upwards [hx] with u hu
  rw [density,sqrt_div (sq_nonneg _),sqrt_sq (amp_nonneg s q hh hu)]

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
