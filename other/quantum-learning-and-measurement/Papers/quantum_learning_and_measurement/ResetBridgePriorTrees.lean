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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorLoss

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

variable [Nonempty D]

theorem integrated_young (hs : s.DoublesTrace) (hh : 0 < h)
    (hr : 2 * radius (Fintype.card D) h ≤ 1 / 2) (hp : Regular q p L)
    (t : Ω → κ → ℝ) (c : ℝ) :
    2*c * Fintype.card κ ≤ bayes s q h p t + c^2 * (41 * Fintype.card κ / h^2 + L) := by
  have he := (energy_integrable hs hh q).const_mul (4:ℝ)
  have hz := (amp_integrable s q h).mul_const L
  have hy := (he.add hz).const_mul (c^2)
  have hu := weighted_integrable s h hp t
  have ha := integral_mono ((score_integrable hs hh hp t).const_mul (2*c))
    (hu.add hy) (fun x => young_at hs hh hr hp t x c)
  simp only [Pi.add_apply] at ha hy
  rw [integral_const_mul, joint_identity hs hh hr hp,
    integral_add hu hy, integral_const_mul,integral_add he hz,
    integral_const_mul, integral_mul_const] at ha
  have hv := normalized_energy hs hh q
  rw [integral_div,integral_const_mul] at hv
  rw [bayes_eq]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hv le_rfl)
    (sq_nonneg c)))
  have hn := Z_pos hs q hh
  change _ ≤ _ + _ * (_ + Z s q h * L) at ha
  field_simp
  linarith only [ha]

theorem van_trees [Nonempty κ] (hs : s.DoublesTrace) (hh : 0 < h)
    (hr : 2 * radius (Fintype.card D) h ≤ 1 / 2) (hp : Regular q p L)
    (hL : 0 ≤ L) (t : Ω → κ → ℝ) :
    (Fintype.card κ : ℝ)^2 / (41 * Fintype.card κ / h^2 + L) ≤ bayes s q h p t := by
  let E := 41 * Fintype.card κ / h^2 + L
  have he : 0 < E := by unfold E; positivity
  have hy := integrated_young hs hh hr hp t (Fintype.card κ / E)
  change _ ≤ _ + _ * E at hy
  change _ / E ≤ _
  field_simp at hy ⊢
  linarith only [hy]

theorem small_information [Nonempty κ] (hs : s.DoublesTrace) (hh : 0 < h)
    (hr : 2 * radius (Fintype.card D) h ≤ 1 / 2) (hp : Regular q p L)
    (hL : 0 ≤ L) (hL' : L ≤ Fintype.card κ / h ^ 2) (t : Ω → κ → ℝ) :
    Fintype.card κ * h^2 / 42 ≤ bayes s q h p t := by
  refine le_trans ?_ (van_trees hs hh hr hp hL t)
  apply le_trans _ (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (add_le_add le_rfl hL'))
  have hn : 0 < (Fintype.card κ : ℝ) := by positivity
  field_simp
  linarith

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
