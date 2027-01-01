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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionActual
public import Papers.quantum_learning_and_measurement.DustFieldGridMotion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sampling the very same interpolation used by the two free particles
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

open QuantumLearning.Receiver.Grain

theorem panel_point {ps : List Panel} (h : Joined ps) (i : Fin ps.length)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    wave ps ((i.val:ℝ)+u) = arc (ps.get i) u := by
  induction ps with
  | nil => exact Fin.elim0 i
  | cons p ps ih =>
    obtain ⟨j,hj⟩ := i
    cases j with
    | zero =>
      change wave (p::ps) (((0:ℕ):ℝ)+u) = arc p u
      rw [Nat.cast_zero,zero_add,wave,ite_eq_left hu.2]
    | succ j =>
      have hl : j < ps.length := Nat.lt_of_succ_lt_succ hj
      have hn : ps ≠ [] := by intro he; simp [he] at hl
      change wave (p::ps) ((↑(j+1:ℕ):ℝ)+u) = arc (ps.get ⟨j,hl⟩) u
      rw [Nat.cast_add_one,add_comm (j:ℝ) 1,add_assoc,wave_tail h hn
        (add_nonneg (Nat.cast_nonneg _) hu.1)]
      exact ih (List.IsChain.tail h) ⟨j,hl⟩

theorem stored_coord (p : Point) : pair p = coord p := by
  apply Complex.ext <;> simp [pair,coord]

theorem three_values (p : Panel) (i : Fin 3) : arc p ((i.val:ℝ)/2) = value p i := by
  have hv := arc_values p
  fin_cases i <;> norm_num [value,hv.1,hv.2.1,hv.2.2,stored_coord]

/-- `epoch` is given by `tick*((i.1.val:ℝ)+(i.2.val:ℝ)/2)`. -/
def epoch (i : Index) := tick*((i.1.val:ℝ)+(i.2.val:ℝ)/2)

theorem in_exposure (i : Index) : epoch i ∈ Icc (0:ℝ) finish := by
  have hi : i.1.val < 200 := i.1.isLt.trans_eq template_size
  have hj : i.2.val < 3 := i.2.isLt
  unfold epoch tick finish
  constructor
  · positivity
  have h1 : (i.1.val:ℝ) ≤ 199 := by exact_mod_cast (show i.1.val ≤ 199 by omega)
  have h2 : (i.2.val:ℝ) ≤ 2 := by exact_mod_cast (show i.2.val ≤ 2 by omega)
  linarith only [h1,h2]

theorem sampled_value (i : Index) : sampled i = Grain.earth (epoch i) := by
  have hu : (i.2.val:ℝ)/2 ∈ Icc (0:ℝ) 1 := by
    have h : (i.2.val:ℝ) ≤ 2 := by exact_mod_cast (show i.2.val ≤ 2 by omega)
    exact ⟨by positivity,by linarith⟩
  rw [Grain.earth,epoch,mul_div_cancel_left₀ _ (show tick ≠ 0 by norm_num [tick]),
    panel_point connected_samples _ hu,three_values]
  rfl

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
