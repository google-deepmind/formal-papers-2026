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

public import Papers.quantum_learning_and_measurement.StopBridgeFirstLimit
public import Papers.quantum_learning_and_measurement.StopBridgePlacement

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! Rank four, half of the cuts full, all others of width one. -/

open Phase.MemorySchedule Phase.MemorySchedule.Timing Filter Topology

noncomputable section
namespace QuantumLearning.PaperWitness.Placement

/-- `early` is given by `List.replicate (n+1) 4 ++ List.replicate n 1`. -/
def early (n : ℕ) := List.replicate (n+1) 4 ++ List.replicate n 1
/-- `runs` is given by `List.replicate (n+1) 1`. -/
def runs (n : ℕ) := List.replicate (n+1) 1

theorem optimum :
    IsGreatest {z : ℝ | ∃ ks : List ℕ, ks.Perm (early 3) ∧ precision 4 ks = z}
      (precision 4 (early 3)) :=
  placement (show 0 < (4:ℕ) by decide) (show 1 ≤ (4:ℕ) by decide) 4 3

theorem alternating_limit :
    Tendsto (fun n => fraction 4 (early n) / fraction 4 (cuts 4 1 (runs n)))
      atTop (𝓝 (9/4)) := by
  have root : Real.sqrt ((4:ℕ):ℝ) = 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have h := half_limit (G := fun n => n+1) (S := id) (L := runs) (B := 1)
    (show 0 < (4:ℕ) by decide)
    (tendsto_atTop_mono (fun n => show n ≤ n+1+id n+1 by simp only [id]; omega) tendsto_id)
    (by
      refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => ?_)
      simp only [id]
      push_cast
      field_simp
      ring)
    (by
      apply tendsto_atTop_mono _ tendsto_id
      intro n
      simp only [id,calls,runs,List.length_replicate]
      omega)
    (by
      filter_upwards with n j hj
      exact (List.eq_of_mem_replicate hj).le)
  rw [root,show (1+(2:ℝ))^2/4 = 9/4 by norm_num] at h
  exact h


end QuantumLearning.PaperWitness.Placement
end

end Papers.quantum_learning_and_measurement
