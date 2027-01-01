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

public import Papers.quantum_learning_and_measurement.PaperFigureScale
public import Papers.quantum_learning_and_measurement.PaperFigurePatterns

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform integer bounds for the real 17-call precision of every schedule in Figure 3
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators

/-- `sweep` in uniform integer bounds for the real 17-call precision of every schedule in Figure
3. -/
def sweep (u : ℕ) : List ℕ → ℕ
  | [] => u
  | a::as => sweep (progress u a) as

lemma sweep_correct (l : List ℕ) {u e : ℕ} {x : ℝ}
    (hl : decode u ≤ x) (hu : x ≤ decode (u + e)) :
    decode (sweep u l) ≤ walk (1/4) x l ∧
    walk (1/4) x l ≤ decode (sweep u l + (e+l.length)) := by
  induction l generalizing x u e with
  | nil => exact ⟨hl,hu⟩
  | cons a l ih =>
    obtain ⟨h1,h2⟩ := next_segment (a:=a) hl hu
    rw [sweep,walk_cons,List.length_cons,show e+(l.length+1) = e+1+l.length by omega]
    exact ih h1 h2

/-- `scaled` is given by `((u:ℝ)/(17*mesh))^2`. -/
def scaled (u : ℕ) := ((u:ℝ)/(17*mesh))^2

lemma scaled_id (u : ℕ) : scaled u = (decode u / 17)^2 := by
  unfold scaled decode
  ring

lemma ratio_16 : ratio 16 1 = 1/4 := by
  rw [ratio,Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
  norm_num

theorem fraction_bounds {l : List ℕ} (hl : l ∈ runs 8 8) :
    scaled (sweep 0 l) ≤ fraction 16 (cuts 16 1 l) ∧
    fraction 16 (cuts 16 1 l) ≤ scaled (sweep 0 l + 9) := by
  have hz : decode 0 = 0 := by simp [decode]
  obtain ⟨h1,h2⟩ := sweep_correct l (e:=0) hz.le hz.ge
  have h := (runs_mem _ _ _).mp hl
  rw [zero_add,h.1] at h2
  have hc : (calls l:ℝ) = 17 := by rw [calls_of_runs hl]; norm_num
  rw [fraction_map (by decide) (by decide) (runs_nonempty hl),ratio_16,hc,scaled_id,scaled_id]
  constructor
  · exact pow_le_pow_left₀ (div_nonneg (decode_nonneg _) (by norm_num))
      (div_le_div_of_nonneg_right h1 (by norm_num)) _
  exact pow_le_pow_left₀ (div_nonneg ((decode_nonneg _).trans h1) (by norm_num))
    (div_le_div_of_nonneg_right h2 (by norm_num)) _

end Phase.MemorySchedule.Timing.Figure

end

end Papers.quantum_learning_and_measurement
