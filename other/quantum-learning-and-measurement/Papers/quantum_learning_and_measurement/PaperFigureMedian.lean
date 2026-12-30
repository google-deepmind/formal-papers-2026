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

public import Papers.quantum_learning_and_measurement.PaperFigureRank
public import Papers.quantum_learning_and_measurement.PaperFigureValues

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rounding the mean of the two central order statistics in Figure 3a
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators

/-- `sample` in rounding the mean of the two central order statistics in Figure 3a. -/
def sample (l : List ℝ) (n : ℕ) (hn : n < l.length) :=
  (ranked l)[n]'(by rw [(ranked_perm l).length_eq]; exact hn)

lemma sample_test (l : List ℝ) {n : ℕ} (hn : n < l.length)
    {m : ℕ} (hm : m ≠ 0) :
    (m:ℝ)/10000 ≤ sample l n hn ↔ l.length - n ≤ above l m :=
  rank_fraction l n _ hm

lemma middle_values (l : List ℝ) (hn : l.length = 12870)
    (ha : above l 2815 = 6505) (hb : above l 2825 = 6215)
    {n : ℕ} (hlo : 6434 ≤ n) (hhi : n ≤ 6435) :
    2815/10000 ≤ sample l n (by omega) ∧ sample l n (by omega) < 2825/10000 := by
  have h₁ := sample_test l (n:=n) (by omega) (m:=2815) (by decide)
  have h₂ := sample_test l (n:=n) (by omega) (m:=2825) (by decide)
  simp only [Nat.cast_ofNat] at h₁ h₂
  exact ⟨h₁.mpr (by rw [hn,ha]; omega),lt_of_not_ge (mt h₂.mp (by rw [hn,hb]; omega))⟩

/-- `middleMean` in rounding the mean of the two central order statistics in Figure 3a. -/
def middleMean (l : List ℝ) (hn : l.length = 12870) :=
  (sample l 6434 (by omega) + sample l 6435 (by omega))/2

theorem rounded_median (l : List ℝ) (hn : l.length = 12870)
    (ha : above l 2815 = 6505) (hb : above l 2825 = 6215) :
    2815/10000 ≤ middleMean l hn ∧ middleMean l hn < 2825/10000 := by
  obtain ⟨a,b⟩ := middle_values l hn ha hb (n:=6434) (by decide) (by decide)
  obtain ⟨c,d⟩ := middle_values l hn ha hb (n:=6435) (by decide) (by decide)
  unfold middleMean
  constructor <;> linarith only [a,b,c,d]

theorem median_figure :
    2815/10000 ≤ middleMean plotValues length_plot ∧
    middleMean plotValues length_plot < 2825/10000 :=
  rounded_median plotValues length_plot plot_counts.1 plot_counts.2.1

end Phase.MemorySchedule.Timing.Figure

end

end Papers.quantum_learning_and_measurement
