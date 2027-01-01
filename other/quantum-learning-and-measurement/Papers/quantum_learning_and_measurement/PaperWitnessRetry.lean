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

public import Papers.quantum_learning_and_measurement.PaperWitnessRotations
public import Papers.quantum_learning_and_measurement.EventCompare

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! S12. The substitute rotation depends on the call number, and the circuit
receives no fault reports. The ratio of pass probabilities has a positive denominator. -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry

/-- A fault replaces the first rotation by gate 0 and subsequent rotations by gate 1. -/
def exampleChannels : FailedCalls where
  ch i := PaperWitness.Rotations.replacement (if i = 0 then 0 else 1)
  channel i := PaperWitness.Rotations.replacement_valid (if i = 0 then 0 else 1)

/-- The product tester and the sequential circuit use the same first two fault channels. -/
theorem example_million :
    0 < noise ∧ noise < 1 ∧
    (admissibleOn single (built effect : Panel (10000 * 100)) ∧
      1 - pass (pair exampleChannels) (built effect : Panel (10000 * 100)) 100 < (2:ℝ)/10^62) ∧
    (∀ q : ℕ, ∀ p : Pooled.Law 1000000, Pooled.Run q p → q ≤ 2000000 →
      Pooled.within p 100 < 1/12000) ∧
    Circuit.fits emptyHold (readList admissible242 1000000 10000) 2010000 ∧
    (∀ z, 49999/50000 < passAt (model exampleChannels 1000000) z admissible242 100 10000) ∧
    ∃ p : Pooled.Law 1000000, Pooled.Run 2010000 p ∧
      implements (model exampleChannels 1000000) (readList admissible242 1000000 10000) p ∧
      49999/50000 < Pooled.within p 100 :=
  ⟨by norm_num [noise], by norm_num [noise], matched_million exampleChannels 1000000 rfl⟩

/-- Even the larger class at the smaller budget has a positive, bounded optimum. -/
theorem example_ratio :
    let F := model exampleChannels 1000000
    let low := bestPass (Pooled.Run (n := 1000000)) 2000000 100
    0 < low ∧ low < 1/10000 ∧
      49999/50000 < bestPass (programClass F) 2010000 100 ∧
      12333 < bestPass (programClass F) 2010000 100 / low ∧
      ∀ z, 12333 < passAt F z admissible242 100 10000 / low := by
  intro F low
  obtain ⟨hpos, hlo, hhi, hratio, _⟩ := flag_comparison F rfl
  exact ⟨hpos, hlo, hhi, hratio, (fixed_program_ratio F rfl).2.2⟩

/-- With this same fault mechanism, the second choice of measurement works at every length. -/
theorem example_limit :
    (∀ n, ∀ z, 1 - passAt (model exampleChannels n) z admissible186 (n/10000) (extra n) ≤
      risk n) ∧
    ∀ z : ∀ n, Answers n,
      Filter.Tendsto (fun n => passAt (model exampleChannels n) (z n) admissible186
        (n/10000) (extra n)) Filter.atTop (nhds 1) :=
  ⟨fun n => every_length (model exampleChannels n), limit_one (model exampleChannels)⟩

/-- The same substitution rule supplies both experiments. The comparison
also holds when the two optimizations range over different classes. -/
theorem example_comparison :
    let F := model exampleChannels 1000000
    let A := Pooled.Run (n := 1000000)
    let B := programClass F
    Tests F A ∧ Tests F B ∧
      0 < bestPass A 2000000 100 ∧ bestPass A 2000000 100 < 1/10000 ∧
      98664/100000 < bestPass A 2010000 100 - bestPass A 2001000 100 ∧
      49999/50000 < bestPass B 2010000 100 ∧
      12333 < bestPass B 2010000 100 / bestPass A 2000000 100 := by
  intro F A B
  have ha : Tests F A := pooled_tests F
  have hb : Tests F B := program_class_tests F
  obtain ⟨hp,hl,_,_,_,hd,_⟩ := Tests.million ha rfl
  obtain ⟨_,hu,hr,_⟩ := best_pass_comparison F rfl ha hb
  exact ⟨ha,hb,hp,hl,hd,hu,hr⟩

/-- One implemented circuit nearly attains the larger optimum and beats
every competitor with at most 2,001,000 calls by more than 0.98664. -/
theorem example_interval :
    let F := model exampleChannels 1000000
    ∃ r : Pooled.Law 1000000, Pooled.Run 2010000 r ∧
      implements F (readList admissible242 1000000 10000) r ∧
      49999/50000 < Pooled.within r 100 ∧
      (∀ q p, Pooled.Run (n := 1000000) q p → q ≤ 2010000 →
        Pooled.within p 100 - Pooled.within r 100 < 1/50000) ∧
      ∀ q p, Pooled.Run (n := 1000000) q p → q ≤ 2001000 →
        98664/100000 < Pooled.within r 100 - Pooled.within p 100 :=
  sequential_interval (model exampleChannels 1000000) rfl

end QuantumLearning.GateTetra.Retry
end

end Papers.quantum_learning_and_measurement
