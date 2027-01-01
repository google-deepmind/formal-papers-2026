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

public import Papers.quantum_learning_and_measurement.KerrFiveClocks
public import Papers.quantum_learning_and_measurement.DustUniformHistory

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A conditional horizon record from two explicit Kerr outcomes
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Tidal QuantumLearning.Tidal.Flow QuantumLearning.Tidal.Flow.Timing

/-- Intersection of a given radial history with the horizon on the tested interval. -/
def hits (f : ℝ → ℝ) (τ : ℝ) := ∃ t ∈ Icc 0 τ, f t = horizon spin

lemma return_misses {l : ℝ} (h : Returns l) :
    ¬ hits (pathAt l) (clock l (extent l)) := by
  rintro ⟨t,ht,he⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,g⟩ := h
  exact (g t ht).2.2.ne he.symm

lemma infall_hits {u : Momentum} (h : Plunges u) :
    hits (plungeR u) (interiorTime u) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a,b,c,_⟩ := h
  exact ⟨proper u atH,⟨a.le,b.le⟩,c⟩

/-- This rule specifies which of the two Kerr experiments is run.
It is an additional physical assumption to impose it on an ensemble. -/
def crossed (C : Set ℂ) (b : ℝ) : Set ℂ :=
  {z | (z ∈ C ∧ hits (plungeR (daughter b)) (interiorTime (daughter b)) ∧
                 hits (plungeR (daughter (-b))) (interiorTime (daughter (-b)))) ∨
       (z ∉ C ∧ hits (pathAt 6) (clock 6 (extent 6)) ∧
                 hits (pathAt (-6)) (clock (-6) (extent (-6))))}

theorem crossing_record (C : Set ℂ) {b : ℝ} (h : smallKick b) :
    crossed C b = C := by
  obtain ⟨a,_,_,_,_,_,d,e,_⟩ := two_outcomes h (show (0:ℝ)<1 by norm_num)
  ext z
  simp only [crossed,mem_ofPred_eq,infall_hits d,infall_hits e,return_misses a,
    and_true,and_false,false_and,or_false]

theorem timed_record (C : Set ℂ) :
    crossed C beta = C ∧ TimedCrossing (daughter beta) ∧ TimedCrossing (daughter (-beta)) := by
  obtain ⟨_,_,_,f,g,_⟩ := reported_days
  exact ⟨crossing_record C (speed_interval (by norm_num [beta])),f,g⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
