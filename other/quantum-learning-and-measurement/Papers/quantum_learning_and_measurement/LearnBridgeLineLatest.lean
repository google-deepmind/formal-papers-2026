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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineTimeSplit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The last insertion has a measurable time and a Volterra density
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

namespace Lines
namespace Expansion

open Wick
variable {ι Y : Type} [MeasurableSpace Y] {i : ι} {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {c d : ℝ → ℝ} {k r : ℕ} {l : List (Stamp ι)}

/-- `endAct` is given by `act i c t (layer i c t f k)`. -/
def endAct (i : ι) (c : ℝ → ℝ) (f : List (Stamp ι) → ℂ) (k : ℕ) (t : ℝ) :=
  act i c t (layer i c t f k)

theorem end_regular (i : ι) (hc : Envelope c a) (h : Tested f B)
    {u : Y → ℝ} (hu : Measurable u) (k : ℕ) :
    RegularOn (fun y => endAct i c f k (u y)) :=
  act_regular i hc hu (layer_regular i hc h.regular k hu)

theorem end_bound (i : ι) (hc : Envelope c a) (h : Tested f B)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    Tested (endAct i c f k t) ((2*a)^(k+1)*B) := by
  rw [pow_succ',mul_assoc]
  exact act_test i hc (layer_test i hc h ht _) _

theorem subset_unit (hq : q ≤ 1) (ht : t ∈ Set.Ico (0 : ℝ) q) :
    t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le.trans hq⟩

theorem end_int (i : ι) (hc : Envelope c a) (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι)) :
    IntegrableOn (fun t => endAct i c f k t l) (Set.Ico 0 q) := by
  have he := end_regular i hc h measurable_id k (l.map Timer.fixed)
  simp_rw [read_fixed] at he
  exact (integrableOn_const (C := (2*a)^(k+1)*B) (by simp [Real.volume_Ico])).mono'
    he.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ico).mono fun t ht =>
      (end_bound i hc h (subset_unit hq ht) k).bounded _)

theorem end_pair (i : ι) (hc : Envelope c a) (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι)) :
    Integrable (Function.uncurry fun s t => act i c s (endAct i c f k t) l)
      ((volume.restrict (Set.Ico 0 q)).prod (volume.restrict (Set.Ico 0 q))) := by
  have he := act_regular i hc (measurable_fst (α := ℝ) (β := ℝ))
    (end_regular i hc h measurable_snd k) (l.map Timer.fixed)
  simp_rw [read_fixed] at he
  refine (integrable_const (2*a*((2*a)^(k+1)*B))).mono' he.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico)]
    with z hz
  exact act_bound i hc (end_bound i hc h (subset_unit hq hz) k) z.1 l

theorem after_one (i : ι) (hc : Envelope c a) (h : Tested f B)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (l : List (Stamp ι)) :
    (∫ u in Set.Ico 0 t, act i c u (endAct i c f k t) l) = endAct i c f (k+1) t l := by
  have hh := layer_test i hc h ht k
  change _ = act i c t (layer i c t f (k+1)) l
  rw [layer,act_push i c hc hh]
  simp_rw [endAct,act_swap i c c _ t hh]


end Expansion
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
