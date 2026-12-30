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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineIntegrated

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A square of a classical insertion equals two ordered triangle integrals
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
variable {p j n m : ℕ}

/-- `quadratic` is given by `act i c p.2 (act i c p.1 f) l`. -/
def quadratic (i : ι) (c : ℝ → ℝ) (f : List (Stamp ι) → ℂ) (l : List (Stamp ι))
    (p : Domain) := act i c p.2 (act i c p.1 f) l

theorem quadratic_square (i : ι) (hc : Envelope c a) (h : Tested f B)
    (l : List (Stamp ι)) : IntegrableOn (quadratic i c f l) (time ×ˢ time) := by
  have he := act_pair_int i hc hc h 1 l
  rw [Measure.prod_restrict] at he
  exact he.congr (Eventually.of_forall fun p => congrFun (act_swap i c c p.1 p.2 h) l)

theorem quadratic_int (i : ι) (hc : Envelope c a) (h : Tested f B)
    (l : List (Stamp ι)) : Integrable (quadratic i c f l) law :=
  (quadratic_square i hc h l).mono_set Set.inter_subset_left

theorem quadratic_eq (i : ι) (hc : Envelope c a) (h : Tested f B)
    (l : List (Stamp ι)) :
    (1/2:ℂ) * push i c 1 (push i c 1 f) l = ∫ p, quadratic i c f l p ∂law := by
  have h₁ : push i c 1 (push i c 1 f) l = ∫ p in time ×ˢ time, quadratic i c f l p := by
    rw [push]
    refine Eq.trans ?_ (setIntegral_prod _ (quadratic_square i hc h l)).symm
    exact integral_congr_ae (Eventually.of_forall fun t =>
      (act_push i c hc h t 1 l).trans (integral_congr_ae (Eventually.of_forall fun s =>
        congrFun (act_swap i c c t s h) l)))
  rw [h₁,ordered_split _ (quadratic_square i hc h l)]
  have h₂ (p : Domain) : quadratic i c f l p.swap = quadratic i c f l p :=
    congrFun (act_swap i c c p.1 p.2 h) l
  simp_rw [h₂]
  unfold law area
  ring

theorem heat_eq (i : ι) (hc : Envelope c a) (hd : Envelope d b) (h : Tested f B)
    (l : List (Stamp ι)) :
    heat i c d f l = ∫ p, quadratic i c f l p + quadratic i d f l p ∂law := by
  rw [heat,quadratic_eq i hc h,quadratic_eq i hd h]
  exact (integral_add (quadratic_int i hc h l) (quadratic_int i hd h l)).symm


end Expansion
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
