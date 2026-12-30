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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineInsert

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exchange and linearity of individual field insertions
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

theorem act_test (i : ι) (hc : Envelope c a) (h : Tested f B)
    (t : ℝ) : Tested (act i c t f) (2*a*B) := by
  refine ⟨act_regular i hc measurable_const h.regular,?_,act_bound i hc h t⟩
  intro l r hp
  exact congrArg ((c t:ℂ)*·) (congrArg₂ (·+·) (h.symmetric (List.Perm.cons _ hp))
    (h.symmetric (List.Perm.cons _ hp)))

theorem act_swap (i : ι) (c d : ℝ → ℝ) (t s : ℝ) (h : Tested f B) :
    act i c t (act i d s f) = act i d s (act i c t f) := by
  funext l
  have he (x y : Bool) :
      f (atTime (x,i) s :: atTime (y,i) t :: l) =
        f (atTime (y,i) t :: atTime (x,i) s :: l) :=
    h.symmetric (List.Perm.swap _ _ _)
  unfold act
  rw [he false false,he true false,he false true,he true true]
  ring

theorem act_push (i : ι) (c : ℝ → ℝ) (hd : Envelope d b) (h : Tested f B)
    (t q : ℝ) (l : List (Stamp ι)) :
    act i c t (push i d q f) l = ∫ s in Set.Ico 0 q, act i c t (act i d s f) l := by
  rw [act,push,push]
  rw [← integral_add (act_int i hd h _ _) (act_int i hd h _ _),← integral_const_mul]
  rfl

theorem act_pair_int (i : ι) (hc : Envelope c a) (hd : Envelope d b) (h : Tested f B)
    (q : ℝ) (l : List (Stamp ι)) :
    Integrable (Function.uncurry fun t s => act i c t (act i d s f) l)
      ((volume.restrict (Set.Ico 0 q)).prod (volume.restrict (Set.Ico 0 q))) := by
  have he := act_regular i hc (measurable_fst (α := ℝ) (β := ℝ))
    (act_regular i hd measurable_snd h.regular) (l.map Timer.fixed)
  simp_rw [read_fixed] at he
  exact (integrable_const (2*a*(2*b*B))).mono' he.aestronglyMeasurable
    (Eventually.of_forall fun p => act_bound i hc (act_test i hd h p.2) p.1 l)

theorem push_swap (i : ι) (hc : Envelope c a) (hd : Envelope d b) (h : Tested f B)
    (q : ℝ) :
    push i c q (push i d q f) = push i d q (push i c q f) := by
  funext l
  change (∫ t in Set.Ico 0 q, act i c t (push i d q f) l) =
    ∫ s in Set.Ico 0 q, act i d s (push i c q f) l
  simp_rw [act_push i c hd h,act_push i d hc h]
  rw [integral_integral_swap (act_pair_int i hc hd h q l)]
  simp_rw [act_swap i c d _ _ h]

theorem push_linear (i : ι) (hc : Envelope c a) (hd : Envelope d b) (h : Tested f B)
    (x y q : ℝ) :
    push i (fun t => x*c t + y*d t) q f =
      fun l => (x:ℂ) * push i c q f l + (y:ℂ) * push i d q f l := by
  funext l
  simp only [push]
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((act_int i hc h _ _).const_mul _) ((act_int i hd h _ _).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [act,Complex.ofReal_add,Complex.ofReal_mul]
  ring


end Expansion
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
