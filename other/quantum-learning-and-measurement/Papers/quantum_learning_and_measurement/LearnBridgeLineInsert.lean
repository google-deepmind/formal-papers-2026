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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkUnrestricted
public import Papers.quantum_learning_and_measurement.LearnBridgeLineCovariance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One classical field insertion on either branch of the Wick contour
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

/-- Fields of `Envelope` for one classical field insertion on either branch of the Wick contour:
`strong`, `bound`. -/
structure Envelope (c : ℝ → ℝ) (a : ℝ) : Prop where
  /-- `Envelope.strong` has type `StronglyMeasurable c`. -/
  strong : StronglyMeasurable c
  /-- `Envelope.bound` has type `∀ t, |c t| ≤ a`. -/
  bound : ∀ t, |c t| ≤ a

theorem Envelope.nonneg (h : Envelope c a) : 0 ≤ a :=
  (abs_nonneg _).trans (h.bound 0)

/-- `act` is given by `(c t:ℂ) * (f (atTime (false,i) t :: l) + f (atTime (true,i) t :: l))`. -/
def act (i : ι) (c : ℝ → ℝ) (t : ℝ) (f : List (Stamp ι) → ℂ)
    (l : List (Stamp ι)) :=
  (c t:ℂ) * (f (atTime (false,i) t :: l) + f (atTime (true,i) t :: l))

/-- `push` is given by `∫ t in Set.Ico 0 q, act i c t f l`. -/
def push (i : ι) (c : ℝ → ℝ) (q : ℝ) (f : List (Stamp ι) → ℂ)
    (l : List (Stamp ι)) :=
  ∫ t in Set.Ico 0 q, act i c t f l

theorem act_regular (i : ι) (hc : Envelope c a) {u : Y → ℝ} (hu : Measurable u)
    {F : Y → List (Stamp ι) → ℂ} (hf : RegularOn F) :
    RegularOn (fun y => act i c (u y) (F y)) := by
  intro L
  exact (Complex.continuous_ofReal.comp_stronglyMeasurable
    (hc.strong.comp_measurable hu)).mul
      ((hf (⟨some (false,i),u,hu⟩ :: L)).add (hf (⟨some (true,i),u,hu⟩ :: L)))

theorem act_bound (i : ι) (hc : Envelope c a) (h : Tested f B)
    (t : ℝ) (l : List (Stamp ι)) : ‖act i c t f l‖ ≤ 2*a*B := by
  rw [act,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (hc.bound t) ((norm_add_le _ _).trans
    (add_le_add (h.bounded _) (h.bounded _))) (norm_nonneg _) hc.nonneg).trans_eq ?_
  ring

theorem act_int (i : ι) (hc : Envelope c a) (h : Tested f B) (q : ℝ)
    (l : List (Stamp ι)) : IntegrableOn (fun t => act i c t f l) (Set.Ico 0 q) := by
  have he := act_regular i hc measurable_id (h.regular (Y := ℝ)) (l.map Timer.fixed)
  simp_rw [read_fixed] at he
  exact (integrableOn_const (C := 2*a*B) (by simp [Real.volume_Ico])).mono'
    he.aestronglyMeasurable (Eventually.of_forall fun t => act_bound i hc h t l)

theorem push_regular (i : ι) (hc : Envelope c a) {u : Y → ℝ} (hu : Measurable u)
    {F : Y → List (Stamp ι) → ℂ}
    (hf : RegularOn (fun p : Y × ℝ => F p.1)) :
    RegularOn (fun y => push i c (u y) (F y)) := by
  intro L
  have he := act_regular i hc measurable_snd hf (L.map (fun t => t.pull measurable_fst))
  simp_rw [read_pull] at he
  have hs : MeasurableSet {p : Y × ℝ | p.2 ∈ Set.Ico 0 (u p.1)} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hu.comp measurable_fst))
  have hh := StronglyMeasurable.integral_prod_right (ν := volume)
    (f := fun y t => (Set.Ico 0 (u y)).indicator
      (fun t => act i c t (F y) (read L y)) t) (he.indicator hs)
  simpa only [integral_indicator measurableSet_Ico,push] using hh

theorem push_test (i : ι) (hc : Envelope c a) (h : Tested f B)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : Tested (push i c q f) (2*a*B) := by
  refine ⟨fun {Y} _ => push_regular i hc measurable_const h.regular,?_,?_⟩
  · intro l r hp
    exact integral_congr_ae (Eventually.of_forall fun t =>
      congrArg ((c t:ℂ)*·) (congrArg₂ (·+·) (h.symmetric (List.Perm.cons _ hp))
        (h.symmetric (List.Perm.cons _ hp))))
  intro l
  refine (norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Ico])
    (fun t _ => act_bound i hc h t l)).trans ?_
  rw [Real.volume_real_Ico_of_le hq.1,sub_zero]
  exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg zero_le_two hc.nonneg) h.nonneg) hq.2


end Expansion
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
