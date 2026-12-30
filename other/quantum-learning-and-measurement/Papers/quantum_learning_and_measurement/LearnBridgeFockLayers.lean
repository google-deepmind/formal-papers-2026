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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockInsertion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Iterating all-label insertions and commuting them at a fixed pair of times
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
namespace Dyson

open Wick
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
open Lines.Expansion (subset_unit slice face face_bound fluxAt flux_int heisenberg Ahead)
variable {ι Y : Type} [Fintype ι] [MeasurableSpace Y] {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {k r n : ℕ} {l : List (Stamp ι)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M G : ℝ} (R : Receiver ι H G)

theorem push_regular {u : Y → ℝ} (hu : Measurable u)
    {F : Y → List (Stamp ι) → ℂ}
    (hf : RegularOn (fun p : Y × ℝ => F p.1)) :
    RegularOn (fun y => push R (u y) (F y)) := by
  intro L
  have he := act_regular R measurable_snd hf (L.map (fun t => t.pull measurable_fst))
  simp_rw [read_pull] at he
  have hs : MeasurableSet {p : Y × ℝ | p.2 ∈ Set.Ico 0 (u p.1)} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hu.comp measurable_fst))
  have hh := StronglyMeasurable.integral_prod_right (ν := volume)
    (f := fun y t => (Set.Ico 0 (u y)).indicator
      (fun t => act R t (F y) (read L y)) t) (he.indicator hs)
  simpa only [integral_indicator measurableSet_Ico,push] using hh

theorem push_test (h : Tested f B)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : Tested (push R q f) (2*G*B) := by
  refine ⟨fun {Y} _ => push_regular R measurable_const h.regular,?_,?_⟩
  · intro l r hp
    exact integral_congr_ae (Eventually.of_forall fun t => (act_test R h t).symmetric hp)
  intro l
  refine (norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Ico])
    (fun t _ => act_bound R h t l)).trans ?_
  rw [Real.volume_real_Ico_of_le hq.1,sub_zero]
  exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg zero_le_two (nonneg R)) h.nonneg) hq.2


theorem act_swap (t s : ℝ) (h : Tested f B) :
    act R t (act R s f) = act R s (act R t f) := by
  funext l
  simp only [act,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by
    rw [h.symmetric (List.Perm.swap _ _ _),mul_left_comm]

theorem act_push (h : Tested f B) (t q : ℝ) (l : List (Stamp ι)) :
    act R t (push R q f) l = ∫ s in Set.Ico 0 q, act R t (act R s f) l := by
  rw [act]
  change _ = ∫ s in Set.Ico 0 q, ∑ v : Slot ι, (R.strength v.2 : ℂ) * act R s f (atTime v t::l)
  rw [integral_finsetSum _ (fun v _ => (act_int R h q (atTime v t::l)).const_mul _)]
  simp_rw [integral_const_mul]
  rfl

/-- `layer` in iterating all-label insertions and commuting them at a fixed pair of times. -/
def layer (q : ℝ) (f : List (Stamp ι) → ℂ) :
    ℕ → List (Stamp ι) → ℂ
  | 0 => f
  | k+1 => push R q (layer q f k)

theorem layer_regular (hf : Regular f) (k : ℕ) :
    ∀ {Y : Type} [MeasurableSpace Y] {u : Y → ℝ}, Measurable u →
      RegularOn (fun y => layer R (u y) f k) := by
  induction k with
  | zero => exact fun _ => hf
  | succ k ih =>
    intro Y _ u hu
    exact push_regular R hu (ih (hu.comp measurable_fst))

theorem layer_test (hf : Tested f B)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    Tested (layer R q f k) ((2*G)^k*B) := by
  induction k with
  | zero => simpa only [layer,pow_zero,one_mul] using hf
  | succ k ih =>
    rw [layer,pow_succ',mul_assoc]
    exact push_test R ih hq



end Dyson
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
