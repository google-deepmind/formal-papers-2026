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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockHeisenberg

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The homogeneous remainder after a finite number of contour insertions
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

/-- `partialSum` is given by `∑ n ∈ range k, coefficient R q f n l`. -/
def partialSum (q : ℝ) (f : List (Stamp ι) → ℂ)
    (k : ℕ) (l : List (Stamp ι)) :=
  ∑ n ∈ range k, coefficient R q f n l

theorem coefficient_int (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι)) :
    IntegrableOn (fun t => act R t (coefficient R t f k) l) (Set.Ico 0 q) := by
  refine ((end_int R h hq k l).div_const (k.factorial:ℂ)).congr
    (Eventually.of_forall fun t => ?_)
  simp only [act,coefficient,endAct,mul_div_assoc',sum_div]

theorem partial_action (f : List (Stamp ι) → ℂ)
    (t : ℝ) (k : ℕ) (l : List (Stamp ι)) :
    act R t (partialSum R t f k) l =
      ∑ n ∈ range k, act R t (coefficient R t f n) l := by
  simp only [act,partialSum,mul_sum]
  rw [sum_comm]

theorem partial_int (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι)) :
    IntegrableOn (fun t => act R t (partialSum R t f k) l) (Set.Ico 0 q) := by
  simp_rw [partial_action]
  exact integrable_finsetSum _ fun n _ => coefficient_int R h hq n l

theorem partial_next (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι)) :
    partialSum R q f (k+1) l = f l +
      ∫ t in Set.Ico 0 q, act R t (partialSum R t f k) l := by
  rw [partialSum,sum_range_succ',coefficient_zero,add_comm]
  simp_rw [partial_action,coefficient_next R h hq]
  rw [integral_finsetSum _ (fun n _ => coefficient_int R h hq n l)]


/-- `rest` is given by `face R (directed R) q l - partialSum R q R.word k l`. -/
def rest (k : ℕ) (q : ℝ) (l : List (Stamp ι)) :=
  face R (directed R) q l - partialSum R q R.word k l

theorem rest_next (hl : Ahead q l)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    rest R (k+1) q l = ∫ t in Set.Ico 0 q, act R t (rest R k t) l := by
  rw [rest,face_integral R hl hq,partial_next R R.word_tested hq.2,
    add_sub_add_left_eq_sub,← integral_sub (face_int R hl hq.2)
      (partial_int R R.word_tested hq.2 k l)]
  exact integral_congr_ae (Eventually.of_forall fun t => by simp only [act,rest,mul_sub,
      sum_sub_distrib])



end Dyson
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
