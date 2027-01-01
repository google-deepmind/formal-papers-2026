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

public import Papers.quantum_learning_and_measurement.LearnBridgeSurveyBudget
public import Papers.quantum_learning_and_measurement.LearnBridgeFitTail

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Capping the second batch before asking for any of its records
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace Readout


open Calibration ProductTest Samples Bands Tuning

variable {G σ δ C r : ℝ} {J : ℕ} [Nonempty ι]
  (T : Tuning M G) (P : Spectrum ι M)

namespace Plan
variable (U : Plan)

variable {X : Type} [Fintype X] {N : ℕ}

open scoped Classical in
/-- `execute` in capping the second batch before asking for any of its records. -/
def execute (L : Law X) : Law (Option X) where
  p
    | none => 0
    | some x => L.p x
  pos
    | none => le_rfl
    | some x => L.pos x
  total := by simp [Fintype.sum_option,L.total]

open scoped Classical in
/-- `cancel` in capping the second batch before asking for any of its records. -/
def cancel (X : Type) [Fintype X] : Law (Option X) where
  p
    | none => 1
    | some _ => 0
  pos
    | none => zero_le_one
    | some _ => le_rfl
  total := by simp [Fintype.sum_option]

open scoped Classical in
theorem execute_avg (L : Law X) (f : Option X → ℝ) :
    (execute L).avg f = L.avg (fun x => f (some x)) := by
  simp [Law.avg,execute,Fintype.sum_option]

open scoped Classical in
theorem cancel_avg (f : Option X → ℝ) :
    (cancel X).avg f = f none := by
  simp [Law.avg,cancel,Fintype.sum_option]

open scoped Classical in
/-- Abbreviation for `Σ w : U.First, Option (U.Second ι w)`. -/
abbrev Capped (ι : Type) := Σ w : U.First, Option (U.Second ι w)

open scoped Classical in
/-- `spent` is given by `if U.due ι w ≤ N then U.due ι w else U.prepaid`. -/
def spent (ι : Type) [Fintype ι] (N : ℕ) (w : U.First) :=
  if U.due ι w ≤ N then U.due ι w else U.prepaid

open scoped Classical in
theorem cap (ι : Type) [Fintype ι] (h : U.prepaid ≤ N) (w : U.First) :
    U.spent ι N w ≤ N := by
  unfold spent
  split
  · assumption
  exact h

open scoped Classical in
/-- `capped` is given by `joint (U.firstLaw T P) fun w => if U.due ι w ≤ N then execute
(U.secondLaw T P w) else cancel _`. -/
def capped (N : ℕ) : Law (U.Capped ι) :=
  joint (U.firstLaw T P) fun w =>
    if U.due ι w ≤ N then execute (U.secondLaw T P w) else cancel _

open scoped Classical in
/-- `stop` is given by `⟨w.1,if U.amount w ≤ N then some w.2 else none⟩`. -/
def stop (N : ℕ) (w : U.Record ι) : U.Capped ι :=
  ⟨w.1,if U.amount w ≤ N then some w.2 else none⟩

open scoped Classical in
theorem capped_avg (N : ℕ) (f : U.Capped ι → ℝ) :
    (U.capped T P N).avg f = (U.survey T P).avg (fun w => f (U.stop N w)) := by
  rw [capped,joint_avg,survey_avg]
  refine Law.avg_congr _ fun w => ?_
  by_cases h : U.due ι w ≤ N
  · simp only [h,↓reduceIte,execute_avg,stop,amount]
  simp only [h,↓reduceIte,cancel_avg,stop,amount,Law.const]

open scoped Classical in
/-- `read` is given by `match w.2 with | none => blank ι hM s | some y => Table.fit (U.table T
⟨w.1,y⟩) hM s C`. -/
def read (hM : 0 ≤ M) (s C : ℝ) (w : U.Capped ι) : Model ι M s :=
  match w.2 with
  | none => blank ι hM s
  | some y => Table.fit (U.table T ⟨w.1,y⟩) hM s C

omit [Nonempty ι] in
open scoped Classical in
theorem read_stop (hM : 0 ≤ M) (s C : ℝ) (w : U.Record ι) (h : U.amount w ≤ N) :
    U.read T hM s C (U.stop N w) = Table.fit (U.table T w) hM s C := by
  simp [stop,h,read]

open scoped Classical in
theorem prepaid_bound (hM : 0 ≤ M) (hs : 0 < s) (hd : Design (order s) δ J) :
    ((dyadic (order s) δ J).prepaid : ℝ) ≤ costConstant T ι * price s δ := by
  let V := dyadic (order s) δ J
  refine le_trans ?_ (means T (vacuum ι hM) hs hd (vacuum_moment _ hM s)).1
  exact Law.lower _ fun w => Nat.cast_le.mpr (V.prepaid_le ι w.1)


end Plan
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
