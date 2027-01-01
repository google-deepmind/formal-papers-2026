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

public import Papers.quantum_learning_and_measurement.StopHullPrefix
public import Papers.quantum_learning_and_measurement.StopHullRuns

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From positive prefix effects to a stage in the history theorem

The sample space is the dependent sum of each allowed duration and its
own record type. The Fisher information is taken from the full analytic
likelihood, before any coarse graining of the record.
-/

open Matrix Phase Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace QuantumLearning.StopHull.Tester
open WordFamily StopTail StopCap

variable {m : ℕ} {g : Grid m} {n : ℕ → Type} [∀ i, Fintype (n i)]
  {R : Fin m → Type} [∀ w, Fintype (R w)]
  {H : ∀ w, R w → Mat (Row n (calls g w))}
  {f : ℝ → ∀ i, Mat (n i)} {S : Stream.Spaces n}

/-- `Analytic` is given by `∀ i a b x, AnalyticAt ℝ (fun t => f t i a b) x`. -/
def Analytic (f : ℝ → ∀ i, Mat (n i)) :=
  ∀ i a b x, AnalyticAt ℝ (fun t => f t i a b) x

omit [∀ w, Fintype (R w)] in
theorem law_analytic (g : Grid m) (H : ∀ w, R w → Mat (Row n (calls g w)))
    (ha : Analytic f) (w : Fin m) (y : R w) (x : ℝ) :
    AnalyticAt ℝ (WordFamily.law (calls g) H f w y) x := by
  let F := fun t => (H w y * Stream.tensor (onWord (calls g w) (f t))).trace
  suffices hf : AnalyticAt ℝ F x from (Complex.reCLM.analyticAt (F x)).comp hf
  simp only [F,trace,diag_apply,Matrix.mul_apply,Stream.tensor_apply]
  refine analyticAt_fun_sum _ fun i _ => analyticAt_fun_sum _ fun j _ =>
    AnalyticAt.fun_mul analyticAt_const (analyticAt_fun_prod _ fun k _ => ?_)
  exact ha k _ _ _

variable [∀ i, DecidableEq (n i)]

/-- `experiment` in from positive prefix effects to a stage in the history theorem. -/
def experiment (h : Test (calls g) S H) (hp : ∀ x i, proc (S i) (f x i))
    (ha : Analytic f) : Experiment where
  Ω := Σ w, R w
  finite := inferInstance
  prob := fun y => WordFamily.law (calls g) H f y.1 y.2
  lengths := fun y => {g.b (y.1.val + 1)}
  nonneg := fun y x => h.law_nonneg (f := f) (t := x) (hp x) _ _
  total := by
    intro x
    rw [Fintype.sum_sigma]
    exact h.law_total (f := f) (t := x) (hp x)
  analytic := fun y => law_analytic g H ha _ _

theorem experiment_information (h : Test (calls g) S H) (hp : ∀ x i, proc (S i) (f x i))
    (ha : Analytic f) :
    (experiment h hp ha).info = WordFamily.information (calls g) H f 0 := by
  rw [Experiment.info,StopFilter.information]
  change (∑ y : Σ w, R w, StopFilter.contribution
    (WordFamily.law (calls g) H f y.1 y.2)) = _
  rw [Fintype.sum_sigma]
  rfl

theorem experiment_duration (h : Test (calls g) S H) (hp : ∀ x i, proc (S i) (f x i))
    (ha : Analytic f) (i : ℕ) (hi : i < m) :
    (∑ y : Σ w, R w, if y.1.val = i then (experiment h hp ha).prob y 0 else 0) =
      duration g H (f 0) i := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single_of_mem (⟨i,hi⟩ : Fin m) (mem_univ _)]
  · simp only [duration,dite_eq_left hi,experiment,ite_true,WordFamily.law,weight,rp,
      Matrix.sum_mul,trace_sum,Complex.re_sum]
  · intro w _ hw
    have he : w.val ≠ i := fun hh => hw (Fin.ext hh)
    simp [he]

end QuantumLearning.StopHull.Tester

namespace QuantumLearning.StopHull.Tester
open WordFamily StopCap

variable {M : Menu ℝ} {n : ℕ → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {R : Fin M.count → Type} [∀ w, Fintype (R w)]
  {H : ∀ w, R w → Mat (Row n (calls M.grid w))}
  {f : ℝ → ∀ i, Mat (n i)} {S : Stream.Spaces n} {s : ℕ → ℝ} {D : ∀ i, Mat (n i)}

/-- `stage` in from positive prefix effects to a stage in the history theorem. -/
def stage (h : Test (calls M.grid) S H) (hp : ∀ x i, proc (S i) (f x i))
    (ha : Analytic f) (hd : ∀ i, HasDerivAt (fun x => f x i) (D i) 0)
    (L : ∀ i, Lift (S i) (f 0 i) (D i) (s i)) (he : M.total = cumulative M.grid s) :
    Stage M where
  test := experiment h hp ha
  index := fun y => y.1.val
  q := duration M.grid H (f 0)
  feasible := duration_law h (hp 0)
  range := fun y => y.1.isLt
  lengths := fun _ => rfl
  duration := experiment_duration h hp ha
  bound := by
    rw [experiment_information,he]
    exact prefix_information h hd L

theorem adaptive_prefix_le (h : Test (calls M.grid) S H) (hp : ∀ x i, proc (S i) (f x i))
    (ha : Analytic f) (hd : ∀ i, HasDerivAt (fun x => f x i) (D i) 0)
    (L : ∀ i, Lift (S i) (f 0 i) (D i) (s i)) (he : M.total = cumulative M.grid s)
    (c : ℕ → History ℝ) (F : (Σ w, R w) → Experiment)
    (hf : ∀ y, History.Runs (c (y.1.val + 1)) (F y)) :
    ((experiment h hp ha).bind F).info ≤ (History.node M c).value :=
  (History.Runs.step (c := c) (stage h hp ha hd L he) F hf).upper


end QuantumLearning.StopHull.Tester
end

end Papers.quantum_learning_and_measurement
