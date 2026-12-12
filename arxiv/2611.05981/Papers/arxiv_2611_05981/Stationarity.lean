module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.RandomFormula
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Stationarity of the planted Glauber walk

At a fixed clause count we give a permutation proof. Keep the original clauses
satisfied by the starting assignment. After a legal flip, change the signs of
each omitted occurrence to the unique pattern falsified by the new assignment.
The retained formula stays unchanged and repeating the same move undoes the
transformation. Averaging over independent proposals and then over the Poisson
count gives the joint law in Lemma 7.8.
-/

namespace Papers.arxiv_2611_05981

public section

open BooleanFunction Finset ProbabilityTheory
open scoped NNReal ENNReal

variable {n k m : ℕ}

/-- The retained formula, with `none` at the indices of the omitted clauses. -/
abbrev Mask (n k m : ℕ) := Fin m → Option (RandomClause n k)

/-- Section 7. Retain precisely the clause occurrences satisfied by `z`. -/
@[expose] def mask (d : FormulaDraw n k m) (z : Assignment n) : Mask n k m :=
  fun j => if (sat (drawClause (d j)) z).Nonempty then some (d j) else none

/-- An assignment satisfies every retained clause. -/
def SolvesMask (G : Mask n k m) (z : Assignment n) : Prop :=
  ∀ j, ((G j).map fun c => decide (sat (drawClause c) z).Nonempty).getD true = true

instance (G : Mask n k m) (z : Assignment n) : Decidable (SolvesMask G z) :=
  inferInstanceAs (Decidable (∀ j, ((G j).map fun c =>
    decide (sat (drawClause c) z).Nonempty).getD true = true))

theorem solvesMask_iff {G : Mask n k m} {z : Assignment n} :
    SolvesMask G z ↔ ∀ j c, G j = some c → (sat (drawClause c) z).Nonempty := by
  unfold SolvesMask
  apply forall_congr'
  intro j
  cases G j <;> simp

theorem solvesMask_start (d : FormulaDraw n k m) (z : Assignment n) :
    SolvesMask (mask d z) z := by
  rw [solvesMask_iff]
  intro j c hc
  unfold mask at hc
  split at hc
  next h => exact Option.some.inj hc ▸ h
  next => contradiction

/-- A fair bit proposes either staying or negating the chosen coordinate.
If both values are legal this samples them uniformly. -/
@[expose] def glauberStep (G : Mask n k m) (z : Assignment n) (u : Fin n × Bool) : Assignment n :=
  if u.2 = true ∧ SolvesMask G (flipCoord u.1 z) then flipCoord u.1 z else z

theorem glauberStep_solves {G : Mask n k m} {z : Assignment n}
    (hz : SolvesMask G z) (u : Fin n × Bool) : SolvesMask G (glauberStep G z u) := by
  unfold glauberStep
  split
  next h => exact h.2
  next => exact hz

theorem glauberStep_twice {G : Mask n k m} {z : Assignment n}
    (hz : SolvesMask G z) (u : Fin n × Bool) :
    glauberStep G (glauberStep G z u) u = z := by
  unfold glauberStep
  split
  next h => simp [h.1, hz]
  next => simp

/-- Retain the same scopes. Give every omitted clause the unique sign pattern
false at `y`, leaving retained occurrences untouched. -/
@[expose] def resign (d : FormulaDraw n k m) (z y : Assignment n) : FormulaDraw n k m :=
  fun j => (mask d z j).getD ⟨(d j).1, forbiddenSigns (d j).1 y⟩

theorem resign_mask (d : FormulaDraw n k m) (z y : Assignment n)
    (hy : SolvesMask (mask d z) y) : mask (resign d z y) y = mask d z := by
  funext j
  have h := solvesMask_iff.mp hy j
  generalize he : mask d z j = c at h
  change (if (sat (drawClause (resign d z y j)) y).Nonempty then
    some (resign d z y j) else none) = c
  unfold resign
  rw [he]
  cases c with
  | some a => simp [h a rfl]
  | none => simp [sat_drawClause_iff]

theorem resign_twice (d : FormulaDraw n k m) (z y : Assignment n)
    (hy : SolvesMask (mask d z) y) : resign (resign d z y) y z = d := by
  funext j
  change ((mask (resign d z y) y j).getD
    ⟨(resign d z y j).1, forbiddenSigns (resign d z y j).1 z⟩) = d j
  rw [resign_mask d z y hy]
  have hs : (resign d z y j).1 = (d j).1 := by
    unfold resign mask
    split <;> rfl
  rw [hs]
  unfold mask
  cases d j with
  | mk s a =>
    by_cases h : a = forbiddenSigns s z
    · subst a
      simp [sat_drawClause_iff]
    · simp [sat_drawClause_iff, h]

/-- A single proposal lifted to the sample space of fair signs and starting states. -/
@[expose] def liftProposal (u : Fin n × Bool) (p : FormulaDraw n k m × Assignment n) :
    FormulaDraw n k m × Assignment n :=
  let y := glauberStep (mask p.1 p.2) p.2 u
  (resign p.1 p.2 y, y)

theorem liftProposal_involutive (u : Fin n × Bool) :
    Function.Involutive (liftProposal (k := k) (m := m) u) := by
  rintro ⟨d, z⟩
  have hz := solvesMask_start d z
  have hy := glauberStep_solves hz u
  simp only [liftProposal, resign_mask d z _ hy, glauberStep_twice hz u,
    resign_twice d z _ hy]

/-- One fixed sequence of coordinate and flip-coin proposals. -/
@[expose] def glauberWalk (G : Mask n k m) (z : Assignment n) (us : List (Fin n × Bool)) :
    Assignment n := us.foldl (glauberStep G) z

/-- Counting identity for *each fixed* proposal sequence. It remains true when
the count of omitted occurrences and their positions are observable. -/
theorem glauber_sum (us : List (Fin n × Bool)) (f : Mask n k m → Assignment n → ℝ≥0∞) :
    ∑ p : FormulaDraw n k m × Assignment n,
      f (mask p.1 p.2) (glauberWalk (mask p.1 p.2) p.2 us) =
    ∑ p : FormulaDraw n k m × Assignment n, f (mask p.1 p.2) p.2 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    let e := (liftProposal_involutive (k := k) (m := m) u).toPerm
    rw [← ih]
    apply Fintype.sum_equiv e
    rintro ⟨d, z⟩
    have hy := glauberStep_solves (solvesMask_start d z) u
    change f (mask d z) (glauberWalk (mask d z) _ us) =
      f (mask (resign d z (glauberStep (mask d z) z u)) (glauberStep (mask d z) z u))
        (glauberWalk (mask (resign d z (glauberStep (mask d z) z u))
          (glauberStep (mask d z) z u)) (glauberStep (mask d z) z u) us)
    rw [resign_mask d z _ hy]

noncomputable section

/-- An observable event in the retained formula and the current assignment.
A test may read even the original clause count and the locations of omissions. -/
abbrev JointEvent (n k : ℕ) := ∀ m, Set (Mask n k m × Assignment n)

/-- Average over the clauses, initial assignment and `t` independent uniform
proposals. The schedule is sampled even when observing only the initial state. -/
def jointEventAtCount (n k m t : ℕ) (_hn : 0 < n) (_hk : k ≤ n) (E : JointEvent n k)
    (run : Bool) : ℝ≥0∞ :=
  let samples := FormulaDraw n k m × Assignment n
  let schedules := Fin t → Fin n × Bool
  (∑ us : schedules, ∑ p : samples,
    let G := mask p.1 p.2
    let y := if run then glauberWalk G p.2 (List.ofFn us) else p.2
    (E m).indicator (fun _ => (1 : ℝ≥0∞)) (G, y)) /
    ((Fintype.card schedules : ℝ≥0∞) * Fintype.card samples)

theorem jointEventAtCount_eq (hn : 0 < n) (hk : k ≤ n) (t : ℕ) (E : JointEvent n k) :
    jointEventAtCount n k m t hn hk E true = jointEventAtCount n k m t hn hk E false := by
  unfold jointEventAtCount
  dsimp only [↓reduceIte, Bool.false_eq_true]
  congr 1
  exact sum_congr rfl fun us _ =>
    glauber_sum (List.ofFn us) (fun G y => (E m).indicator (fun _ => 1) (G, y))

/-- The joint event probability with a Poisson number of clauses. -/
def jointProbability (hn : 0 < n) (hk : k ≤ n) (rate : ℝ≥0) (t : ℕ) (E : JointEvent n k)
    (run : Bool) : ℝ≥0∞ :=
  ∑' m : ℕ, poissonMeasure rate {m} * jointEventAtCount n k m t hn hk E run

/-- Lemma 7.8. At every time the joint law of the retained formula and the
walk agrees with that of the retained formula and the original assignment. -/
theorem glauber_stationarity (hn : 0 < n) (hk : k ≤ n) (rate : ℝ≥0) (t : ℕ)
    (E : JointEvent n k) :
    jointProbability hn hk rate t E true = jointProbability hn hk rate t E false := by
  unfold jointProbability
  exact tsum_congr fun _ => congrArg _ (jointEventAtCount_eq hn hk t E)

/-- The finite product law gives the sure event mass one. -/
theorem jointEventAtCount_univ (hn : 0 < n) (hk : k ≤ n) (m t : ℕ) (run : Bool) :
    jointEventAtCount n k m t hn hk (fun _ => Set.univ) run = 1 := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let : Nonempty (FormulaDraw n k m) :=
    Fintype.card_pos_iff.mp (card_formulaDraw_pos hk)
  simp only [jointEventAtCount, Set.indicator_univ, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.div_self (by positivity) (by finiteness)

/-- Normalization, including the zero-rate Poisson law. -/
theorem jointProbability_univ (hn : 0 < n) (hk : k ≤ n) (rate : ℝ≥0) (t : ℕ) (run : Bool) :
    jointProbability hn hk rate t (fun _ => Set.univ) run = 1 := by
  simp only [jointProbability, jointEventAtCount_univ, mul_one]
  have he := congrArg (fun μ : MeasureTheory.Measure ℕ => μ Set.univ)
    (MeasureTheory.Measure.sum_smul_dirac (poissonMeasure rate))
  rw [MeasureTheory.Measure.sum_apply_of_countable] at he
  simpa using he

end

end

end Papers.arxiv_2611_05981
