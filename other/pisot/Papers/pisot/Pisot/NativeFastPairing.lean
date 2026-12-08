/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.NativeL1
public import Papers.pisot.Pisot.NativeMarkedWords
public import Papers.pisot.Pisot.StripNative
import Mathlib.Tactic.Linarith

public section

/-! # A finite overlap estimate for two actual, positively spelled words

The test function counts just the part of each upper marked descendant
inside the overlap interval. Its value telescopes along the upper parent.
All three lower segments have zero contribution if the marked parents
have no common positioned descendant.
-/

noncomputable section

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

open Papers.pisot.Pisot.Strip
open scoped BigOperators

/-- A letter together with its starting population vector. -/
abbrev PositionedLetter := Population × Letter

/-- Extend the score of positioned letters of a fixed label additively to Laurent polynomials.
-/
def letterScore (g : PositionedLetter → ℝ) (i : Letter) : Laurent →+ ℝ :=
  AddMonoidAlgebra.liftNC (algebraMap ℚ ℝ).toAddMonoidHom (fun u => g (u.toAdd, i))

/-- Sum the scores of a chain over all letter labels. -/
@[expose] def edgeScore (g : PositionedLetter → ℝ) (C : Chain) : ℝ :=
  ∑ i, letterScore g i (C i)

@[simp] theorem letterScore_single (g : PositionedLetter → ℝ) (i : Letter) (u : Population)
    (c : ℚ) : letterScore g i (AddMonoidAlgebra.single u c) = (c : ℝ) * g (u, i) := by
  simp [letterScore, AddMonoidAlgebra.liftNC_single]

theorem letterScore_eq_sum (g : PositionedLetter → ℝ) (i : Letter) (P : Laurent) :
    letterScore g i P = ∑ u ∈ P.coeff.support, (P.coeff u : ℝ) * g (u, i) := by
  calc
    _ = letterScore g i (P.coeff.sum AddMonoidAlgebra.single) :=
      congrArg _ (AddMonoidAlgebra.sum_coeff_single P).symm
    _ = _ := by simp [Finsupp.sum]

@[simp] theorem edgeScore_zero (g : PositionedLetter → ℝ) : edgeScore g 0 = 0 := by
  simp [edgeScore]

theorem edgeScore_add (g : PositionedLetter → ℝ) (C D : Chain) :
    edgeScore g (C + D) = edgeScore g C + edgeScore g D := by
  simp [edgeScore, Finset.sum_add_distrib]

theorem edgeScore_sub (g : PositionedLetter → ℝ) (C D : Chain) :
    edgeScore g (C - D) = edgeScore g C - edgeScore g D := by
  simp [edgeScore, Finset.sum_sub_distrib]

theorem edgeScore_edge (g : PositionedLetter → ℝ) (u : Population) (a : Letter) :
    edgeScore g (edge u a) = g (u, a) := by
  classical
  rw [edgeScore, Finset.sum_eq_single a]
  · simp [edge, monomial]
  · intro j _ h
    simp [edge, Pi.single_eq_of_ne h]
  · simp

theorem edgeScore_le_chainL1 (g : PositionedLetter → ℝ) (m : ℝ)
    (h₀ : ∀ e, 0 ≤ g e) (hm : ∀ e, g e ≤ m) (C : Chain) :
    edgeScore g C ≤ m * chainL1 C := by
  classical
  rw [edgeScore, chainL1, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [letterScore_eq_sum]
  change (∑ u ∈ (C i).coeff.support, ((C i).coeff u : ℝ) * g (u, i)) ≤
    m * ∑ u ∈ (C i).coeff.support, ‖(C i).coeff u‖
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  have hc : ((C i).coeff u : ℝ) ≤ ‖(C i).coeff u‖ := by
    rw [← Rat.norm_cast_real, Real.norm_eq_abs]
    exact le_abs_self _
  rw [mul_comm m]
  exact mul_le_mul hc (hm _) (h₀ _) (norm_nonneg _)

theorem edgeScore_wordChain (g : PositionedLetter → ℝ) (u : Population) (w : Word) :
    edgeScore g (wordChain u w) = ((occurrences u w).map g).sum := by
  induction w generalizing u with
  | nil => simp [wordChain, occurrences]
  | cons a w ih => simp [wordChain, occurrences, edgeScore_add, edgeScore_edge, ih]

theorem edgeScore_wordChain_congr {g f : PositionedLetter → ℝ} {u : Population} {w : Word}
    (h : ∀ e ∈ occurrences u w, g e = f e) :
    edgeScore g (wordChain u w) = edgeScore f (wordChain u w) := by
  rw [edgeScore_wordChain, edgeScore_wordChain, List.map_congr_left h]

theorem edgeScore_wordChain_zero_of {g : PositionedLetter → ℝ} {u : Population} {w : Word}
    (h : ∀ e ∈ occurrences u w, g e = 0) : edgeScore g (wordChain u w) = 0 := by
  rw [edgeScore_wordChain_congr (f := fun _ => 0) h, edgeScore_wordChain]
  simp

theorem edgeScore_wordChain_nonneg {g : PositionedLetter → ℝ} (hg : ∀ e, 0 ≤ g e)
    (u : Population) (w : Word) : 0 ≤ edgeScore g (wordChain u w) := by
  induction w generalizing u with
  | nil => simp [wordChain]
  | cons a w ih =>
    rw [wordChain, edgeScore_add, edgeScore_edge]
    exact add_nonneg (hg _) (ih _)

/-- Clip a real coordinate between the two specified endpoints. -/
def clipInterval (a b x : ℝ) : ℝ := max a (min b x)

omit [AlphabetSize alphabetCard] in
theorem clipInterval_before {a b x : ℝ} (h : x ≤ a) : clipInterval a b x = a :=
  max_eq_left <| (min_le_right b x).trans h

omit [AlphabetSize alphabetCard] in
theorem clipInterval_after {a b x : ℝ} (hab : a ≤ b) (h : b ≤ x) : clipInterval a b x = b := by
  simp [clipInterval, min_eq_left h, max_eq_right hab]

/-- Difference of the clipped physical heights of the end and start of a positioned edge. -/
def intervalWeight (ell : Population →+ ℝ) (a b : ℝ) (e : PositionedLetter) : ℝ :=
  clipInterval a b (ell e.1 + ell (step e.2)) - clipInterval a b (ell e.1)

theorem intervalWeight_bounds (ell : Population →+ ℝ) (a b : ℝ)
    (hlen : ∀ i, 0 ≤ ell (step i)) (e : PositionedLetter) :
    0 ≤ intervalWeight ell a b e ∧ intervalWeight ell a b e ≤ ell (step e.2) := by
  have he := hlen e.2
  simp only [intervalWeight, clipInterval, min_def, max_def]
  split_ifs <;> constructor <;> linarith

theorem edgeScore_intervalWeight (ell : Population →+ ℝ) (a b : ℝ) (u : Population) (w : Word) :
    edgeScore (intervalWeight ell a b) (wordChain u w) =
      clipInterval a b (ell u + ell (population w)) - clipInterval a b (ell u) := by
  induction w generalizing u with
  | nil => simp [wordChain, population]
  | cons i w ih =>
    rw [wordChain, edgeScore_add, edgeScore_edge, ih]
    simp only [intervalWeight, population, map_add, add_assoc]
    abel

/-- The upper and lower chains each have three true positive word segments.
Only the two middle segments must be disjoint. Their surrounding positive
words can be arbitrary. -/
theorem finite_marked_overlap_bound (ell : Population →+ ℝ) (a b m : ℝ)
    (hab : a ≤ b) (hlen : ∀ i, 0 ≤ ell (step i)) (hm : ∀ i, ell (step i) ≤ m)
    (up lo : Population) (U₀ U₁ U₂ L₀ L₁ L₂ : Word)
    (haU : ell (up + population U₀) ≤ a)
    (hbU : b ≤ ell (up + population U₀ + population U₁))
    (haL : ell (lo + population L₀) ≤ a)
    (hbL : b ≤ ell (lo + population L₀ + population L₁))
    (hdis : ∀ e ∈ occurrences (up + population U₀) U₁,
      e ∉ occurrences (lo + population L₀) L₁) :
    b - a ≤ m * chainL1 (wordChain up (U₀ ++ U₁ ++ U₂) -
      wordChain lo (L₀ ++ L₁ ++ L₂)) := by
  classical
  let g : PositionedLetter → ℝ := fun e =>
    if e ∈ occurrences (up + population U₀) U₁ then intervalWeight ell a b e else 0
  have hg₀ (e) : 0 ≤ g e := by
    dsimp [g]
    split
    · exact (intervalWeight_bounds ell a b hlen e).1
    · rfl
  have hgm (e) : g e ≤ m := by
    dsimp [g]
    split
    · exact (intervalWeight_bounds ell a b hlen e).2.trans (hm _)
    · exact (hlen e.2).trans (hm _)
  have hupper : edgeScore g (wordChain (up + population U₀) U₁) = b - a := by
    rw [edgeScore_wordChain_congr (f := intervalWeight ell a b)
      (fun e he => by simp [g, he]), edgeScore_intervalWeight]
    rw [← map_add, clipInterval_after hab hbU, clipInterval_before haU]
  have hbefore : edgeScore g (wordChain lo L₀) = 0 := by
    apply edgeScore_wordChain_zero_of
    rintro ⟨u, i⟩ hu
    obtain ⟨_, h₂⟩ := occurrence_inside_word ell hlen hu
    have hEnd : ell u + ell (step i) ≤ a := h₂.trans (by simpa using haL)
    have hBegin : ell u ≤ a := le_trans (le_add_of_nonneg_right (hlen i)) hEnd
    simp [g, intervalWeight, clipInterval_before hEnd, clipInterval_before hBegin]
  have hmiddle : edgeScore g (wordChain (lo + population L₀) L₁) = 0 := by
    apply edgeScore_wordChain_zero_of
    intro e he
    have hnot : e ∉ occurrences (up + population U₀) U₁ := fun hu => hdis e hu he
    simp [g, hnot]
  have hafter : edgeScore g (wordChain (lo + population L₀ + population L₁) L₂) = 0 := by
    apply edgeScore_wordChain_zero_of
    rintro ⟨u, i⟩ hu
    obtain ⟨h₁, _⟩ := occurrence_inside_word ell hlen hu
    have hBegin : b ≤ ell u := hbL.trans h₁
    have hEnd : b ≤ ell u + ell (step i) := hBegin.trans (le_add_of_nonneg_right (hlen i))
    simp [g, intervalWeight, clipInterval_after hab hBegin, clipInterval_after hab hEnd]
  apply le_trans _ (edgeScore_le_chainL1 g m hg₀ hgm _)
  rw [edgeScore_sub]
  simp only [wordChain_append, population_append, edgeScore_add, ← add_assoc,
    hupper, hbefore, hmiddle, hafter, add_zero, sub_zero]
  have h₁ := edgeScore_wordChain_nonneg hg₀ up U₀
  have h₂ := edgeScore_wordChain_nonneg hg₀ (up + population U₀ + population U₁) U₂
  linarith

end Papers.pisot.Pisot.Native
