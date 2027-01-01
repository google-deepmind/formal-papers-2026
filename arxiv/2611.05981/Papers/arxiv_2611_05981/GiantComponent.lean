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

public import Papers.arxiv_2611_05981.FindPath
public import Papers.arxiv_2611_05981.Geometry
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A large connected set from average path success

The final implication of Theorem 1.1, for each fixed satisfiable formula. Probabilities for
the two uniform endpoints are averaged separately from the algorithm's internal randomness.
The radius measures the number of satisfying flips.
-/

namespace Papers.arxiv_2611_05981

public section

open BooleanFunction Finset Relation

variable {n m L : ℕ} {F : Formula n m} {x y z : Assignment n}
  {a b : List (Fin n)} {B : Finset (Assignment n)}

/-- Every vertex, including the initial assignment and endpoint, belongs to the set. -/
def StaysIn (B : Finset (Assignment n)) : Assignment n → List (Fin n) → Prop
  | x, [] => x ∈ B
  | x, i :: w => x ∈ B ∧ StaysIn B (flipCoord i x) w

theorem StaysIn.start (h : StaysIn B x a) : x ∈ B := by
  cases a with
  | nil => exact h
  | cons _ _ => exact h.1

/-- The common endpoint remains in the set under concatenation. -/
theorem StaysIn.append (ha : StaysIn B x a) (hb : StaysIn B y b)
    (hp : SatisfyingPath F univ x y a) : StaysIn B x (a ++ b) := by
  induction hp with
  | nil _ => exact hb
  | cons _ _ _ ih => exact ⟨ha.1, ih ha.2 hb⟩

theorem StaysIn.reverse (ha : StaysIn B x a) (hp : SatisfyingPath F univ x y a) :
    StaysIn B y a.reverse := by
  induction hp with
  | nil _ => exact ha
  | cons i _ h ih =>
    rw [List.reverse_cons]
    refine (ih ha.2).append ?_ h.reverse
    exact ⟨ha.2.start, by rw [flipCoord_flipCoord]; exact ha.1⟩

/-- Each satisfying path is a walk in the height-zero, unit-step sublevel graph. -/
theorem SatisfyingPath.reachable (hp : SatisfyingPath F univ x y a) :
    ReflTransGen (SublevelEdge F 1 0) x y := by
  induction hp with
  | nil _ => exact .refl
  | @cons x y w i hx h ih =>
    have hi : x i ≠ flipCoord i x i := by simp
    have hd : hammingDist x (flipCoord i x) = 1 := by
      simpa using (hammingDist_flip_of_ne hi).symm
    exact ih.head ⟨(energy_eq_zero.mpr hx).le, (energy_eq_zero.mpr h.start).le,
      fun heq ↦ hi (congrFun heq i), hd.le⟩

open scoped Classical in
/-- Closed ball in the solution graph, using satisfying paths from the specified center. -/
noncomputable def solutionBall (F : Formula n m) (L : ℕ) (x : Assignment n) :
    Finset (Assignment n) :=
  (solutions F univ).filter fun y ↦ ∃ w, SatisfyingPath F univ x y w ∧ w.length ≤ L

theorem mem_solutionBall :
    y ∈ solutionBall F L x ↔ ∃ w, SatisfyingPath F univ x y w ∧ w.length ≤ L := by
  classical
  rw [solutionBall, mem_filter]
  exact and_iff_right_of_imp fun ⟨_, hp, _⟩ ↦ mem_solutions.mpr hp.reverse.start

theorem solutionBall_subset_solutions :
    solutionBall F L x ⊆ solutions F univ := by
  classical
  exact filter_subset _ _

theorem solutionBall_subset_region : solutionBall F L x ⊆ region F 1 0 x := by
  intro y hy
  obtain ⟨_, hp, _⟩ := mem_solutionBall.mp hy
  exact mem_region.mpr ⟨hp.reverse.start, hp.reachable⟩

/-- Any prefix of a path of length at most `L` from the center also has length at
most `L`. The statement starts at an arbitrary intermediate vertex `y`. -/
private theorem staysIn_solutionBall_aux (hp : SatisfyingPath F univ x y a)
    (hq : SatisfyingPath F univ y z b) (hl : a.length + b.length ≤ L) :
    StaysIn (solutionBall F L x) y b := by
  induction hq generalizing a with
  | nil _ => exact mem_solutionBall.mpr ⟨a, hp, by simpa using hl⟩
  | @cons y z w i hy h ih =>
    rw [List.length_cons] at hl
    refine ⟨mem_solutionBall.mpr ⟨a, hp, by omega⟩, ?_⟩
    apply ih (hp.append (.cons i hy (.nil h.start)))
    rw [List.length_append, List.length_singleton]
    omega

theorem staysIn_solutionBall (hp : SatisfyingPath F univ x y a) (hl : a.length ≤ L) :
    StaysIn (solutionBall F L x) x a :=
  staysIn_solutionBall_aux (.nil hp.start) hp (by simpa using hl)

/-- Two vertices in the ball can be joined *inside it* in at most twice its radius. -/
theorem solutionBall_diameter (hy : y ∈ solutionBall F L x) (hz : z ∈ solutionBall F L x) :
    ∃ w, SatisfyingPath F univ y z w ∧ StaysIn (solutionBall F L x) y w ∧ w.length ≤ 2 * L := by
  obtain ⟨a, ha, hla⟩ := mem_solutionBall.mp hy
  obtain ⟨b, hb, hlb⟩ := mem_solutionBall.mp hz
  have hya := (staysIn_solutionBall ha hla).reverse ha
  refine ⟨a.reverse ++ b, ha.reverse.append hb,
    hya.append (staysIn_solutionBall hb hlb) ha.reverse, ?_⟩
  rw [List.length_append, List.length_reverse, two_mul]
  exact Nat.add_le_add hla hlb


private theorem exists_center_of_average {X : Type*} {S : Finset X}
    (hs : S.Nonempty) (f : X → ℝ) {q : ℝ}
    (h : q ≤ (∑ x ∈ S, f x) / (S.card : ℝ) ^ 2) :
    ∃ x ∈ S, q * (S.card : ℝ) ≤ f x := by
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hle := (le_div_iff₀ (pow_pos hpos 2)).mp h
  by_contra! hbad
  have hlt : ∑ x ∈ S, f x < ∑ _x ∈ S, q * (S.card : ℝ) :=
    sum_lt_sum_of_nonempty hs hbad
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ q, mul_assoc, ← pow_two] at hlt
  exact hlt.not_ge hle

/-- Averaging over the first endpoint gives a center with a ball at least as
massive as the algorithm's success probability on a uniform pair. The probability
`p x y` already averages over the algorithm's random bits for the fixed pair. -/
theorem solutionBall_mass_of_pair_success (hs : (solutions F univ).Nonempty)
    (p : Assignment n → Assignment n → ℝ)
    (hp : ∀ x ∈ solutions F univ, ∀ y ∈ solutions F univ, p x y ∈ Set.Icc (0 : ℝ) 1)
    (hok : ∀ x ∈ solutions F univ, ∀ y ∈ solutions F univ, 0 < p x y →
      ∃ w, SatisfyingPath F univ x y w ∧ w.length ≤ L) {q : ℝ}
    (havg : q ≤ (∑ x ∈ solutions F univ, ∑ y ∈ solutions F univ, p x y) /
      ((solutions F univ).card : ℝ) ^ 2) :
    ∃ x ∈ solutions F univ, q ≤ (solutionBall F L x).card / ((solutions F univ).card : ℝ) := by
  obtain ⟨x, hx, hmass⟩ := exists_center_of_average hs
    (fun x ↦ ∑ y ∈ solutions F univ, p x y) havg
  have hpos : 0 < ((solutions F univ).card : ℝ) := by exact_mod_cast card_pos.mpr hs
  refine ⟨x, hx, (le_div_iff₀ hpos).mpr (hmass.trans ?_)⟩
  calc
    _ ≤ ∑ y ∈ solutions F univ, if y ∈ solutionBall F L x then (1 : ℝ) else 0 := by
      refine sum_le_sum fun y hy ↦ ?_
      split
      · exact (hp x hx y hy).2
      · rename_i hnot
        exact le_of_not_gt fun h ↦ hnot (mem_solutionBall.mpr (hok x hx y hy h))
    _ = _ := by
      rw [sum_ite_mem, inter_eq_right.mpr solutionBall_subset_solutions]
      simp

/-- The giant component implication of Theorem 1.1 for any fixed satisfiable formula.
A single component contains a set of the required mass and internal diameter at most `2L`. -/
theorem giantComponent_of_pair_success (_hn : 0 < n) (hs : (solutions F univ).Nonempty)
    (p : Assignment n → Assignment n → ℝ)
    (hp : ∀ x ∈ solutions F univ, ∀ y ∈ solutions F univ, p x y ∈ Set.Icc (0 : ℝ) 1)
    (hok : ∀ x ∈ solutions F univ, ∀ y ∈ solutions F univ, 0 < p x y →
      ∃ w, SatisfyingPath F univ x y w ∧ w.length ≤ L)
    (havg : 1 - 1 / (n : ℝ) ≤ (∑ x ∈ solutions F univ, ∑ y ∈ solutions F univ, p x y) /
      ((solutions F univ).card : ℝ) ^ 2) :
    ∃ x ∈ solutions F univ,
      1 - 1 / (n : ℝ) ≤ (solutionBall F L x).card / ((solutions F univ).card : ℝ) ∧
      solutionBall F L x ⊆ region F 1 0 x ∧
      ∀ y ∈ solutionBall F L x, ∀ z ∈ solutionBall F L x,
        ∃ w, SatisfyingPath F univ y z w ∧ StaysIn (solutionBall F L x) y w ∧
          w.length ≤ 2 * L := by
  obtain ⟨x, hx, hm⟩ := solutionBall_mass_of_pair_success hs p hp hok havg
  exact ⟨x, hx, hm, solutionBall_subset_region,
    fun _ hy _ hz ↦ solutionBall_diameter hy hz⟩


/-- Joint witness for the averaging argument. On a binary clause, an algorithm may
deliberately fail for one first endpoint and route through a common repair target for
the others. The successful pairs include distinct endpoints. -/
theorem giantComponent_witness :
    ∃ (F : Formula 2 1) (p : Assignment 2 → Assignment 2 → ℝ),
      (∀ j, (F j).vars.card = 2) ∧
      (∃ x ∈ solutions F univ, ∃ y ∈ solutions F univ, x ≠ y ∧ p x y = 0 ∧ p y x = 1) ∧
      (∀ x ∈ solutions F univ, ∀ y ∈ solutions F univ, p x y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ solutions F univ, ∀ y ∈ solutions F univ, 0 < p x y →
        ∃ w, SatisfyingPath F univ x y w ∧ w.length ≤ 4) ∧
      1 - 1 / (2 : ℝ) ≤ (∑ x ∈ solutions F univ, ∑ y ∈ solutions F univ, p x y) /
        ((solutions F univ).card : ℝ) ^ 2 := by
  obtain ⟨F, x, y, t, hk, _, hr, hy, _, _, hxy, _⟩ := findPath_witness
  have hne : x ≠ y := by
    intro heq
    rw [heq, hammingDist_self] at hxy
    contradiction
  have hx := mem_solutions.mpr hr.isRepair.initial
  have hy' := mem_solutions.mpr hy
  let p : Assignment 2 → Assignment 2 → ℝ := fun z _ ↦ 1 - if z = x then 1 else 0
  refine ⟨F, p, hk, ⟨x, hx, y, hy', hne, by simp [p], by simp [p, hne.symm]⟩, ?_, ?_, ?_⟩
  · intro z _ _ _
    unfold p
    split <;> norm_num
  · intro u hu v hv _
    obtain ⟨w, _, hp, _, hl⟩ := findPath_correct hr.isRepair
      (mem_solutions.mp hu) (mem_solutions.mp hv) (agreesOutside_univ u x) (agreesOutside_univ v x)
    exact ⟨w, hp, by simpa using hl⟩
  · have hcard : 1 < (solutions F univ).card := one_lt_card.mpr ⟨x, hx, y, hy', hne⟩
    have htwo : 2 ≤ ((solutions F univ).card : ℝ) :=
      by exact_mod_cast (show 2 ≤ (solutions F univ).card by omega)
    apply (le_div_iff₀ (by positivity : 0 < ((solutions F univ).card : ℝ) ^ 2)).mpr
    simp only [p, sum_const, nsmul_eq_mul, ← mul_sum, sum_sub_distrib]
    simp only [sum_ite_eq', ite_eq_left hx, mul_one]
    nlinarith

end

end Papers.arxiv_2611_05981
