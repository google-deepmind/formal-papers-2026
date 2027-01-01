module

/-
Formalization of Lemma 4.12 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsWeights
public import Papers.arxiv_2610_40510.HardColoringSwitch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Switching estimates on simple pairings

An involution pairs the contributions of valid switches. For every tail there are
only a bounded number of invalid partners. This gives a common estimate for the
log partition function and for the empirical edge profile.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open Finset Filter Topology
open scoped Finset Papers.arxiv_2610_40510

variable {q n d : ℕ} {β : ℝ} {g : RegPairing d n}

lemma mem_simple : g ∈ simplePairingsFinset d n ↔ SimpleGraph.IsSimplePairing g :=
  ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨SimpleGraph.mem_pairingFinset.mpr h.1, h⟩⟩

lemma card_stubs (d n : ℕ) : Fintype.card (RegHalfEdge d n) = d * n := by
  simp [mul_comm]

/-- Uniform expectation on the simple pairings, extended by zero for the empty set. -/
@[expose] noncomputable def mean (F : RegPairing d n → ℝ) : ℝ :=
  (#(simplePairingsFinset d n) : ℝ)⁻¹ * ∑ g ∈ simplePairingsFinset d n, F g

lemma mean_mono {F H : RegPairing d n → ℝ}
    (h : ∀ g, SimpleGraph.IsSimplePairing g → F g ≤ H g) : mean F ≤ mean H :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun g hg => h g (mem_simple.mp hg)) (by positivity)

lemma mean_nonneg {F : RegPairing d n → ℝ}
    (h : ∀ g, SimpleGraph.IsSimplePairing g → 0 ≤ F g) : 0 ≤ mean F :=
  mul_nonneg (by positivity) (sum_nonneg fun g hg => h g (mem_simple.mp hg))

lemma mean_add (F H : RegPairing d n → ℝ) :
    mean (fun g => F g + H g) = mean F + mean H := by
  simp [mean, sum_add_distrib, mul_add]

lemma mean_scale (r : ℝ) (F : RegPairing d n → ℝ) :
    mean (fun g => r * F g) = r * mean F := by
  simp only [mean, ← mul_sum]; ring

lemma mean_const {r : ℝ} (hr : 0 ≤ r) : mean (fun _ : RegPairing d n => r) ≤ r := by
  rw [mean, sum_const, nsmul_eq_mul]
  by_cases h : (#(simplePairingsFinset d n) : ℝ) = 0
  · simpa [h]
  rw [inv_mul_cancel_left₀ h]

/-- Averaging over a uniformly random ordered pair of stubs. -/
@[expose] noncomputable def stubMean (F : RegHalfEdge d n → RegHalfEdge d n → ℝ) : ℝ :=
  (∑ i, ∑ j, F i j) / (((d * n : ℕ) : ℝ) ^ 2)

/-- Upper bound on the number of forbidden partners of a fixed half-edge. -/
@[expose] def badCount (d : ℕ) : ℕ := 3 * d + 2 * d ^ 2

private lemma paired_sum (i j : RegHalfEdge d n) (U : RegPairing d n → ℝ)
    (hpair : ∀ g : RegPairing d n, SimpleGraph.IsSimplePairing g →
      SimpleGraph.IsSimplePairing (switchPairing g i j) → g i ≠ j →
      U g + U (switchPairing g i j) ≤ 0)
    (hbad : ∀ g : RegPairing d n, SimpleGraph.IsSimplePairing g →
      ¬ (SimpleGraph.IsSimplePairing (switchPairing g i j) ∧ g i ≠ j) → U g ≤ 0) :
    ∑ g ∈ simplePairingsFinset d n, U g ≤ 0 := by
  classical
  let P (g : RegPairing d n) := SimpleGraph.IsSimplePairing (switchPairing g i j) ∧ g i ≠ j
  let S := (simplePairingsFinset d n).filter P
  have hmaps (g : RegPairing d n) (hg : g ∈ S) : switchPairing g i j ∈ S := by
    obtain ⟨h, hs, hi⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨mem_simple.mpr hs, ?_, ?_⟩
    · rw [switchPairing_involutive]; exact mem_simple.mp h
    · intro he
      have hf := switchPairing_eq_self_of_apply hs.1 he
      rw [switchPairing_involutive] at hf
      exact hi (by rw [hf]; exact he)
  have heq : ∑ g ∈ S, U (switchPairing g i j) = ∑ g ∈ S, U g :=
    sum_bij' (fun g _ => switchPairing g i j) (fun g _ => switchPairing g i j)
      hmaps hmaps (fun _ _ => switchPairing_involutive _ _ _)
      (fun _ _ => switchPairing_involutive _ _ _) (fun _ _ => rfl)
  rw [← sum_filter_add_sum_filter_not _ P]
  apply add_nonpos
  · have h : ∑ g ∈ S, (U g + U (switchPairing g i j)) ≤ 0 := by
      refine sum_nonpos fun g hg => ?_
      obtain ⟨h, hs, hi⟩ := mem_filter.mp hg
      exact hpair g (mem_simple.mp h) hs hi
    rw [sum_add_distrib, heq] at h
    change ∑ g ∈ S, U g ≤ 0
    linarith
  · exact sum_nonpos fun g hg => hbad g (mem_simple.mp (mem_filter.mp hg).1) (mem_filter.mp hg).2

lemma bad_sum_le (hg : SimpleGraph.IsSimplePairing g) (i : RegHalfEdge d n)
    {L : ℝ} (hL : 0 ≤ L) (W : RegHalfEdge d n → ℝ)
    (hw : ∀ j, W j ≤ L)
    (hz : ∀ j, SimpleGraph.IsSimplePairing (switchPairing g i j) → g i ≠ j → W j ≤ 0) :
    ∑ j, W j ≤ (badCount d : ℝ) * L := by
  classical
  let P (j : RegHalfEdge d n) := j = i ∨ j = g i ∨ j.1 = i.1 ∨
    ¬ SimpleGraph.IsSimplePairing (switchPairing g i j)
  rw [← sum_filter_add_sum_filter_not _ P]
  refine add_le_of_le_of_nonpos ?_ (sum_nonpos fun j hj => ?_)
  · exact (sum_le_sum (fun j _ => hw j)).trans (by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_badSimpleSwitch_le hg i)) hL)
  · have h := (mem_filter.mp hj).2
    simp only [P, not_or, not_not] at h
    exact hz j h.2.2.2 (Ne.symm h.2.1)

/-- A pairwise bound after adding the reverse transition suffices in expectation. -/
lemma switch_average (hd : 1 ≤ d) (hn : 1 ≤ n)
    (A H : RegPairing d n → RegHalfEdge d n → RegHalfEdge d n → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hpair : ∀ g, SimpleGraph.IsSimplePairing g → ∀ i j,
      SimpleGraph.IsSimplePairing (switchPairing g i j) → g i ≠ j →
      A g i j + A (switchPairing g i j) i j ≤ H g i j + H (switchPairing g i j) i j)
    (hmax : ∀ g, SimpleGraph.IsSimplePairing g → ∀ i j, A g i j ≤ H g i j + L) :
    mean (fun g => stubMean (A g)) ≤ mean (fun g => stubMean (H g)) +
      (badCount d : ℝ) * L / ((d * n : ℕ) : ℝ) := by
  classical
  let B (g : RegPairing d n) (i j : RegHalfEdge d n) :=
    if SimpleGraph.IsSimplePairing (switchPairing g i j) ∧ g i ≠ j then 0 else L
  let U (g : RegPairing d n) (i j : RegHalfEdge d n) := A g i j - H g i j - B g i j
  have hu (i j) : ∑ g ∈ simplePairingsFinset d n, U g i j ≤ 0 := by
    refine paired_sum i j _ ?_ ?_
    · intro g hg hs hi
      have h0 (m) : 0 ≤ B m i j := by unfold B; split <;> simp [hL]
      unfold U
      linarith [hpair g hg i j hs hi, h0 g, h0 (switchPairing g i j)]
    · intro g hg hi
      unfold U B; rw [ite_eq_right hi]
      linarith [hmax g hg i j]
  have hU : mean (fun g => stubMean (U g)) ≤ 0 := by
    simp only [mean, stubMean, ← sum_div]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg ?_
      (by positivity))
    rw [sum_comm]
    exact sum_nonpos fun i _ => by rw [sum_comm]; exact sum_nonpos fun j _ => hu i j
  have hB : mean (fun g => stubMean (B g)) ≤ (badCount d : ℝ) * L / ((d * n : ℕ) : ℝ) := by
    refine (mean_mono ?_).trans (mean_const (by positivity))
    intro g hg
    have h (i) : ∑ j, B g i j ≤ (badCount d : ℝ) * L :=
      bad_sum_le hg i hL _ (fun _ => by unfold B; split <;> simp [hL])
        (fun j hs hi => by unfold B; rw [ite_eq_left ⟨hs, hi⟩])
    rw [stubMean]
    refine (div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (sq_nonneg _)).trans ?_
    rw [sum_const, card_univ, card_stubs, nsmul_eq_mul]
    have hp : (0 : ℝ) < ((d * n : ℕ) : ℝ) := by positivity
    exact le_of_eq (by field_simp)
  simp only [U, mean, stubMean, sum_sub_distrib, sub_div, mul_sub] at hU
  unfold mean stubMean at hB ⊢
  linarith

end Papers.arxiv_2610_40510.PottsEntropy
