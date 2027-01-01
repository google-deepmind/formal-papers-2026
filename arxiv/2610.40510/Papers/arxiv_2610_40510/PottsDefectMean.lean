module

/-
Formalization of Lemma 4.12 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsDefect
public import Papers.arxiv_2610_40510.PottsFreeEnergyUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging the entropy bound

Simplicity has probability bounded below along the admissible sizes. We may thus
discard nonsimple pairings at the cost of a size-independent factor in the bound
for the smoothing error.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open Finset Filter Topology
open scoped Finset Papers.arxiv_2610_40510

variable {q n d : ℕ} {β t M R : ℝ}

lemma pairing_ratio (hd : 3 ≤ d) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n in admissibleFilter d,
      0 < (#(simplePairingsFinset d n) : ℝ) ∧
      (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) ≤ R * #(simplePairingsFinset d n) := by
  obtain ⟨c, hc, h⟩ := simplicity_prob_lower hd
  refine ⟨c⁻¹, by positivity, ?_⟩
  filter_upwards [(eventually_inf_principal.mpr h : ∀ᶠ n in admissibleFilter d, _)] with n hs
  rw [simplicity_prob_eq_card_ratio] at hs
  have hM : 0 < (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) := by
    by_contra! he
    rw [le_antisymm he (Nat.cast_nonneg _), div_zero] at hs
    exact hc.not_ge hs
  have he := (le_div_iff₀ hM).mp hs
  exact ⟨(mul_pos hc hM).trans_le he, (le_inv_mul_iff₀ hc).mpr he⟩

private lemma mean_defect (hd : 1 ≤ d) (hn : 1 ≤ n) (hq : 2 ≤ q) (hS : Even (d * n))
    (hb : 0 < β) (hb1 : β ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1)
    (hst : stirlingError d n q / n ≤ 1) (hM : 0 ≤ M)
    (hm : ∀ (ρ : Fin q → ℝ) Q, IsEdgeMarginal ρ Q → |loss d β ρ Q| ≤ M)
    (hs : 0 < (#(simplePairingsFinset d n) : ℝ))
    (hr : (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) ≤
      R * #(simplePairingsFinset d n)) :
    mean (d := d) (n := n) (defect q β t) ≤ R * tailCost d q β M t := by
  let A := SimpleGraph.pairingFinset (RegHalfEdge d n)
  let B := A.filter fun g => ¬ SimpleGraph.IsSimplePairing g
  have htotal := sum_defect hd hn hq hS hb hb1 ht ht1
  rw [← sum_filter_add_sum_filter_not _ SimpleGraph.IsSimplePairing] at htotal
  have htail : ∑ g ∈ B, -defect q β t g ≤ R * #(simplePairingsFinset d n) *
      tailCost d q β M t := by
    refine (sum_le_sum fun g hg => defect_nonsimple hd hn hq hb hb1 ht ht1 hst hm
      (SimpleGraph.mem_pairingFinset.mp (mem_filter.mp hg).1) (mem_filter.mp hg).2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hr)
      (tailCost_nonneg d hq hb hb1 ht ht1 hM)
  rw [sum_neg_distrib] at htail
  rw [mean, inv_mul_le_iff₀ hs, mul_left_comm, ← mul_assoc]
  refine le_trans ?_ htail
  unfold simplePairingsFinset B A
  linarith only [htotal]

private lemma mean_free (d n q : ℕ) (β : ℝ) :
    mean (fun g : RegPairing d n => Real.log (Z q β g) / n) = freeEnergy d n q β := by
  have hsum : ∑ g ∈ simplePairingsFinset d n, Real.log (Z q β g) =
      ∑ g ∈ simplePairingsFinset d n, Real.log (pottsPartitionFn
        (SimpleGraph.pairingToSimpleGraph g) q (β : ℂ)).re := by
    refine sum_congr rfl fun g hg => ?_
    have hs := mem_simple.mp hg
    rw [Z_eq hs.1, pottsPartitionFnPairing_eq_of_isSimplePairing hs]
  rw [freeEnergy, integral_rrgMeasure_eq_avg_simplePairings, mean, ← sum_div, hsum]
  ring

private lemma mean_const_eq (hs : 0 < (#(simplePairingsFinset d n) : ℝ)) (r : ℝ) :
    mean (fun _ : RegPairing d n => r) = r := by
  rw [mean, sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hs.ne']

/-- Fixed-size lower bound. The two `t`-dependent error terms are independent of
`n`, while all other errors tend to zero at fixed `t`. -/
lemma freeEnergy_deficit (hd : 1 ≤ d) (hn : 1 ≤ n) (hq : 2 ≤ q) (hS : Even (d * n))
    (hb : 0 < β) (hb1 : β ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1)
    (hst : stirlingError d n q / n ≤ 1) (hM : 0 ≤ M)
    (hm : ∀ (ρ : Fin q → ℝ) Q, IsEdgeMarginal ρ Q → |loss d β ρ Q| ≤ M)
    (hs : 0 < (#(simplePairingsFinset d n) : ℝ))
    (hr : (#(SimpleGraph.pairingFinset (RegHalfEdge d n)) : ℝ) ≤
      R * #(simplePairingsFinset d n)) :
    (pottsPhi d q (β : ℂ)).re - freeEnergy d n q β ≤
      (R * tailCost d q β M t + q * (t * logBound β t)) +
      (stirlingError d n q / n + scale d q t *
        ((badCount d * logBound β t) / ((d * n : ℕ) : ℝ) + avgLogChange d n q β) +
        mean (d := d) (n := n) (avgError q β)) := by
  have h := mean_mono (d := d) (n := n)
    (fun g hg => defect_simple hd hn hq hb hb1 ht ht1 hg)
  have hsub (F H : RegPairing d n → ℝ) :
      mean (fun g => F g - H g) = mean F - mean H := by
    simp only [mean, sum_sub_distrib, mul_sub]
  rw [hsub, mean_const_eq hs, mean_free, mean_add, mean_add, mean_add,
    mean_const_eq hs, mean_scale, mean_add, mean_const_eq hs] at h
  have hm' := mean_defect hd hn hq hS hb hb1 ht ht1 hst hM hm hs hr
  unfold avgLogChange
  linarith only [h, hm']

end Papers.arxiv_2610_40510.PottsEntropy
