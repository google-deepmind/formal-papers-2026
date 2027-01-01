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

public import Papers.arxiv_2611_05981.RepairAvoidRoot
public import Papers.arxiv_2611_05981.RepairHighRoots
public import Papers.arxiv_2611_05981.TreeCycle
public import Papers.arxiv_2611_05981.TreeDense
public import Papers.arxiv_2611_05981.ForwardForcingSmall

/-!
# Cyclic neighborhoods of the one-true subformula
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

noncomputable section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

open Filter Augmentation ConnectEvents Spread ProbabilityTheory

variable {r : ℕ}

private theorem retained_count (d : FormulaDraw n k m) (U : Finset (Fin n)) :
    (Papers.arxiv_2611_05981.retained (drawFormula d) U).card =
      (bag d).countP (fun c ↦ (drawClause c).vars ⊆ U) := by
  rw [countP_bag]
  congr 1
  ext i
  rw [mem_retained, mem_filter]
  exact iff_of_eq (by simp [drawFormula])

private theorem root_cover (d : FormulaDraw n k m) (z : Assignment n) (r : ℕ) :
    (∑ v, rootRisk r z v (bag d)) ≤ highTotal r z (bag d) +
      (denseRoots (drawFormula d) k (ballBound k (k ^ 4) (r + 1))).card := by
  classical
  let e := indexed (bag d)
  let G := drawFormula e
  let I := forcing G univ z
  let H := high G I (r + 1) (k ^ 4)
  let A := denseRoots (drawFormula d) k (ballBound k (k ^ 4) (r + 1))
  have hw (j : Fin (bag d).toList.length) : (G j).vars.card = k :=
    (mem_powersetCard.mp (e j).1.property).2
  have h : ∀ v, rootRisk r z v (bag d) ≤ if v ∈ H ∪ A then (1 : ℝ) else 0 := by
    intro v
    split
    · exact (rootRisk_mem _ _ _ _).2
    next hv =>
      have hh : v ∉ H := fun h ↦ hv (mem_union_left _ h)
      have hloc : LocallyTreeStructured G I (r + 1) (k ^ 4) v := by
        constructor
        · by_contra hc
          have hd := cyclic_ball_dense_in hw v hc
          rw [retained_count, bag_indexed, ← retained_count] at hd
          exact hv (mem_union_right _ (mem_denseRoots.mpr
            ⟨_, root_mem_ball _ _ _, small_ball_of_not_high (fun j ↦ (hw j).le) hh, hd⟩))
        · intro u hu
          exact le_of_not_gt fun ht ↦ hh (mem_filter.mpr ⟨mem_univ _, u, hu, ht⟩)
      unfold rootRisk
      dsimp only
      exact (ite_eq_left hloc).le
  have hs := sum_le_sum (s := univ) fun v _ ↦ h v
  rw [sum_boole, filter_mem_eq_inter, univ_inter] at hs
  refine hs.trans ?_
  change ((H ∪ A).card : ℝ) ≤ (H.card : ℝ) + A.card
  exact_mod_cast card_union_le H A

/-- Fixed-width cost, uniform over the variable count. -/
@[expose] def cycleCost (k r : ℕ) :=
  let B := ballBound k (k ^ 4) (r + 1)
  ((B : ℝ) + 1) * Real.exp (2 ^ k * (B : ℝ) ^ k) * B

private theorem fixed_roots (hk : 2 ≤ k) (hkn : k ≤ n) (z : Assignment n) (r j : ℕ) :
    fixedMass (clauseWeight hkn) (fun S ↦ ∑ v, rootRisk r z v S) j ≤
      fixedMass (clauseWeight hkn) (highTotal r z) j + cycleCost k r + j / (2 : ℝ) ^ k := by
  let B := ballBound k (k ^ 4) (r + 1)
  have hd : (∑ d : FormulaDraw n k j,
      drawMass hkn d * (denseRoots (drawFormula d) k B).card) ≤
        cycleCost k r + j / (2 : ℝ) ^ k := by
    by_cases hj : j ≤ 2 ^ k * n
    · exact ((drawMass_independentUniformScopes hkn).denseRoots_mean_le
        (by omega) hkn hj B).trans (le_add_of_nonneg_right (by positivity))
    · have hn : (n : ℝ) ≤ j / (2 : ℝ) ^ k := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact_mod_cast (le_of_not_ge hj)
      have he : (n : ℝ) = ∑ d : FormulaDraw n k j, drawMass hkn d * n := by
        rw [← sum_mul, sum_drawMass, one_mul]
      refine le_trans ?_ (hn.trans (le_add_of_nonneg_left (by unfold cycleCost; positivity)))
      rw [he]
      exact sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_univ _ |>.trans (card_fin n).le)) (drawMass_pos hkn d).le
  rw [fixedMass_draw, fixedMass_draw, add_assoc]
  refine le_trans ?_ (add_le_add le_rfl hd)
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (root_cover d z r) (drawMass_pos hkn d).le

private theorem count_total (m : ℕ) : HasSum (fun j : ℕ ↦ (poissonMeasure m).real {j}) 1 := by
  simp only [poissonMeasure_real_singleton]
  exact hasSum_one_poissonMeasure m

private theorem count_first (m k : ℕ) :
    HasSum (fun j : ℕ ↦ (poissonMeasure m).real {j} * ((j : ℝ) / 2 ^ k))
      ((m : ℝ) / 2 ^ k) := by
  simpa only [poissonMeasure_real_singleton, NNReal.coe_natCast, ForwardForcing.countMass,
    one_pow, sub_self, mul_zero, Real.exp_zero, mul_one, one_mul, mul_div_assoc] using
    (ForwardForcing.count_pgf_moment m 1).div_const ((2 : ℝ) ^ k)

private theorem bounded_sum (hkn : k ≤ n) (m : ℕ)
    {g : Multiset (RandomClause n k) → ℝ} (h : ∀ S, g S ∈ Set.Icc (0 : ℝ) n) :
    HasSum (fun j : ℕ ↦ (poissonMeasure m).real {j} * fixedMass (clauseWeight hkn) g j)
      (poissonMass (clauseWeight hkn) g m) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le ?_ ?_ ((count_total m).mul_right (n : ℝ)).summable
  · intro j
    rw [fixedMass_draw]
    exact mul_nonneg (by positivity)
      (sum_nonneg fun d _ ↦ mul_nonneg (drawMass_pos hkn d).le (h _).1)
  · intro j
    rw [fixedMass_draw]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply le_trans (b := ∑ d : FormulaDraw n k j, drawMass hkn d * n)
    · exact sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (h _).2 (drawMass_pos hkn d).le
    rw [← sum_mul, sum_drawMass, one_mul]

/-- Counting possible cycles on the full draw suffices. For more than `2^k n`
occurrences, the first Poisson moment pays for the entire set of roots. -/
theorem root_risk_le (hk : 2 ≤ k) (hkn : k ≤ n) (m r : ℕ) (z : Assignment n) :
    poissonMass (clauseWeight hkn) (fun S ↦ ∑ v, rootRisk r z v S) m ≤
      poissonMass (clauseWeight hkn) (highTotal r z) m + cycleCost k r + m / (2 : ℝ) ^ k := by
  have hh : ∀ S, highTotal (k := k) r z S ∈ Set.Icc (0 : ℝ) n := by
    intro S
    unfold highTotal
    exact ⟨by positivity, Nat.cast_le.mpr ((card_le_univ _).trans (card_fin n).le)⟩
  have hs (S : Multiset (RandomClause n k)) : (∑ v, rootRisk r z v S) ∈ Set.Icc (0 : ℝ) n := by
    refine ⟨sum_nonneg fun v _ ↦ (rootRisk_mem _ _ _ _).1, ?_⟩
    simpa using sum_le_sum (s := univ) fun v _ ↦ (rootRisk_mem r z v S).2
  have hc := ((count_total m).mul_right (cycleCost k r))
  rw [one_mul] at hc
  refine hasSum_le ?_ (bounded_sum hkn m hs)
    (((bounded_sum hkn m hh).add hc).add (count_first m k))
  intro j
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (fixed_roots hk hkn z r j) (by positivity)

end

end

end Papers.arxiv_2611_05981.LocalRepair
