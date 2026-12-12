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

public import Papers.arxiv_2611_05981.ConnectAsymptotic
public import Papers.arxiv_2611_05981.ConnectivityDensity
public import Papers.arxiv_2611_05981.ExceptionReduction
public import Papers.arxiv_2611_05981.OriginalProximity
public import Papers.arxiv_2611_05981.OriginalRegularity
public import Papers.arxiv_2611_05981.ScheduleTail
public import Papers.arxiv_2611_05981.TreeConcentration
public import Papers.arxiv_2611_05981.WeightedOverlap
import Mathlib.Tactic.Linarith

/-!
# Reduction for Theorem 1.1

We combine the estimates of Section 7 at the paper's parameter choices. The
remaining four estimates appear explicitly in `Inputs`. The
critical constant is a parameter, and the choice of repair rule is left open.
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

open Filter Finset Augmentation ConnectEvents Spread

noncomputable section

variable {n k m b T D : ℕ}

/-- Repair scale from Section 7. The branch below width two is unused. -/
@[expose] def repairScale (k : ℕ) : ℝ :=
  if 2 ≤ k then ((k : ℝ) ^ (100 * ⌈Real.log k ^ 6⌉₊))⁻¹ else 0

/-- Fraction of roots allowed to violate the local tree condition. -/
@[expose] def treeTolerance (k : ℕ) : ℝ :=
  if 2 ≤ k then Real.log k ^ 10 / (64 * k) else 0

/-- Width-dependent choice of the regular set in the transfer argument. -/
@[expose] def regular (n k D : ℕ) : Set (Multiset (RandomClause n k)) :=
  regularSet n k D (repairScale k) (treeTolerance k)

theorem repairScale_bounds (hk : 2 ≤ k) :
    0 < repairScale k ∧ repairScale k ≤ 1 / (k : ℝ) ∧ repairScale k < 1 := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have he := Nat.ceil_pos.mpr (pow_pos (Real.log_pos hk') 6)
  rw [repairScale, ite_eq_left hk, one_div]
  have hp : 0 < (k : ℝ) := by positivity
  have ht := le_self_pow₀ hk'.le (show 100 * ⌈Real.log k ^ 6⌉₊ ≠ 0 by omega)
  exact ⟨by positivity, inv_anti₀ hp ht,
    inv_lt_one_of_one_lt₀ (hk'.trans_le ht)⟩

/-- The four estimates still needed, at a fixed instance. The first
and last can exploit their respective (larger) ranges of clause densities. -/
structure Inputs (hkn : k ≤ n) (m T D : ℕ) (R : RepairRule n k) : Prop where
  overlap : (m : ℝ) / n ≤ countDensity k → Weighted.OverlapBound hkn m
  trees : TreeMean hkn D (treeTolerance k)
  escape : ∀ z, poissonMass (clauseWeight hkn)
    (shortRate (T * n) k D (repairScale k) (treeTolerance k) z) m ≤
      Real.exp (-4 * repairScale k ^ 10 * n)
  repairs : (m : ℝ) / n ≤ repairDensity k → ∀ z, poissonMass (clauseWeight hkn)
    (repairFailureRate (T * n) (repairScale k) (regular n k D) R z) m ≤
      Real.exp (-(repairScale k ^ 8) * n)

theorem double_draw_size (hn : 0 < n) (hα : (m : ℝ) / n ≤ 2 ^ k / 512) :
    m + m ≤ 2 ^ k * n := by
  have h := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp hα
  have h' : (m : ℝ) + m ≤ 2 ^ k * (n : ℝ) := by
    linarith [show (0 : ℝ) ≤ 2 ^ k * (n : ℝ) by positivity]
  exact_mod_cast h'

open scoped Classical in
/-- Discharge regularity, proximity and exceptional-clause estimates using the
tree, escape and repair inputs. -/
theorem Inputs.bounds {hkn : k ≤ n} {R : RepairRule n k} (h : Inputs hkn m T D R)
    (hk : 16 ≤ k) (hm : m + m ≤ 2 ^ k * n) (hα : (m : ℝ) / n ≤ repairDensity k)
    (hb : blockCount (scale k) (repairScale k) T ≤ b) (hn : b ≤ n)
    (ht : TreeMean hkn D (treeTolerance k) →
      (∑ d : FormulaDraw n k (m + m) with
        ¬LocalTreeStructure (drawFormula d) k D (treeTolerance k), drawMass hkn d) ≤
          1 / (2 * (n : ℝ) ^ 4)) :
    (walkEvents b (T * n) (repairScale k) (regular n k D) R).Bounds hkn m (repairScale k) := by
  obtain ⟨hρ, hρk, hρ'⟩ := repairScale_bounds (k := k) (by omega)
  have hr : repairScale k ^ 2 * n / 8 ≤ (n : ℝ) / 4 := by
    have hsq := pow_le_one₀ hρ.le hρ'.le (n := 2)
    linarith [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
      Nat.cast_nonneg (α := ℝ) n]
  refine bounds_of_fixed_start hkn _ R ?_ ?_ ?_ (h.repairs hα)
  · refine original_regularity hk hkn hm _ ?_ (ht h.trees)
    simp only [walkEvents, regular, repairScale, ite_eq_left (show 2 ≤ k by omega)]
  · exact original_proximity hkn (scale_pos (by omega)) hρ T hb hn _ rfl
      (fun B ↦ exploration_tail (by omega) hkn hm hr B (T * n))
  · exact fun z ↦ exceptionRate_of_escape hk hkn (by omega) hρ hρk z (h.escape z)

/-- The linear path budget for the two walks and all interpolating paths. -/
@[expose] def budget (n m T b : ℕ) : ℕ :=
  if m = 0 then n else (2 * T + 2 * b) * n

/-- Probability of the joint good event that certifies a path, conditional on
the input formula and endpoints. The empty formula uses the direct path. -/
@[expose] def certified (hkn : k ≤ n) (b T D : ℕ) (R : RepairRule n k)
    (d : FormulaDraw n k m) : Assignment n → Assignment n → ℝ :=
  if m = 0 then fun _ _ ↦ 1
  else (walkEvents b (T * n) (repairScale k) (regular n k D) R).success hkn d

open scoped Classical in
/-- The parameter and error estimates are uniform in the number of clauses.
Only positive numbers of clauses require the four estimates from `Inputs`. -/
theorem eventual_connectivity_reduction {γ : ℝ} (hγ : γ ≤ 1) :
    ∀ᶠ k : ℕ in atTop, ∀ T : ℕ, ∃ b : ℕ, 0 < b ∧ ∀ D : ℕ,
      ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, (m : ℝ) / n ≤ connectivityDensity k γ →
        ∀ R : RepairRule n k, (1 ≤ m → Inputs hkn m T D R) →
          1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
            Typical (drawFormula d) (certified hkn b T D R d) (budget n m T b), drawMass hkn d := by
  filter_upwards [eventual_density hγ, eventual_connectBound, eventually_ge_atTop 16]
    with k hd herr hk
  obtain ⟨hρ, _, hρ'⟩ := repairScale_bounds (k := k) (by omega)
  let b := blockCount (scale k) (repairScale k)
  intro T
  have hb : 0 < b T := blockCount_pos (scale_pos (by omega)) hρ T
  refine ⟨b T, hb, ?_⟩
  intro D
  have hη : 0 < treeTolerance k := by
    have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    rw [treeTolerance, ite_eq_left (show 2 ≤ k by omega)]
    exact div_pos (pow_pos (Real.log_pos hk') _) (by positivity)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (b T), herr (b T) hb,
    tree_failure_of_mean (k := k) (by omega) D hη] with n hkn hn he ht
  refine ⟨hkn, ?_⟩
  intro m hα R h
  by_cases hm : m = 0
  · subst m
    simp only [certified, budget, ↓reduceIte, typical_empty_probability (show 0 < n by omega)]
    exact sub_le_self _ (by positivity)
  have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have hm2 := double_draw_size (by omega) (hα.trans hd.1)
  have hbk := (h hm').bounds hk hm2 (hα.trans hd.2.1) (b := b T) le_rfl hn
    (fun hmean ↦ ht hkn hmean _ hm2)
  have herror : connectBound n k m (b T) (repairScale k) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    rw [repairScale, ite_eq_left (show 2 ≤ k by omega)]
    exact he m (by omega)
  simpa only [certified, budget, ite_eq_right hm, add_mul, mul_assoc] using
    typical_of_walk_bounds (by omega) hkn hm' (hα.trans hd.1) hb hρ hρ'
      _ _ hbk (Weighted.cutoff_of_overlap hk hkn ((h hm').overlap (hα.trans hd.2.2))) herror

end

end

end Papers.arxiv_2611_05981.Connectivity
