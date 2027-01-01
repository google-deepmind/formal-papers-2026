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

public import Papers.arxiv_2611_05981.ConnectivityComparison
public import Papers.arxiv_2611_05981.ConnectivityUnforced
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Joint witnesses for the two local inputs to Theorem 1.1

At small forcing intensity a fixed root is already unforced with probability
at least `31/32`. Its singleton is a complete tree at every depth, giving
the one-sided comparison at the required precision. With one sampled clause
per variable this estimate and the local flow construction hold together.
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

open Finset Filter Augmentation ConnectEvents Escape LocalRepair ForwardForcing

variable {n k m : ℕ}

private theorem singleton_tree (hl : 1 ≤ Real.log k ^ 6) (r : ℕ) (z : Assignment n)
    (v : Fin n) (S : Multiset (RandomClause n k))
    (h : ¬∃ c ∈ alive S z, Forces (drawClause c) z v) :
    treeExists r z v S := by
  let d := indexed S
  let U := inner d (forcing (drawFormula d) univ z) r v
  have hu : v ∈ U := root_mem_ball _ _ _
  have hv : v ∉ forcedVars z S := by
    intro hv
    obtain ⟨c, hc, hf⟩ := mem_forcedVars.mp hv
    exact h ⟨c, Multiset.mem_filter.mpr ⟨hc, hf.symm ▸ singleton_nonempty _⟩, hf⟩
  have hd : AvailableRoots (drawFormula d) univ z k Uᶜ (forcedVars z S) := by
    apply available_unforced hl
    intro i j _ hf
    exact mem_forcedVars.mpr ⟨d j, (indexed_mem _ _).mpr ⟨j, mem_univ _, rfl⟩, hf⟩
  obtain ⟨T, hr, hc, hs, hb⟩ := hd v (by simp [hu, hv])
  exact ⟨T, hr, hc, hs, fun i hi ↦ by simpa using disjoint_left.mp hb hi⟩

private theorem tree_probability (hk : 1 ≤ k) (hl : 1 ≤ Real.log k ^ 6)
    (hkn : k ≤ n) (m r : ℕ) (z : Assignment n) (v : Fin n) :
    Real.exp (-forcingMean n k m) ≤ risk hkn m (treeExists r z v) := by
  classical
  have hp := mul_le_mul_of_nonneg_left (forceMass_le hk hkn z v) (Nat.cast_nonneg m)
  have hn : 0 < n := hk.trans hkn
  have hμ : m * forceMass hkn z v ≤ forcingMean n k m := by
    refine hp.trans_eq ?_
    unfold forcingMean
    field_simp
  refine (Real.exp_monotone (neg_le_neg hμ)).trans ?_
  rw [← neg_mul, ← unforced_probability, risk_eq]
  let G := fun _ : Unit ↦ fun S : Multiset (RandomClause n k) ↦
    if treeExists r z v S then (1 : ℝ) else 0
  have hg (i : Unit) (S) : G i S ∈ Set.Icc (0 : ℝ) 1 := by unfold G; split <;> simp
  refine (poissonMass_union hkn m (fun S ↦ unforced_marked.unit (alive S z) z v)
    hg ?_).trans_eq ?_
  · intro S
    simp only [G, Fintype.sum_unique, unforcedScore]
    split
    · split <;> simp
    · next h => rw [ite_eq_left (singleton_tree hl r z v S h)]
  · simp [G]

private theorem smallMass_le_one {μ L : ℝ} (hμ : 0 ≤ μ) (r : ℕ) :
    smallMass (tree k μ r) L ≤ 1 := by
  classical
  have h := tree_moments k hμ r
  let T := tree k μ r
  let f := fun x ↦ if small L (T.select x) then T.mass x else 0
  have h0 (x) : 0 ≤ f x := by
    unfold f
    split
    exacts [h.nonneg _, le_rfl]
  have h1 (x) : f x ≤ T.mass x := by
    unfold f
    split
    exacts [le_rfl, h.nonneg _]
  exact hasSum_le h1 (h.total.summable.of_nonneg_of_le h0 h1).hasSum h.total

/-- Small forcing intensities give an unconditional finite-root comparison. -/
theorem comparison_of_small_mean (hk : 1 ≤ k) (hl : 1 ≤ Real.log k ^ 6)
    (hkn : k ≤ n) (hm : forcingMean n k m ≤ 1 / 32) : ForwardComparison hkn m := by
  intro r _ z v
  have hp : 0 ≤ forcingMean n k m := by unfold forcingMean; positivity
  refine (smallMass_le_one hp r).trans ?_
  linarith only [hm, Real.add_one_le_exp (-forcingMean n k m),
    tree_probability hk hl hkn m r z v]

private theorem width_growth (hk : 8 ≤ k) : 32 * (k : ℝ) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (8 : ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ, Nat.cast_succ]
    linarith only [h1, ih]

/-- One clause per variable gives positive joint witnesses, simultaneously
for every degree cutoff and every sufficiently large width and dimension. -/
theorem eventual_joint :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (D : ℕ),
      1 ≤ n ∧ (n : ℝ) / n ≤ connectivityDensity k 1 ∧
        FlowInput hkn n D ∧ ForwardComparison hkn n := by
  filter_upwards [ForcingDrift.eventually_large, eventually_ge_atTop 8,
    unforced_density_le, eventual_unforced_flow] with k hlarge hk hd hf
  have h1 : 1 ≤ Real.log k := by linarith only [hlarge.hl]
  have h2 : 1 ≤ Real.log k - 10 * Real.log (Real.log k) := by
    linarith only [hlarge.hl, hlarge.hbl]
  have hu : 1 ≤ unforcedDensity k := by
    rw [unforcedDensity, le_div_iff₀ hlarge.kpos]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
    linarith only [width_growth hk, Nat.cast_nonneg (α := ℝ) k]
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro hkn D
  have he : (n : ℝ) / n = 1 := div_self (by positivity)
  refine ⟨hn, he.le.trans (hu.trans hd), hf n hkn n D (he.le.trans hu),
    comparison_of_small_mean (by omega) (one_le_pow₀ h1) hkn ?_⟩
  rw [forcingMean, he, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [width_growth hk]

end

end Papers.arxiv_2611_05981.Connectivity
