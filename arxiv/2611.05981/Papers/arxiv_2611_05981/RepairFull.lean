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
public import Papers.arxiv_2611_05981.ExploreComparison

/-!
# Complete forcing trees and local repair throughout the repair density range

We use the signed Poisson draw of mean `m` from Section 7. Its forcing mean
is `forcingMean n k m`. The probability estimate holds for each fixed assignment,
simultaneously for every subformula and every allowed forbidden set.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Filter Augmentation ConnectEvents Connectivity

/-- Packing with the failure exponent of Lemma 3.3. -/
theorem eventual_packing :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k → PackingBound hkn m := by
  filter_upwards [eventual_packing_of_comparison, eventual_forward_comparison] with k hp hc
  filter_upwards [hp, hc] with n hp' hc'
  exact fun hkn m hm ↦ hp' hkn m hm (hc' hkn m hm)

/-- In every subformula, at least half of the variables root small complete
trees avoiding the prescribed set. Subformulas select individual occurrences. -/
@[expose] def SimultaneousAvoidance {n k : ℕ} (z : Assignment n)
    (S : Multiset (RandomClause n k)) : Prop :=
  ∀ (I : Finset (Fin S.toList.length)) (B : Finset (Fin n)),
    (B.card : ℝ) ≤ n / (16 * (k : ℝ) ^ (2 * ⌈Real.log k ^ 6⌉₊)) →
    ∃ U : Finset (Fin n), (n : ℝ) / 2 ≤ U.card ∧
      ∀ v ∈ U, ∃ T : ForcingTree (drawFormula (indexed S)) I z,
        T.root = v ∧ T.Complete ∧ (T.vars.card : ℝ) ≤ Real.log k ^ 6 ∧ Disjoint T.vars B

/-- Lemma 3.3 for the signed Poisson draw used in the repair argument.
The choice of the subformula and the forbidden set may depend on the draw. -/
theorem eventual_avoidance :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k → ∀ z : Assignment n,
        risk hkn m (fun S ↦ ¬SimultaneousAvoidance z S) ≤
          Real.exp (-(n : ℝ) / (32 * (k : ℝ) ^ (8 * ⌈Real.log k ^ 6⌉₊))) := by
  filter_upwards [eventual_packing] with k hp
  filter_upwards [hp] with n hp'
  intro hkn m hm z
  exact (risk_mono (fun _ h ht ↦ h (TreePacking.avoid_all ht))).trans (hp' hkn m hm z)

/-- Repair failure bound of Lemma 7.4, uniform in the initial assignment,
number of walk steps, degree cutoff and regularity tolerance. -/
theorem eventual_repair :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k → ∀ (z : Assignment n) (t D : ℕ) (η : ℝ),
      poissonMass (clauseWeight hkn)
        (repairFailureRate t (repairScale k) (Spread.regularSet n k D (repairScale k) η)
          (rule k) z) m ≤ Real.exp (-(repairScale k ^ 8) * n) := by
  filter_upwards [eventual_repair_of_packing, eventual_packing] with k hr hp
  filter_upwards [hr, hp] with n hr' hp'
  exact fun hkn m hm ↦ hr' hkn m hm (hp' hkn m hm)

/-- Both bounds of Lemma 7.13 for the original fixed-size draw. -/
theorem eventual_local :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ,
      (m : ℝ) / n ≤ repairDensity k → LocalLaw hkn m (repairScale k) := by
  filter_upwards [eventual_local_of_comparison, eventual_forward_comparison] with k hl hc
  filter_upwards [hl, hc] with n hl' hc'
  obtain ⟨hkn, h⟩ := hl'
  exact ⟨hkn, fun m hm ↦ h m hm (hc' hkn m hm)⟩

end

end Papers.arxiv_2611_05981.LocalRepair
