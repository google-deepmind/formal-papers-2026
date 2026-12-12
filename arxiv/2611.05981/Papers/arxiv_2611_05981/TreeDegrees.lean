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

public import Papers.arxiv_2611_05981.BallSensitivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Roots within range of a high-degree variable

For the mean local tree count in Lemma 7.6, charge a root to the first
high-degree variable reached on a path. In reverse the first step can have
arbitrary degree, and every subsequent step obeys the cutoff.
-/

namespace Papers.arxiv_2611_05981

open Finset

variable {n m k r D : ℕ} {F : Formula n m}

/-- Roots whose factor ball contains a variable of degree greater than `D`. -/
@[expose] public def highRoots (F : Formula n m) (r D : ℕ) : Finset (Fin n) :=
  univ.filter fun v ↦ ∃ u ∈ (factorBall F univ r v).1, D < (incidentClauses F univ u).card

private theorem reverse_from_high {u v : Fin n} (hu : D < (incidentClauses F univ u).card)
    (h : u ∈ variableBall (coVariables F univ) r v) :
    ∃ a, D < (incidentClauses F univ a).card ∧
      ∃ w ∈ insert a (coVariables F univ a), v ∈ variableBall (boundedStep F univ D) r w := by
  induction r generalizing v with
  | zero =>
    rw [variableBall, mem_singleton] at h
    subst v
    exact ⟨u, hu, u, mem_insert_self _ _, root_mem_ball _ _ _⟩
  | succ r ih =>
    rw [variableBall, mem_insert] at h
    rcases h with rfl | h
    · exact ⟨u, hu, u, mem_insert_self _ _, root_mem_ball _ _ _⟩
    obtain ⟨z, hz, h⟩ := mem_biUnion.mp h
    rcases lt_or_ge D (incidentClauses F univ z).card with hd | hd
    · exact ⟨z, hd, v, mem_insert_of_mem (coVariables_symm hz), root_mem_ball _ _ _⟩
    obtain ⟨a, ha, w, hw, hz'⟩ := ih h
    refine ⟨a, ha, w, hw, ball_extend hz' ?_⟩
    rw [boundedStep, ite_eq_left hd]
    exact coVariables_symm hz

/-- Bound the number of affected roots by the sum over high-degree variables. -/
public theorem highRoots_card (hw : ∀ j, (F j).vars.card ≤ k) (r D : ℕ) :
    (highRoots F r D).card ≤ ∑ u : Fin n, if D < (incidentClauses F univ u).card then
      (1 + k * (incidentClauses F univ u).card) * ballBound k D r else 0 := by
  let H := univ.filter fun u ↦ D < (incidentClauses F univ u).card
  let B (a : Fin n) :=
    (insert a (coVariables F univ a)).biUnion (variableBall (boundedStep F univ D) r)
  have hsub : highRoots F r D ⊆ H.biUnion B := by
    intro v hv
    obtain ⟨u, h, hu⟩ := (mem_filter.mp hv).2
    obtain ⟨a, ha, w, hw, hv'⟩ := reverse_from_high (r := r) (v := v) hu h
    exact mem_biUnion.mpr
      ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, mem_biUnion.mpr ⟨w, hw, hv'⟩⟩
  rw [← sum_filter]
  refine ((card_le_card hsub).trans card_biUnion_le).trans (sum_le_sum fun a _ ↦ ?_)
  have hco : (coVariables F univ a).card ≤ (incidentClauses F univ a).card * k :=
    card_biUnion_le_card_mul _ _ k fun j _ ↦ hw j
  refine (card_biUnion_le_card_mul _ _ _ fun w _ ↦
    ball_card_le (boundedStep_card hw univ D) w r).trans (Nat.mul_le_mul_right _ ?_)
  rw [Nat.add_comm, Nat.mul_comm]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right hco _)

/-- The geometric bound on the size of a ball needs only the degree condition. -/
public theorem small_ball_of_not_high (hw : ∀ j, (F j).vars.card ≤ k) {v : Fin n}
    (hv : v ∉ highRoots F r D) : (factorBall F univ r v).1.card ≤ ballBound k D r := by
  have hdeg (u : Fin n) (hu : u ∈ variableBall (coVariables F univ) r v) :
      (incidentClauses F univ u).card ≤ D :=
    le_of_not_gt fun h ↦ hv (mem_filter.mpr ⟨mem_univ _, u, hu, h⟩)
  have heq : variableBall (coVariables F univ) r v =
      variableBall (boundedStep F univ D) r v :=
    ball_congr fun u hu ↦ (ite_eq_left (hdeg u hu)).symm
  change (variableBall (coVariables F univ) r v).card ≤ _
  rw [heq]
  exact ball_card_le (boundedStep_card hw univ D) v r

end Papers.arxiv_2611_05981
