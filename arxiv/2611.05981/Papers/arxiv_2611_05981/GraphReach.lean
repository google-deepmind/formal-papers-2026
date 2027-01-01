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

public import Papers.arxiv_2611_05981.GraphRoot
public import Papers.arxiv_2611_05981.BallSensitivity

/-!
# Variable distances and their interaction with the clause multiset
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation

variable {n k m r s : ℕ} {F : Instance n k} {i j u : Fin n}

theorem neighbors_iff : j ∈ neighbors F i ↔ ∃ c ∈ F, i ∈ c.1.val ∧ j ∈ c.1.val := by
  simp only [mem_neighbors, incident, Multiset.mem_filter, and_assoc]

theorem neighbors_symm (h : j ∈ neighbors F i) : i ∈ neighbors F j := by
  obtain ⟨c, hc, hi, hj⟩ := neighbors_iff.mp h
  exact neighbors_iff.mpr ⟨c, hc, hj, hi⟩

theorem in_bag {A : Type} {a : A} {y : Fin m → A} : a ∈ bag y ↔ ∃ l, a = y l := by
  simp [bag, Multiset.mem_sum]

theorem neighbors_bag (y : FormulaDraw n k m) (i : Fin n) :
    neighbors (bag y) i = coVariables (drawFormula y) univ i := by
  ext j
  simp only [neighbors_iff, in_bag, coVariables, incidentClauses, mem_biUnion, mem_filter,
    mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨l, rfl⟩, hi, hj⟩
    exact ⟨l, hi, hj⟩
  rintro ⟨l, hi, hj⟩
  exact ⟨y l, ⟨l, rfl⟩, hi, hj⟩

/-- Reachability by at most r steps between variables sharing a clause. -/
@[expose] def Reach (F : Instance n k) (r : ℕ) (i j : Fin n) :=
  j ∈ variableBall (neighbors F) r i

theorem reach_bag (y : FormulaDraw n k m) :
    Reach (bag y) r i j ↔ j ∈ variableBall (coVariables (drawFormula y) univ) r i := by
  rw [Reach, funext (neighbors_bag y)]

theorem Reach.refl (F : Instance n k) (r : ℕ) (i : Fin n) : Reach F r i i :=
  root_mem_ball _ _ _

theorem reach_zero : Reach F 0 i j ↔ j = i := mem_singleton

theorem reach_succ : Reach F (r + 1) i j ↔ j = i ∨ ∃ v ∈ neighbors F i, Reach F r v j := by
  simp only [Reach, variableBall, mem_insert, mem_biUnion]

theorem Reach.step (h : Reach F r i j) (hu : u ∈ neighbors F j) : Reach F (r + 1) i u :=
  ball_extend h hu

theorem Reach.symm (h : Reach F r i j) : Reach F r j i := by
  induction r generalizing i with
  | zero => exact reach_zero.mpr (reach_zero.mp h).symm
  | succ r ih =>
    rcases reach_succ.mp h with rfl | ⟨v, hv, he⟩
    · exact .refl _ _ _
    exact (ih he).step (neighbors_symm hv)

theorem Reach.mono (h : Reach F r i j) (hrs : r ≤ s) : Reach F s i j := by
  induction r generalizing i s with
  | zero => exact (reach_zero.mp h).symm ▸ Reach.refl _ _ _
  | succ r ih =>
    cases s with
    | zero => omega
    | succ s =>
      rcases reach_succ.mp h with rfl | ⟨v, hv, he⟩
      · exact .refl _ _ _
      exact reach_succ.mpr (.inr ⟨v, hv, ih he (by omega)⟩)

theorem Reach.trans (h : Reach F r i j) (hu : Reach F s j u) : Reach F (r + s) i u := by
  induction r generalizing i with
  | zero => rw [← reach_zero.mp h, zero_add]; exact hu
  | succ r ih =>
    rcases reach_succ.mp h with rfl | ⟨v, hv, he⟩
    · exact hu.mono (Nat.le_add_left _ _)
    rw [Nat.succ_add]
    exact reach_succ.mpr (.inr ⟨v, hv, ih he⟩)

/-- A variable is hidden precisely when its distance from the root is strictly below r. -/
@[expose] def hidden (F : Instance n k) : ℕ → Fin n → Finset (Fin n)
  | 0, _ => ∅
  | r + 1, v => variableBall (neighbors F) r v

theorem hidden_succ : j ∈ hidden F (r + 1) i ↔ Reach F r i j := by rw [hidden, Reach]

theorem hidden_mono (h : j ∈ hidden F r i) (hrs : r ≤ s) : j ∈ hidden F s i := by
  cases r with
  | zero => exact (notMem_empty _ h).elim
  | succ r =>
    cases s with
    | zero => omega
    | succ s => exact hidden_succ.mpr ((hidden_succ.mp h).mono (by omega))

end

end

end Papers.arxiv_2611_05981.GraphLaw
