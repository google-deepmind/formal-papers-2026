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

public import Papers.arxiv_2611_05981.Basic
import Mathlib.Data.Finset.Max

/-!
# The star core

The core is the union of all self-supporting variable sets. The deletion process
recovers this union for any order on the variables.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset

variable {n m : ℕ} {F : Formula n m} {x y : Assignment n}
  {U V S T : Finset (Fin n)} {v : Fin n}

/-- Occurrences with scope contained in the remaining set. -/
def retained (F : Formula n m) (U : Finset (Fin n)) : Finset (Fin m) :=
  univ.filter fun j => (F j).vars ⊆ U

@[simp] theorem mem_retained {j : Fin m} :
    j ∈ retained F U ↔ (F j).vars ⊆ U := by simp [retained]

/-- A forcing occurrence for `v` survives restriction to `U`. -/
@[expose] def Supported (F : Formula n m) (x : Assignment n) (U : Finset (Fin n))
    (v : Fin n) : Prop :=
  ∃ j ∈ retained F U, Forces (F j) x v

theorem Supported.mono (h : Supported F x U v) (hUV : U ⊆ V) : Supported F x V v := by
  obtain ⟨j, hj, hforce⟩ := h
  exact ⟨j, mem_retained.mpr ((mem_retained.mp hj).trans hUV), hforce⟩

/-- Definition 5.2. Every variable in the set has a forcing clause within the set. -/
@[expose] def SelfSupporting (F : Formula n m) (x : Assignment n) (U : Finset (Fin n)) : Prop :=
  ∀ v ∈ U, Supported F x U v

open scoped Classical in
/-- The variables of the star core. Its clause set is `retained F (starCore F x)`. -/
noncomputable def starCore (F : Formula n m) (x : Assignment n) : Finset (Fin n) :=
  univ.filter fun v => ∃ U, SelfSupporting F x U ∧ v ∈ U

theorem mem_starCore : v ∈ starCore F x ↔ ∃ U, SelfSupporting F x U ∧ v ∈ U := by
  simp [starCore]

theorem SelfSupporting.subset_starCore (h : SelfSupporting F x U) : U ⊆ starCore F x :=
  fun _ hv => mem_starCore.mpr ⟨U, h, hv⟩

theorem starCore_selfSupporting (F : Formula n m) (x : Assignment n) :
    SelfSupporting F x (starCore F x) := by
  intro v hv
  obtain ⟨U, hU, hvU⟩ := mem_starCore.mp hv
  exact (hU v hvU).mono hU.subset_starCore

/-- Each core clause forcing a member of `S` must contain another member of `S`. -/
@[expose] def StarFlippable (F : Formula n m) (x : Assignment n) (S : Finset (Fin n)) : Prop :=
  S ⊆ starCore F x ∧ ∀ v ∈ S, ∀ j ∈ retained F (starCore F x), Forces (F j) x v →
    ∃ w ∈ (F j).vars, w ≠ v ∧ w ∈ S

/-- Observation 5.3. The core disagreement is star-flippable.
Only the second assignment needs to satisfy the formula. -/
theorem core_difference_flippable (F : Formula n m) (x : Assignment n)
    (hy : Satisfies F univ y) : StarFlippable F x (starCore F x ∩ delta x y) := by
  refine ⟨inter_subset_left, ?_⟩
  intro v hv j hj hforce
  obtain ⟨w, hw, hne, hdiff⟩ := hforce.other_change (hy j (mem_univ j))
    (mem_delta.mp (mem_inter.mp hv).2)
  exact ⟨w, hw, hne, mem_inter.mpr ⟨mem_retained.mp hj hw, mem_delta.mpr hdiff⟩⟩

theorem StarFlippable.union (hs : StarFlippable F x S) (ht : StarFlippable F x T) :
    StarFlippable F x (S ∪ T) := by
  refine ⟨union_subset hs.1 ht.1, ?_⟩
  intro v hv j hj hforce
  rcases mem_union.mp hv with h | h
  · obtain ⟨w, hw, hne, hws⟩ := hs.2 v h j hj hforce
    exact ⟨w, hw, hne, mem_union_left _ hws⟩
  · obtain ⟨w, hw, hne, hwt⟩ := ht.2 v h j hj hforce
    exact ⟨w, hw, hne, mem_union_right _ hwt⟩

open scoped Classical in
/-- Candidates for the next deletion in Definition 5.4. -/
noncomputable def deletable (F : Formula n m) (x : Assignment n) (U : Finset (Fin n)) :
    Finset (Fin n) :=
  U.filter fun v => ¬ Supported F x U v

open scoped Classical in
theorem mem_deletable : v ∈ deletable F x U ↔ v ∈ U ∧ ¬ Supported F x U v :=
  mem_filter

/-- Definition 5.4. At each step remove the first unsupported variable, using
`rank` to specify the order. The remaining clauses are always `retained F U`. -/
noncomputable def peel (F : Formula n m) (x : Assignment n) (rank : Fin n ≃ Fin n)
    (U : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => U
  | t + 1 =>
    if h : (deletable F x U).Nonempty then
      peel F x rank (U.erase ((deletable F x U).exists_min_image rank h).choose) t
    else U

/-- The process preserves the star core at every deletion and terminates in
at most one step per variable. -/
theorem peel_eq_starCore (rank : Fin n ≃ Fin n) (hU : starCore F x ⊆ U)
    (t : ℕ) (ht : U.card ≤ t) : peel F x rank U t = starCore F x := by
  induction t generalizing U with
  | zero =>
    rw [peel]
    exact (eq_of_subset_of_card_le hU (ht.trans (Nat.zero_le _))).symm
  | succ t ih =>
    rw [peel]
    split
    next h =>
      let v := ((deletable F x U).exists_min_image rank h).choose
      have hv : v ∈ deletable F x U :=
        ((deletable F x U).exists_min_image rank h).choose_spec.1
      obtain ⟨hvU, hvn⟩ := mem_deletable.mp hv
      have hn : v ∉ starCore F x := fun ha =>
        hvn ((starCore_selfSupporting F x v ha).mono hU)
      apply ih (U := U.erase v)
      · intro w hw
        exact mem_erase.mpr ⟨fun he => hn (he ▸ hw), hU hw⟩
      · have := card_erase_add_one hvU
        omega
    next h =>
      have hs : SelfSupporting F x U := by
        intro v hv
        by_contra hn
        exact h ⟨v, mem_deletable.mpr ⟨hv, hn⟩⟩
      exact Subset.antisymm hs.subset_starCore hU

/-- Starting with the full formula leaves exactly the core, independently of order. -/
theorem deletion_correct (F : Formula n m) (x : Assignment n) (rank : Fin n ≃ Fin n) :
    peel F x rank univ n = starCore F x :=
  peel_eq_starCore rank (subset_univ _) n (by simp)

end

end Papers.arxiv_2611_05981
