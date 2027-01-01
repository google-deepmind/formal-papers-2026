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

public import Papers.arxiv_2611_05981.Localization
import Mathlib.Tactic.NormNum

/-!
# Constraints imposed by an auxiliary-core witness

The matrix of Lemma 8.12 is indexed by variables. Its entries count clause occurrences,
so identical clauses at different indices contribute separately. The two pools charged
to energy below are also sets of indices.
-/

namespace Papers.arxiv_2611_05981

public section

namespace AuxiliaryCore

open Finset

variable {n m h : ℕ} {F : Formula n m} {x : Assignment n}
  {S B R : Finset (Fin n)} {v w : Fin n} {j : Fin m} {ε κ N : ℝ}

/-- The variables of clause `j` in the enlarged set `U`, apart from `v`. -/
@[expose] def partners (F : Formula n m) (x : Assignment n) (S : Finset (Fin n)) (v : Fin n)
    (j : Fin m) : Finset (Fin n) :=
  ((F j).vars ∩ (unforced F x ∪ S)).erase v

/-- Entry `d_{v,w}` in the matrix preceding Lemma 8.12. -/
def entry (F : Formula n m) (x : Assignment n) (S : Finset (Fin n)) (v w : Fin n) : ℕ :=
  (univ.filter fun j => Forces (F j) x v ∧ partners F x S v j = {w}).card

theorem entry_pos : 0 < entry F x S v w ↔
    ∃ j, Forces (F j) x v ∧ partners F x S v j = {w} := by
  simp [entry, card_pos, Finset.Nonempty]

@[simp] theorem entry_diag (F : Formula n m) (x : Assignment n) (S : Finset (Fin n))
    (v : Fin n) : entry F x S v v = 0 := by
  by_contra! hn
  obtain ⟨j, _, he⟩ := entry_pos.mp (Nat.pos_of_ne_zero hn)
  have hm := eq_singleton_iff_unique_mem.mp he
  exact notMem_erase _ _ hm.1

/-- Active unforced partners `R`, prior to restricting the columns of the matrix. -/
def active (F : Formula n m) (x : Assignment n) (S B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter fun w => 0 < ∑ v ∈ S, entry F x S v w

theorem mem_active : w ∈ active F x S B ↔ w ∈ B ∧ ∃ v ∈ S, 0 < entry F x S v w := by
  rw [active, mem_filter, sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]

/-- Rows that vanish in every retained column. -/
@[expose] def zeroRows (F : Formula n m) (x : Assignment n) (S R : Finset (Fin n)) :
    Finset (Fin n) :=
  S.filter fun v => ∀ w ∈ S ∪ R, entry F x S v w = 0

/-- Retained columns that vanish in every row. -/
@[expose] def zeroCols (F : Formula n m) (x : Assignment n) (S R : Finset (Fin n)) :
    Finset (Fin n) :=
  (S ∪ R).filter fun w => ∀ v ∈ S, entry F x S v w = 0

/-- The first pool, counted by `V_f`. -/
@[expose] def forcingPool (F : Formula n m) (x : Assignment n) (S R : Finset (Fin n)) :
    Finset (Fin m) :=
  univ.filter fun j => ∃ v ∈ S, Forces (F j) x v ∧
    (partners F x S v j = ∅ ∨ ∃ w ∈ unforced F x \ R, partners F x S v j = {w})

/-- The second pool, counted by `V₂`. All variables in `U` are exactly the two true ones. -/
@[expose] def pairPool (F : Formula n m) (x : Assignment n) (S R : Finset (Fin n)) :
    Finset (Fin m) :=
  univ.filter fun j => (sat (F j) x).card = 2 ∧ sat (F j) x ⊆ S ∪ R ∧
    (F j).vars ∩ (unforced F x ∪ S) = sat (F j) x

open scoped Classical in
/-- Count incidences with `U` over all exceptional clause occurrences. -/
@[expose] noncomputable def exceptionalIncidences (F : Formula n m) (x : Assignment n)
    (S : Finset (Fin n)) : ℕ :=
  ∑ j ∈ univ.filter (Exceptional F x S), ((F j).vars ∩ (unforced F x ∪ S)).card

theorem exceptionalSet_bound :
    (exceptionalSet F x S).card ≤ exceptionalIncidences F x S := by
  classical
  refine le_trans (card_le_card ?_) card_biUnion_le
  intro v hv
  obtain ⟨hvs, j, hj, hvj⟩ := mem_exceptionalSet.mp hv
  exact mem_biUnion.mpr
    ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, mem_inter.mpr ⟨hvj, mem_union_right _ hvs⟩⟩

private theorem pool_single (hj : j ∈ forcingPool F x S R) :
    (sat (F j) x).card = 1 := by
  obtain ⟨v, _, hf, _⟩ := (mem_filter.mp hj).2
  exact card_eq_one.mpr ⟨v, hf⟩

theorem pools_disjoint : Disjoint (forcingPool F x S R) (pairPool F x S R) := by
  apply disjoint_left.mpr
  intro j h1 h2
  have h := (mem_filter.mp h2).2.1
  rw [pool_single h1] at h
  contradiction

private theorem flipped_subset (hB : B ⊆ unforced F x) :
    S ∪ B ⊆ unforced F x ∪ S :=
  union_subset subset_union_right (hB.trans subset_union_left)

private theorem forcing_violation (hS : ∀ v ∈ S, v ∉ unforced F x) (hB : B ⊆ unforced F x)
    (hj : j ∈ forcingPool F x S (active F x S B)) :
    ¬ (sat (F j) (flipSet x (S ∪ B))).Nonempty := by
  obtain ⟨v, hv, hf, hp⟩ := (mem_filter.mp hj).2
  have hvj : v ∈ sat (F j) x := hf.symm ▸ mem_singleton_self v
  rw [violation_iff, show sat (F j) x = {v} from hf]
  refine eq_singleton_iff_unique_mem.mpr
    ⟨mem_inter.mpr ⟨(mem_sat.mp hvj).1, mem_union_left _ hv⟩, ?_⟩
  intro w hw
  by_contra hne
  obtain ⟨hwj, hwflip⟩ := mem_inter.mp hw
  have hw' : w ∈ partners F x S v j :=
    mem_erase.mpr ⟨hne, mem_inter.mpr ⟨hwj, flipped_subset hB hwflip⟩⟩
  rcases hp with he | ⟨u, hu, he⟩
  · rw [he] at hw'
    exact notMem_empty w hw'
  · rw [he, mem_singleton] at hw'
    subst u
    obtain ⟨hwu, hn⟩ := mem_sdiff.mp hu
    have hwS : w ∉ S := fun hwS => hS w hwS hwu
    exact hn (mem_active.mpr
      ⟨(mem_union.mp hwflip).resolve_left hwS, v, hv, entry_pos.mpr ⟨j, hf, he⟩⟩)

private theorem pair_violation (hB : B ⊆ unforced F x)
    (hj : j ∈ pairPool F x S (active F x S B)) :
    ¬ (sat (F j) (flipSet x (S ∪ B))).Nonempty := by
  obtain ⟨_, htrue, he⟩ := (mem_filter.mp hj).2
  apply violation_iff.mpr
  refine Subset.antisymm ?_ ?_
  · rw [← he]
    exact inter_subset_inter (Subset.refl _) (flipped_subset hB)
  · intro v hv
    exact mem_inter.mpr ⟨(mem_sat.mp hv).1, (union_subset_union (Subset.refl S)
      (show active F x S B ⊆ B from filter_subset _ _)) (htrue hv)⟩

/-- The two disjoint pools of occurrences both contribute to the energy. -/
theorem pools_le_energy (hS : ∀ v ∈ S, v ∉ unforced F x) (hB : B ⊆ unforced F x) :
    (forcingPool F x S (active F x S B)).card + (pairPool F x S (active F x S B)).card ≤
      energy F (flipSet x (S ∪ B)) := by
  rw [← card_union_of_disjoint pools_disjoint]
  apply card_le_card
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases mem_union.mp hj with h | h
  · exact forcing_violation hS hB h
  · exact pair_violation hB h

/-- If a forcing occurrence contains any nonexceptional member of `S`, its forced
variable has at most one partner in this clause. -/
private theorem partners_small (hv : v ∈ S) (hf : Forces (F j) x v)
    (hw : w ∈ S) (hwj : w ∈ (F j).vars) (hne : w ∉ exceptionalSet F x S) :
    (partners F x S v j).card ≤ 1 := by
  have hvj : v ∈ sat (F j) x := hf.symm ▸ mem_singleton_self v
  have hm : v ∈ (F j).vars ∩ (unforced F x ∪ S) :=
    mem_inter.mpr ⟨(mem_sat.mp hvj).1, mem_union_right _ hv⟩
  have hcard := card_erase_add_one hm
  unfold partners
  by_contra! h
  apply hne
  refine mem_exceptionalSet.mpr ⟨hw, j, ⟨?_, by omega⟩, hwj⟩
  rw [show sat (F j) x = {v} from hf]
  exact singleton_subset_iff.mpr (mem_union_right _ hv)

/-- Each zero row away from the exceptional set has a forcing occurrence in the first
pool. Its one true variable uniquely identifies the row. -/
theorem zeroRows_bound (hS : ∀ v ∈ S, v ∉ unforced F x) :
    (zeroRows F x S R).card ≤ (exceptionalSet F x S).card + (forcingPool F x S R).card := by
  let A := (forcingPool F x S R).biUnion fun j => sat (F j) x
  have ha : A.card ≤ (forcingPool F x S R).card := by
    simpa only [mul_one] using
      card_biUnion_le_card_mul (forcingPool F x S R) (fun j => sat (F j) x) 1
        (fun _ hj => (pool_single hj).le)
  refine le_trans (card_le_card ?_) ((card_union_le _ A).trans (Nat.add_le_add_left ha _))
  intro v hv
  obtain ⟨hvs, hrow⟩ := mem_filter.mp hv
  by_cases hex : v ∈ exceptionalSet F x S
  · exact mem_union_left _ hex
  have hforce : ∃ j, Forces (F j) x v := by
    by_contra! hn
    exact hS v hvs (mem_unforced.mpr hn)
  obtain ⟨j, hj⟩ := hforce
  have hvj : v ∈ sat (F j) x := hj.symm ▸ mem_singleton_self v
  have hle := partners_small hvs hj hvs (mem_sat.mp hvj).1 hex
  refine mem_union_right _ (mem_biUnion.mpr ⟨j, ?_, hvj⟩)
  refine mem_filter.mpr ⟨mem_univ _, v, hvs, hj, ?_⟩
  by_cases he : partners F x S v j = ∅
  · exact Or.inl he
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr he
  have heq := eq_singleton_iff_unique_mem.mpr
    ⟨hw, fun u hu => card_le_one.mp hle u hu w hw⟩
  have hpos := entry_pos.mpr ⟨j, hj, heq⟩
  have hnot : w ∉ S ∪ R := fun h => hpos.ne' (hrow _ h)
  have hwu := (mem_inter.mp (mem_erase.mp hw).2).2
  have hu := (mem_union.mp hwu).resolve_right (fun h => hnot (mem_union_left _ h))
  exact Or.inr ⟨w, mem_sdiff.mpr ⟨hu, fun h => hnot (mem_union_right _ h)⟩, heq⟩

/-- Active columns cannot be zero. A nonexceptional variable of `S` with an incoming
edge also has a positive entry in the row of the other endpoint. -/
theorem zeroCols_bound :
    (zeroCols F x S (active F x S B)).card ≤
      (exceptionalSet F x S).card + (sources F x S \ exceptionalSet F x S).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro w hw
  obtain ⟨hm, hcol⟩ := mem_filter.mp hw
  by_cases hex : w ∈ exceptionalSet F x S
  · exact mem_union_left _ hex
  have hwS : w ∈ S := by
    rcases mem_union.mp hm with hs | hr
    · exact hs
    obtain ⟨_, v, hv, hp⟩ := mem_active.mp hr
    exact False.elim (hp.ne' (hcol v hv))
  refine mem_union_right _ (mem_sdiff.mpr ⟨mem_sources.mpr ⟨hwS, ?_⟩, hex⟩)
  intro v hv harc
  obtain ⟨hne, _, j, hf, hwj⟩ := harc
  have hle := partners_small hv hf hwS hwj hex
  have hw' : w ∈ partners F x S v j :=
    mem_erase.mpr ⟨hne.symm, mem_inter.mpr ⟨hwj, mem_union_right _ hwS⟩⟩
  have heq := eq_singleton_iff_unique_mem.mpr
    ⟨hw', fun u hu => card_le_one.mp hle u hu w hw'⟩
  exact (entry_pos.mpr ⟨j, hf, heq⟩).ne' (hcol _ hv)

/-- Lemma 8.12. With `R` determined by `S,B`, the numbers of violations, zero rows
and zero columns obey both witness constraints. The two size bounds in the witness
definition are unnecessary for these inequalities. -/
theorem witness_constraints (hw : Witness F x ε κ N S) (hB : B ⊆ unforced F x)
    (hy : energy F (flipSet x (S ∪ B)) ≤ h) :
    (forcingPool F x S (active F x S B)).card + (pairPool F x S (active F x S B)).card ≤ h ∧
    ((zeroRows F x S (active F x S B)).card : ℝ) + (zeroCols F x S (active F x S B)).card ≤
      2 * (exceptionalIncidences F x S : ℝ) + κ * N + h := by
  have hp := (pools_le_energy hw.1 hB).trans hy
  refine ⟨hp, ?_⟩
  have hr := zeroRows_bound (R := active F x S B) hw.1
  have hc := zeroCols_bound (F := F) (x := x) (S := S) (B := B)
  have he := exceptionalSet_bound (F := F) (x := x) (S := S)
  have hsum :
      (zeroRows F x S (active F x S B)).card + (zeroCols F x S (active F x S B)).card ≤
      2 * exceptionalIncidences F x S + (sources F x S \ exceptionalSet F x S).card + h := by
    omega
  have hr' := (Nat.cast_le (α := ℝ)).mpr hsum
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hr'
  exact hr'.trans (add_le_add_left (add_le_add_right hw.2.2.2 _) _)

/-- Three binary clauses share a common unforced partner. Flipping all four variables
gives another solution and the restricted matrix contains an active column. -/
theorem witness_with_active_column :
    ∃ (G : Formula 4 3) (z : Assignment 4) (T C : Finset (Fin 4)),
      Satisfies G univ z ∧ Witness G z (1 / 2) 1 4 T ∧ C ⊆ unforced G z ∧
      energy G (flipSet z (T ∪ C)) = 0 ∧ (active G z T C).Nonempty := by
  let G : Formula 4 3 := fun i =>
    ⟨{i.castSucc, 3}, fun v => decide (v = i.castSucc)⟩
  let z : Assignment 4 := fun _ => true
  let T : Finset (Fin 4) := {0, 1, 2}
  let C : Finset (Fin 4) := {3}
  have hf (i : Fin 3) : Forces (G i) z i.castSucc := by
    ext v
    simpa [G, z] using (show v = i.castSucc → v = i.castSucc ∨ v = 3 from Or.inl)
  have hu : (3 : Fin 4) ∈ unforced G z := by
    refine mem_unforced.mpr fun i h => ?_
    have he := singleton_injective ((hf i).symm.trans h)
    exact Fin.castSucc_ne_last i he
  have ht : T.card = 3 := by decide
  refine ⟨G, z, T, C, ?_, ?_, singleton_subset_iff.mpr hu, ?_, 3, ?_⟩
  · exact fun j _ => ⟨j.castSucc, by simp [G, z]⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      have hv3 : v ≠ 3 := by
        intro h
        have hh : (3 : Fin 4) ∈ T := h ▸ hv
        simp [T] at hh
      let i : Fin 3 := ⟨v.val, by omega⟩
      have he : i.castSucc = v := rfl
      intro h
      exact mem_unforced.mp h i (he ▸ hf i)
    · norm_num [ht]
    · norm_num [ht]
    · have hb : (sources G z T \ exceptionalSet G z T).card ≤ 4 := by
        simpa using card_le_univ (sources G z T \ exceptionalSet G z T)
      rw [one_mul]
      exact_mod_cast hb
  · apply energy_eq_zero.mpr
    intro j _
    have hne : (3 : Fin 4) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
    exact ⟨3, by simp [G, z, flipSet, C, hne]⟩
  · refine mem_active.mpr ⟨mem_singleton_self _, 0, by simp [T], ?_⟩
    refine entry_pos.mpr ⟨0, hf 0, ?_⟩
    have hsub : (G 0).vars ⊆ unforced G z ∪ T := by
      exact insert_subset (mem_union_right _ (by simp [T]))
        (singleton_subset_iff.mpr (mem_union_left _ hu))
    rw [partners, inter_eq_left.mpr hsub]
    decide

end AuxiliaryCore

end

end Papers.arxiv_2611_05981
