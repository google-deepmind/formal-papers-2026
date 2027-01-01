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

public import Papers.arxiv_2611_05981.BFSAugment
public import Papers.arxiv_2611_05981.RepairAugment

/-!
# Both copy insertions by reverse searches
-/

namespace Papers.arxiv_2611_05981.RepairBFS

public section

section

open Finset RepairAugment

open PairMatching

variable {n m k : ℕ} {F : Formula n m} {J : Finset (Fin m)}

/-- Two sequential passes over the clause addresses. -/
@[expose] def addresses (m : ℕ) : List (Copy m) :=
  ((List.finRange m).map fun i ↦ toLex (i, false)) ++
  ((List.finRange m).map fun i ↦ toLex (i, true))

theorem mem_addresses (a : Copy m) : a ∈ addresses m := by
  obtain ⟨⟨i, b⟩, rfl⟩ := toLex.surjective a
  cases b <;> simp [addresses]

theorem addresses_nodup (m : ℕ) : (addresses m).Nodup := by
  rw [addresses, List.nodup_append]
  refine ⟨(List.nodup_finRange _).map fun _ _ h ↦ congrArg Prod.fst (toLex.injective h),
    (List.nodup_finRange _).map fun _ _ h ↦ congrArg Prod.fst (toLex.injective h), ?_⟩
  simp

theorem covered (I : Finset (Copy m)) : I ⊆ (addresses m).toFinset :=
  fun a _ ↦ List.mem_toFinset.mpr (mem_addresses a)

/-- Addressing, selecting both representatives in each old row and writing
out up to two representatives per new row. -/
@[expose] def pairSetup (M : PairMatching F J) :=
  40 * (m + 1) + 8 * ∑ i, (M.pairs i).card

/-- The second search reads the table updated by the first. -/
@[expose] def double (M : PairMatching F J) (j : Fin m) :
    Option (Copy m → Fin n) × ℕ :=
  if j ∉ J then
    if h : 0 < n then
      let a := toLex (j, false)
      let u := measured (neighbors F) (copies J) (M.point ⟨0, h⟩) (addresses m) a
      match u.1 with
      | none => (none, pairSetup M + u.2)
      | some g =>
        let v := measured (neighbors F) (insert a (copies J)) g (addresses m) (toLex (j, true))
        (v.1, pairSetup M + u.2 + v.2)
    else (none, 2)
  else (none, 1)

/-- Write the representative rows directly into the next matching table. -/
@[expose] def entries (g : Copy m → Fin n) (i : Fin m) : Finset (Fin n) :=
  univ.image fun b ↦ g (toLex (i, b))

theorem double_eq (M : PairMatching F J) (j : Fin m) :
    (double M j).1.map entries = (M.augment j).map PairMatching.pairs := by
  rw [augment_pairs]
  unfold double
  by_cases hj : j ∉ J
  · rw [ite_eq_left hj, ite_eq_left hj]
    by_cases hn : 0 < n
    · rw [dite_eq_left hn, dite_eq_left hn]
      dsimp only
      rw [measured_eq (covered _) (M.point_valid _).1 (mem_addresses _) (neighbors F)]
      cases h : RepairAugment.augment (neighbors F) (copies J) (M.point ⟨0, hn⟩)
          (toLex (j, false)) with
      | none => rfl
      | some g =>
        have hv := (augmented (by simp [hj]) (M.point_valid _) h).1
        dsimp only [Option.bind_some, Option.bind]
        rw [measured_eq (covered _) hv.1 (mem_addresses _)]
        rfl
    · rw [dite_eq_right hn, dite_eq_right hn]
      rfl
  · rw [ite_eq_right hj, ite_eq_right hj]
    rfl

/-- Supply the invariant on the output rows using the data equality. -/
@[expose] def promote (M : PairMatching F J) (j : Fin m) (g : Copy m → Fin n)
    (h : (double M j).1 = some g) : PairMatching F (insert j J) :=
  have he : ∃ N : PairMatching F (insert j J), N.pairs = entries g := by
    have hs := (double_eq M j).symm
    rw [h, Option.map_some] at hs
    obtain ⟨N, _, hn⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨N, hn⟩
  ⟨entries g, by obtain ⟨N, hn⟩ := he; rw [← hn]; exact N.within,
    by obtain ⟨N, hn⟩ := he; rw [← hn]; exact N.size,
    by obtain ⟨N, hn⟩ := he; rw [← hn]; exact N.unique⟩

/-- Search with both copies and package the resulting matching. -/
@[expose] def attempt (M : PairMatching F J) (j : Fin m) :
    Option (PairMatching F (insert j J)) × ℕ :=
  let t := double M j
  (match h : t.1 with
    | none => none
    | some g => some (promote M j g h), t.2)

theorem attempt_eq (M : PairMatching F J) (j : Fin m) :
    (attempt M j).1 = M.augment j := by
  apply Option.map_injective (f := PairMatching.pairs)
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; congr)
  rw [← double_eq]
  unfold attempt
  dsimp only
  split
  · next he => rw [he]; rfl
  · next g he => exact congrArg (Option.map entries) he.symm

end

end

end Papers.arxiv_2611_05981.RepairBFS
