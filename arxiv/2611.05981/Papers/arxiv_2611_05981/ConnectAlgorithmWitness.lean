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

public import Papers.arxiv_2611_05981.ConnectProbability
import Papers.arxiv_2611_05981.OriginalProximity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A nonempty input exercising Algorithm 2 -/

namespace Papers.arxiv_2611_05981

public section

open Finset ConnectEvents Augmentation Spread BooleanFunction

/-- Two distinct solutions of a positive clause. A stay proposal leaves the initial
assignments unchanged. Repair returns the requested set itself, and the all-true
target certifies every allowed call. Here the test set records the single possible
augmented input of this example. -/
theorem connect_good_witness {n : ℕ} (hn : 32 ≤ n) :
    ∃ (d : FormulaDraw n n 1) (R : RepairRule n n) (us : Schedule n 1)
      (σ τ : Assignment n), σ ≠ τ ∧ σ ∈ drawSolutions d ∧ τ ∈ drawSolutions d ∧
      (walkEvents 1 1 (1 / 2) {augmented σ τ d d} R).Good ![σ, τ] (augmented σ τ d d) us ∧
      ∃ w, connect R 1 d d σ τ us = some w ∧ SatisfyingPath (drawFormula d) univ σ τ w ∧
        1 ≤ w.length ∧ (w.length : ℝ) ≤ 2 + n / 2 := by
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have hv : v ≠ u := by simp [u, v]
  let c : RandomClause n n := ⟨⟨univ, by simp⟩, fun _ ↦ true⟩
  let d : FormulaDraw n n 1 := fun _ ↦ c
  let R : RepairRule n n := fun _ _ y W ↦ some (W, y)
  let σ : Assignment n := fun _ ↦ true
  let τ := flipCoord u σ
  let us : Schedule n 1 := fun _ ↦ (u, false)
  let S := augmented σ τ d d
  have he (j) : indexed S j = c := by
    have hj : indexed S j ∈ S := (indexed_mem S _).mpr ⟨j, mem_univ _, rfl⟩
    have hu := augmented_le_append σ τ d d
    rw [bag_append] at hu
    have hmem := Multiset.mem_of_le hu hj
    simpa [bag, d] using hmem
  have hsign (i) : (drawClause c).sign i = true := by simp [drawClause, c]
  have hc (x : Assignment n) (hx : x v = true) : (sat (drawClause c) x).Nonempty := by
    exact ⟨v, mem_sat.mpr ⟨mem_univ _, hx.trans (hsign v).symm⟩⟩
  have hσ : σ ∈ drawSolutions d := by
    rw [drawSolutions, mem_solutions]
    exact fun _ _ ↦ hc σ rfl
  have hτ : τ ∈ drawSolutions d := by
    rw [drawSolutions, mem_solutions]
    exact fun _ _ ↦ hc τ (flipCoord_of_ne σ hv)
  have hd : hammingDist σ τ = 1 := by
    rw [← card_delta, show delta σ τ = {u} from ?_, card_singleton]
    ext i
    by_cases hi : i = u
    · subst i
      simp [σ, τ]
    · simp [τ, hi, flipCoord_of_ne σ hi]
  have hne := hammingDist_pos.mp (show 0 < hammingDist σ τ by omega)
  have hx (i : ℕ) : multisetTerminal S σ τ 1 (List.ofFn us) i = interpolate σ τ 1 i := by
    simp [multisetTerminal, us, multisetStep, List.ofFn_succ]
  have hrep : Repairs R (1 / 2) S σ σ := by
    intro W _
    refine ⟨W, σ, rfl, isGoodRepair_of_size ?_ (by norm_num) (by norm_num) ?_⟩
    · have ht : Satisfies (drawFormula (indexed S)) univ σ := by
        intro j _
        rw [drawFormula, he]
        exact hc σ rfl
      refine isRepair_of_progress (fun j _ ↦ ht j (mem_univ _)) le_rfl ht
        (agreesOutside_iff.mpr fun _ _ ↦ rfl) ?_
      intro J a ha _ ha'
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ha'
      refine ⟨i, hi, (satisfies_flip_iff ha i).mpr ?_⟩
      intro j _ hf
      have hi' : i ∈ sat (drawFormula (indexed S) j) a := hf.symm ▸ mem_singleton_self i
      have hs := (mem_sat.mp hi').2
      rw [drawFormula, he, hsign] at hs
      exact hi hs
    · linarith [Nat.cast_nonneg (α := ℝ) n]
  have hg : (walkEvents 1 1 (1 / 2) {S} R).Good ![σ, τ] S us := by
    refine ⟨Set.mem_singleton _, ?_, ?_, ?_⟩
    · intro i
      have hi : i.val = 0 := by omega
      change (hammingDist (multisetTerminal S σ τ 1 (List.ofFn us) i.val)
        (multisetTerminal S σ τ 1 (List.ofFn us) (i.val + 1)) : ℝ) ≤ (1 / 2) ^ 2 * n / 8
      rw [hi, hx, hx, interpolate_zero, interpolate_last _ _ (by decide : 0 < 1), hd]
      have hn' : (32 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Nat.cast_one]
      linarith
    · intro i
      let z := interpolate σ τ 1 i.val
      have hz : z v = true := by
        unfold z interpolate
        split
        · exact flipCoord_of_ne σ hv
        · rfl
      have hkept (j) : j ∈ kept S z := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [he]
        exact hc z hz
      change ((exceptionalClauses S z
        (multisetTerminal S σ τ 1 (List.ofFn us) i.val)).card : ℝ) ≤ (1 / 2) ^ 4 * n
      have hem : exceptionalClauses S z (multisetTerminal S σ τ 1 (List.ofFn us) i.val) = ∅ := by
        ext j
        simp [exceptionalClauses, hkept]
      rw [hem, card_empty, Nat.cast_zero]
      positivity
    · intro i
      change Repairs R (1 / 2) S (interpolate σ τ 1 i.val)
        (multisetTerminal S σ τ 1 (List.ofFn us) i.val)
      rw [hx, show i.val = 0 from by omega, interpolate_zero]
      exact hrep
  obtain ⟨w, hw, hp, _, hl⟩ := connect_of_good (R := R) (d := d) (a := d)
    (by decide : 1 ≤ 1)
    (by decide : 0 < 1) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hσ hτ hg
  refine ⟨d, R, us, σ, τ, hne, hσ, hτ, hg, w, hw, hp, hd ▸ hp.hamming_le, ?_⟩
  rw [Nat.cast_one] at hl
  linarith

end

end Papers.arxiv_2611_05981
