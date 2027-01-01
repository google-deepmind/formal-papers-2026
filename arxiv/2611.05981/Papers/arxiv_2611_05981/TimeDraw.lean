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

public import Papers.arxiv_2611_05981.TimeClause
public import Papers.arxiv_2611_05981.RepairEnumerate

/-!
# Encoding independent clause draws and sorting the occurrences
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

open LocalRepair Augmentation

section

variable {n k m : ℕ}

/-- Encode a random clause by its ordinary signed-clause representation, with
false signs outside the scope. -/
instance : Store (RandomClause n k) := ⟨fun c ↦ code (drawClause c)⟩

theorem code_signedKey (c : RandomClause n k) : code (signedKey c) = code c := by
  change Word.pair (code (drawClause c).vars.sort) (code (List.ofFn (drawClause c).sign)) =
    Word.pair (code (drawClause c).vars) (code (drawClause c).sign)
  rw [code_sort, code_array]

instance : Separates (RandomClause n k) where
  inj := by
    intro c d h
    rw [← code_signedKey, ← code_signedKey] at h
    exact signedKey_injective (Separates.inj h)

theorem code_canonical (s : Multiset (RandomClause n k)) :
    code (canonicalList s) = code s := by
  rw [← code_map (canonicalList s) code (fun _ _ ↦ rfl), code_multiset]
  congr 1
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ ↦ le_antisymm)
  · apply List.pairwise_map.mpr
    apply (canonicalList_sorted s).imp
    intro c d h
    rw [← code_signedKey, ← code_signedKey]
    exact Ordered.strict.monotone h
  · exact Multiset.pairwise_sort _ _
  · rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, canonicalList_eq, Multiset.sort_eq]

theorem code_drawFormula (d : FormulaDraw n k m) : code (drawFormula d) = code d := by
  rw [code_array, code_array d, List.ofFn_eq_map, List.ofFn_eq_map]
  unfold drawFormula
  change code ((List.finRange m).map (drawClause ∘ d)) = _
  rw [← List.map_map]
  exact code_map _ _ fun _ _ ↦ rfl

end

variable {Γ : World} {n k m : Γ → ℕ}
  {d a : ∀ i, FormulaDraw (n i) (k i) (m i)} {x z : ∀ i, Assignment (n i)}
  {c : ∀ i, RandomClause (n i) (k i)} {S : ∀ i, Multiset (RandomClause (n i) (k i))}

theorem Small.draw (hn : Small Γ n) (hm : Small Γ m) (d : ∀ i, FormulaDraw (n i) (k i) (m i)) :
    Fits Γ d := by
  apply Fits.array hm
  intro Δ ρ j
  exact (hn.along ρ).clause (fun i ↦ drawClause (d (ρ i) (j i)))

theorem Fast.clause (hc : Fast Γ c) : Fast Γ (fun i ↦ drawClause (c i)) := hc

theorem Fast.formula (hd : Fast Γ d) : Fast Γ (fun i ↦ drawFormula (d i)) :=
  hd.byCode fun _ ↦ (code_drawFormula _).symm

theorem Fast.canonical (hs : Fast Γ S) : Fast Γ (fun i ↦ canonicalList (S i)) :=
  hs.byCode fun _ ↦ (code_canonical _).symm

theorem Fast.bothClauses (hx : Fast Γ x) (hz : Fast Γ z) (hc : Fast Γ c) :
    Test Γ (fun i ↦ both (x i) (z i) (c i)) := by
  have p := ((hc.clause.satVars hx).nonempty).and ((hc.clause.satVars hz).nonempty)
  refine p.congr fun i ↦ ?_
  simpa only [drawSolutions, mem_solutions, Satisfies, mem_univ, forall_true_left,
    drawFormula, forall_const] using
    (both_iff (x i) (z i) (fun _ : Fin 1 ↦ c i)).symm

end

end

end Papers.arxiv_2611_05981.Time
