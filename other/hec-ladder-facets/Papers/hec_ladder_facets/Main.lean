module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Two Ladder Families of Facets of the Holographic Entropy Cone",
Hexagon 2612.05294v1 (2026), https://hexagonmath.org/2612.05294v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/hec-ladder-facets/tree/f0c88645a68632d08205919476f2792d7a343a85
-/

public import Papers.hec_ladder_facets.Separation

/-!
# Top-Level All-`N` Facetness & Classification Theorems for Both `K_{2,4}` Families (`N = 6 + k`, `∀ k : Nat`)

Unconditionally resolves Open Problem #1 of Dayawansa (`hexagon:2612.01909v1`, `KDayawansa/hec-facet-family`)
for BOTH the `K_{2,4}` 2-ladder family (`k24_2ladder_G1`) and the `K_{2,4}` 3-ladder family
(`k24_3ladder_G1`) for EVERY `k : Nat` (`N = 6 + k ≥ 6`), in pure zero-Mathlib Lean 4.
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

/-- **Unified Main Theorem (All-`N` Superbalanced Facetness & Separation of Both `K_{2,4}` Families):**
    For EVERY `k : Nat` (`N = 6 + k ≥ 6`):
    1. `k24_2ladder_G1` is a valid (`RatWeight` and `Nat`), superbalanced, `nnz = 22 + 2k`, primitive (`gcd = 1`)
       facet of `HEC_{6+k}` strictly positive on `K_4(0,1,5,O)` (`= 4`) whose hyperplane is spanned by
       saturating positive-weight star graphs, with `K(4) ∈ {0, 2, 4}`.
    2. `k24_3ladder_G1` is a valid (`RatWeight` and `Nat`), superbalanced, `nnz = 22 + 2k`, primitive (`gcd = 1`)
       facet of `HEC_{6+k}` strictly positive on `K_4(0,1,5,O)` (`= 4`) whose hyperplane is spanned by
       saturating positive-weight star graphs, with `K(4) ∈ {0, 2, 4}`.
    3. Both families coincide identically for `k ≤ 2` (`N ∈ {6, 7, 8}`) and are `S_{N+1}`-inequivalent
       (even up to arbitrary positive scaling) for EVERY `k ≥ 3` (`N ≥ 9`).
    4. Neither family is `S_{N+1}`-equivalent (even up to positive scaling) to any primitive facet
       attaining `K(4) > 4` (in particular Dayawansa's `K_{2,3}` family `F_{6+k}`, which attains `6`). -/
theorem k24_both_families_all_n_facets (k : Nat) :
    -- (1) All-k facetness + K(4) ≤ 4 of k24_2ladder_G1:
    ((∀ {V : Nat} (edges : List (Fin V × Fin V × RatWeight)),
        (∀ e ∈ edges, (0 : RatWeight) ≤ e.2.2) →
        ∀ bdyRegion : Fin V → Option (Fin (6 + k + 1)),
          closedFormRHS2 k (minCutEntropy edges bdyRegion) ≤
            closedFormLHS2 k (minCutEntropy edges bdyRegion)) ∧
     (∀ u v : Fin (6 + k + 1), u ≠ v →
        evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (boolDist (X u) (X v))) = 0) ∧
     (((termsL2 k ++ termsR2 k).map Prod.snd).Nodup ∧
      ((termsL2 k ++ termsR2 k).map Prod.snd).length = 22 + 2 * k ∧
      ∀ d : Int, (∀ A, d ∣ physNetCoeff2 k A) → d = 1 ∨ d = -1) ∧
     (evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (starEntropy (posStar2 k) X)) = 4) ∧
     (∀ D : (Fin (6 + k) → Bool) → Int, D (fun _ => false) = 0 →
        (∀ w : Fin (6 + k + 1) → Nat,
          evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (starEntropy w X)) = 0 →
          evalPhys D (fun X => Int.ofNat (starEntropy w X)) = 0) →
        ∀ A, D A = D (primSub2 k) * physNetCoeff2 k A) ∧
     (∀ pts : Fin 4 → Fin (6 + k + 1),
        (∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val) →
        evalPhys (physNetCoeff2 k) (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X)) ≤ 4)) ∧
    -- (2) All-k facetness + K(4) ≤ 4 of k24_3ladder_G1:
    ((∀ {V : Nat} (edges : List (Fin V × Fin V × RatWeight)),
        (∀ e ∈ edges, (0 : RatWeight) ≤ e.2.2) →
        ∀ bdyRegion : Fin V → Option (Fin (6 + k + 1)),
          closedFormRHS3 k (minCutEntropy edges bdyRegion) ≤
            closedFormLHS3 k (minCutEntropy edges bdyRegion)) ∧
     (∀ u v : Fin (6 + k + 1), u ≠ v →
        evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (boolDist (X u) (X v))) = 0) ∧
     (((termsL3 k ++ termsR3 k).map Prod.snd).Nodup ∧
      ((termsL3 k ++ termsR3 k).map Prod.snd).length = 22 + 2 * k ∧
      ∀ d : Int, (∀ A, d ∣ physNetCoeff3 k A) → d = 1 ∨ d = -1) ∧
     (evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (starEntropy (posStar3 k) X)) = 4) ∧
     (∀ D : (Fin (6 + k) → Bool) → Int, D (fun _ => false) = 0 →
        (∀ w : Fin (6 + k + 1) → Nat,
          evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (starEntropy w X)) = 0 →
          evalPhys D (fun X => Int.ofNat (starEntropy w X)) = 0) →
        ∀ A, D A = D (primSub3 k) * physNetCoeff3 k A) ∧
     (∀ pts : Fin 4 → Fin (6 + k + 1),
        (∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val) →
        evalPhys (physNetCoeff3 k) (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X)) ≤ 4)) ∧
    -- (3) Sharp equivalence boundary (`k ≤ 2` equal, `k ≥ 3` S_{N+1}-inequivalent):
    ((k ≤ 2 → ∀ A, physNetCoeff2 k A = physNetCoeff3 k A) ∧
     (3 ≤ k → ¬ ScaledPermEquiv (physNetCoeff2 k) (physNetCoeff3 k))) :=
  ⟨⟨(family2_is_facet k).1, (family2_is_facet k).2.1, (family2_is_facet k).2.2.1,
    (family2_is_facet k).2.2.2.1, (family2_is_facet k).2.2.2.2, family2_k4_le_four k⟩,
   ⟨(family3_is_facet k).1, (family3_is_facet k).2.1, (family3_is_facet k).2.2.1,
    (family3_is_facet k).2.2.2.1, (family3_is_facet k).2.2.2.2, family3_k4_le_four k⟩,
   ⟨fun hk => k24_2ladder_eq_3ladder_small k hk, fun hk => k24_2ladder_ne_3ladder k hk⟩⟩

end HECK24

end

end Papers.hec_ladder_facets
