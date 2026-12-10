module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.unconditional_subexp_factoring.MergedBaileyGraph
public import Papers.unconditional_subexp_factoring.ModeExpansion
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Weighted Bipartite Tensor Networks, Child Construction, and Exact Factorization Eq. (D.16)

This module formalizes OpenAI [378] Appendices D.4.3 and D.4.6 for `p = 2`:

1. **`WeightedBTN D P` & Exact Embedding of Any Bipartite `BTN` (`ofBTN`, `ofBTN_weightedZ`):**
   Generalizes `Papers.unconditional_subexp_factoring.MergedBailey.BTN` to `Fin`-indexed bipartite
   networks with
   vertex tensors tagged by their creation precisions `1 <= p_c <= P` over `D.UnramQuot p_c`,
   lifted canonically via `D.canonLift` / `D.canonLiftToDVR` (zero composition of entry
   evaluators across recursion depths!).
2. **Degree-0 Vertex Stripping (`stripIsolated`):**
   Absorbs isolated vertices into `scalar`, preserving `weightedZ`, `M`, and `maxDeg`
   while guaranteeing `nRow <= M` and `nCol <= M` inductively at every depth.
3. **Cauchy-Deformed Polynomial `FPolyField` & Shifted Integral Lift `FShiftedDVR` (Eq. (D.8)):**
   Proves `natDegree <= M * (2 * 2^a - 1)`, `FPolyField.eval 0 = D.dvrToField (rawWeightedZDVR G)`,
   and exact coincidence with `FShiftedDVR` over `D.UnramDVR[X]` and `FShiftedEvalQuot` over
   `D.UnramQuot P1`.
4. **General Product-Mode Extraction (`extractCoeff`, `prod_add_sum_eq_sum_extractCoeff`,
   `extractCoeff_dvd_of_mode_dvd`):**
   Purely combinatorial expansion of a product of affine linear forms in formal modes with
   exact `2^(sum w_m beta_m)` divisibility (zero `MvPolynomial` overhead!).
5. **Child Network Constructor (`buildChildBTN`) & Exact Factorization Theorem Eq. (D.16)
   (`exact_child_factorization_d16`):**
   Proves `M_child <= 6 * M / r` (`<= M / 8` for `r = 64`), `maxDeg_child <= max G.maxDeg (2 *
   2^a)`,
   retained creation precisions, and the exact identity in `D.UnramQuot P1`:
   `FShiftedEvalQuot G pk P1 t zeta_q = sum_{beta in validModeTuples} prod_{g : Fin r} Z(child g
   beta)`.
-/

public section

namespace Papers.unconditional_subexp_factoring.ChildFactorization

open scoped BigOperators
open Polynomial Papers.unconditional_subexp_factoring.MergedBailey
open Papers.unconditional_subexp_factoring.UnramifiedRing
open Papers.unconditional_subexp_factoring.CauchyKernel
open Papers.unconditional_subexp_factoring.CollisionPacking
open Papers.unconditional_subexp_factoring.ModeExpansion

/-! ### 1. Ring-Valued Bipartite Tensor Networks (`WeightedBTN`) -/

/-- A `Fin`-indexed bipartite weighted tensor network at working precision `P` over `O / (2^P)`,
with every vertex tensor tagged by its creation precision `1 <= p_c <= P` (OpenAI [378] D.4.1). -/
structure WeightedBTN (D : UnramData 2) (P : ℕ) where
  /-- Number of Color-0 (row) vertices. -/
  nRow : ℕ
  /-- Number of Color-1 (column) vertices. -/
  nCol : ℕ
  /-- Number of edges `M`. -/
  M : ℕ
  /-- Row endpoint of each edge. -/
  rowOf : Fin M → Fin nRow
  /-- Column endpoint of each edge. -/
  colOf : Fin M → Fin nCol
  /-- Accumulated scalar prefactor in `O / (2^P)`. -/
  scalar : D.UnramQuot P
  /-- Creation precision `p_c` of each row vertex tensor. -/
  rowPrec : Fin nRow → ℕ
  /-- Creation precision `p_c` of each column vertex tensor. -/
  colPrec : Fin nCol → ℕ
  hRowPrec : ∀ u, 1 ≤ rowPrec u ∧ rowPrec u ≤ P
  hColPrec : ∀ v, 1 ≤ colPrec v ∧ colPrec v ≤ P
  /-- Local tensor evaluator at each row vertex over `O / (2^(rowPrec u))`. -/
  rowVal : (u : Fin nRow) → ({e : Fin M // rowOf e = u} → Bool) → D.UnramQuot (rowPrec u)
  /-- Local tensor evaluator at each column vertex over `O / (2^(colPrec v))`. -/
  colVal : (v : Fin nCol) → ({e : Fin M // colOf e = v} → Bool) → D.UnramQuot (colPrec v)

namespace WeightedBTN

variable {D : UnramData 2} {P : ℕ}

/-- Degree of row vertex `u` in a `WeightedBTN`. -/
@[expose] def rowDeg (G : WeightedBTN D P) (u : Fin G.nRow) : ℕ :=
  (Finset.univ.filter (fun e : Fin G.M => G.rowOf e = u)).card

/-- Degree of column vertex `v` in a `WeightedBTN`. -/
@[expose] def colDeg (G : WeightedBTN D P) (v : Fin G.nCol) : ℕ :=
  (Finset.univ.filter (fun e : Fin G.M => G.colOf e = v)).card

/-- Maximum vertex degree of a `WeightedBTN`. -/
@[expose] def maxDeg (G : WeightedBTN D P) : ℕ :=
  max (Finset.univ.sup G.rowDeg) (Finset.univ.sup G.colDeg)

lemma rowDeg_le_maxDeg (G : WeightedBTN D P) (u : Fin G.nRow) : G.rowDeg u ≤ G.maxDeg :=
  le_trans (Finset.le_sup (Finset.mem_univ u)) (le_max_left _ _)

lemma colDeg_le_maxDeg (G : WeightedBTN D P) (v : Fin G.nCol) : G.colDeg v ≤ G.maxDeg :=
  le_trans (Finset.le_sup (Finset.mem_univ v)) (le_max_right _ _)

/-- Product of lifted row-vertex tensors over `D.UnramDVR`. -/
noncomputable def rowProdDVR (G : WeightedBTN D P) (Y : Fin G.M → Bool) : D.UnramDVR :=
  ∏ u : Fin G.nRow, D.canonLiftToDVR (G.rowVal u (fun e => Y e.1))

/-- Product of lifted column-vertex tensors over `D.UnramDVR`. -/
noncomputable def colProdDVR (G : WeightedBTN D P) (X : Fin G.M → Bool) : D.UnramDVR :=
  ∏ v : Fin G.nCol, D.canonLiftToDVR (G.colVal v (fun e => X e.1))

/-- Unscaled partition function of `G` over `D.UnramDVR`. -/
noncomputable def rawWeightedZDVR (G : WeightedBTN D P) : D.UnramDVR :=
  ∑ x : Fin G.M → Bool, G.rowProdDVR x * G.colProdDVR x

/-- Unscaled partition function projected into `D.UnramQuot P1`. -/
@[expose] noncomputable def rawWeightedZAt (G : WeightedBTN D P) (P1 : ℕ) : D.UnramQuot P1 :=
  ∑ x : Fin G.M → Bool,
    (∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => x e.1))) *
    (∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => x e.1)))

/-- Unscaled partition function at working precision `P`. -/
noncomputable abbrev rawWeightedZ (G : WeightedBTN D P) : D.UnramQuot P :=
  G.rawWeightedZAt P

/-- Full scaled partition function `scalar * rawWeightedZ` in `O/(2^P)`. -/
@[expose] noncomputable def weightedZ (G : WeightedBTN D P) : D.UnramQuot P :=
  G.scalar * G.rawWeightedZ

lemma dvrToQuot_rowProdDVR (G : WeightedBTN D P) {P1 : ℕ} (hP1 : 1 ≤ P1) (Y : Fin G.M → Bool) :
    D.dvrToQuot P1 (G.rowProdDVR Y) =
      ∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => Y e.1)) := by
  unfold rowProdDVR
  rw [map_prod]
  exact Finset.prod_congr rfl (fun u _ => D.dvrToQuot_canonLiftToDVR hP1 _)

lemma dvrToQuot_colProdDVR (G : WeightedBTN D P) {P1 : ℕ} (hP1 : 1 ≤ P1) (X : Fin G.M → Bool) :
    D.dvrToQuot P1 (G.colProdDVR X) =
      ∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => X e.1)) := by
  unfold colProdDVR
  rw [map_prod]
  exact Finset.prod_congr rfl (fun v _ => D.dvrToQuot_canonLiftToDVR hP1 _)

theorem dvrToQuot_rawWeightedZDVR (G : WeightedBTN D P) {P1 : ℕ} (hP1 : 1 ≤ P1) :
    D.dvrToQuot P1 G.rawWeightedZDVR = G.rawWeightedZAt P1 := by
  unfold rawWeightedZDVR rawWeightedZAt
  rw [map_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [map_mul, G.dvrToQuot_rowProdDVR hP1, G.dvrToQuot_colProdDVR hP1]

end WeightedBTN

/-! ### 2. Exact Embedding of Any Bipartite `BTN` into `WeightedBTN D P` -/

lemma canonLift_zero (D : UnramData 2) {P0 P1 : ℕ} :
    D.canonLift (P0 := P0) (P1 := P1) 0 = 0 := by
  unfold UnramData.canonLift UnramData.ofCoordsQuot
  have hsum : (∑ i : Fin D.dExt,
      Polynomial.monomial i.val ((D.coordsQuot P0 0 i).val : ZMod (2 ^ P1))) = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hc : D.coordsQuot P0 0 i = 0 := by simp [UnramData.coordsQuot]
    rw [hc]
    have : NeZero (2 ^ P0) := ⟨pow_ne_zero P0 (by norm_num)⟩
    simp only [ZMod.val_zero, Nat.cast_zero, Polynomial.monomial_zero_right]
  rw [hsum, map_zero]

lemma canonLift_one (D : UnramData 2) {P0 P1 : ℕ} (hP0 : 1 ≤ P0) :
    D.canonLift (P0 := P0) (P1 := P1) 1 = 1 := by
  have hone : ∀ Q : ℕ, (1 : D.UnramQuot Q) =
      D.ofCoordsQuot Q (fun i : Fin D.dExt => if i.val = 0 then (1 : ZMod (2 ^ Q)) else 0) := by
    intro Q
    unfold UnramData.ofCoordsQuot
    rw [Finset.sum_eq_single (⟨0, D.deg_pos⟩ : Fin D.dExt)]
    · simp
    · intro i _ hne
      have h0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [h0]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have h1 : D.coordsQuot P0 1 = fun i : Fin D.dExt => if i.val =
    0 then (1 : ZMod (2 ^ P0)) else 0 := by
    funext i
    rw [hone P0, D.coordsQuot_ofCoordsQuot hP0]
  unfold UnramData.canonLift
  rw [h1, hone P1]
  congr 1
  funext i
  have : NeZero (2 ^ P0) := ⟨pow_ne_zero P0 (by norm_num)⟩
  have h2gt : 1 < 2 ^ P0 := one_lt_pow₀ (by norm_num) (by omega)
  have : Fact (1 < 2 ^ P0) := ⟨h2gt⟩
  by_cases hi : i.val = 0
  · simp [hi, ZMod.val_one]
  · simp [hi]

theorem coordsQuot_natCast_zero (D : UnramData 2) {P : ℕ} (hP : 1 ≤ P) (n : ℕ) (hn : n < 2 ^ P) :
    (D.coordsQuot P (n : D.UnramQuot P) ⟨0, D.deg_pos⟩).val = n := by
  have hcast : (n : D.UnramQuot P) =
      D.ofCoordsQuot P (fun i : Fin D.dExt => if i.val = 0 then (n : ZMod (2 ^ P)) else 0) := by
    unfold UnramData.ofCoordsQuot
    rw [Finset.sum_eq_single (⟨0, D.deg_pos⟩ : Fin D.dExt)]
    · simp
    · intro i _ hne
      have h0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [h0]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hcast, D.coordsQuot_ofCoordsQuot hP]
  simp only [↓reduceIte]
  have : NeZero (2 ^ P) := ⟨pow_ne_zero P (by norm_num)⟩
  exact ZMod.val_natCast_of_lt hn

/-- Finset of Color-0 (row) vertices of a bipartite `BTN`. -/
def btnRowSet (G : BTN) : Finset G.V := Finset.univ.filter (fun v : G.V => G.bipartite v = false)
/-- Finset of Color-1 (column) vertices of a bipartite `BTN`. -/
def btnColSet (G : BTN) : Finset G.V := Finset.univ.filter (fun v : G.V => G.bipartite v = true)

/-- Canonical `Fin` enumeration of row vertices of `G`. -/
noncomputable def btnRowEquiv (G : BTN) : {v : G.V // v ∈ btnRowSet G} ≃ Fin (btnRowSet G).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (btnRowSet G))

/-- Canonical `Fin` enumeration of column vertices of `G`. -/
noncomputable def btnColEquiv (G : BTN) : {v : G.V // v ∈ btnColSet G} ≃ Fin (btnColSet G).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (btnColSet G))

/-- Canonical `Fin` enumeration of edges of `G`. -/
noncomputable def btnEdgeEquiv (G : BTN) : G.E ≃ Fin G.edgeCount :=
  Fintype.equivFin G.E

/-- Color-0 (row) endpoint of edge `e` under a proper 2-coloring. -/
def btnRowEnd (G : BTN) (hBip : G.IsProperTwoColoring) (e : G.E) : {v : G.V // v ∈ btnRowSet G} :=
  if h : G.bipartite (G.src e) = false then
    ⟨G.src e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  else
    ⟨G.dst e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hne := hBip e
      cases h1 : G.bipartite (G.src e) <;> cases h2 : G.bipartite (G.dst e) <;> simp_all⟩⟩

/-- Color-1 (column) endpoint of edge `e` under a proper 2-coloring. -/
def btnColEnd (G : BTN) (hBip : G.IsProperTwoColoring) (e : G.E) : {v : G.V // v ∈ btnColSet G} :=
  if h : G.bipartite (G.src e) = false then
    ⟨G.dst e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hne := hBip e
      cases h1 : G.bipartite (G.src e) <;> cases h2 : G.bipartite (G.dst e) <;> simp_all⟩⟩
  else
    ⟨G.src e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      cases h1 : G.bipartite (G.src e) <;> simp_all⟩⟩

/-- Embed ANY bipartite `BTN` `G` (`G.IsProperTwoColoring`) into a `Fin`-indexed `WeightedBTN D P`
at precision `P >= 1` with `{0, 1}` vertex weights. -/
@[expose] noncomputable def ofBTN (D : UnramData 2) {P : ℕ} (hP : 1 ≤ P)
    (G : BTN) (hBip : G.IsProperTwoColoring) : WeightedBTN D P where
  nRow := (btnRowSet G).card
  nCol := (btnColSet G).card
  M := G.edgeCount
  rowOf e := btnRowEquiv G (btnRowEnd G hBip ((btnEdgeEquiv G).symm e))
  colOf e := btnColEquiv G (btnColEnd G hBip ((btnEdgeEquiv G).symm e))
  scalar := 1
  rowPrec _ := P
  colPrec _ := P
  hRowPrec _ := ⟨hP, le_rfl⟩
  hColPrec _ := ⟨hP, le_rfl⟩
  rowVal u f :=
    let v := ((btnRowEquiv G).symm u).1
    let g : G.incidentEdges v → Bool := fun e =>
      f ⟨btnEdgeEquiv G e.1, by
        have hv : G.bipartite v = false := (Finset.mem_filter.mp ((btnRowEquiv G).symm u).2).2
        have hinc : G.src e.1 = v ∨ G.dst e.1 = v := (Finset.mem_filter.mp e.2).2
        have hre : (btnRowEnd G hBip e.1).1 = v := by
          unfold btnRowEnd
          rcases hinc with hs | hd
          · have hsf : G.bipartite (G.src e.1) = false := by rw [hs]; exact hv
            rw [dite_eq_left hsf]; exact hs
          · have hne := hBip e.1
            have hst : ¬ (G.bipartite (G.src e.1) = false) := by
              intro hsf; apply hne; rw [hsf, hd, hv]
            rw [dite_eq_right hst]; exact hd
        rw [(btnEdgeEquiv G).symm_apply_apply]
        have : btnRowEnd G hBip e.1 = (btnRowEquiv G).symm u := Subtype.ext hre
        rw [this, (btnRowEquiv G).apply_symm_apply]⟩
    if G.vertexPred v g then 1 else 0
  colVal u f :=
    let v := ((btnColEquiv G).symm u).1
    let g : G.incidentEdges v → Bool := fun e =>
      f ⟨btnEdgeEquiv G e.1, by
        have hv : G.bipartite v = true := (Finset.mem_filter.mp ((btnColEquiv G).symm u).2).2
        have hinc : G.src e.1 = v ∨ G.dst e.1 = v := (Finset.mem_filter.mp e.2).2
        have hce : (btnColEnd G hBip e.1).1 = v := by
          unfold btnColEnd
          rcases hinc with hs | hd
          · have hst : ¬ (G.bipartite (G.src e.1) = false) := by rw [hs, hv]; decide
            rw [dite_eq_right hst]; exact hs
          · have hne := hBip e.1
            have hsf : G.bipartite (G.src e.1) = false := by
              cases h1 : G.bipartite (G.src e.1)
              · rfl
              · exfalso; apply hne; rw [h1, hd, hv]
            rw [dite_eq_left hsf]; exact hd
        rw [(btnEdgeEquiv G).symm_apply_apply]
        have : btnColEnd G hBip e.1 = (btnColEquiv G).symm u := Subtype.ext hce
        rw [this, (btnColEquiv G).apply_symm_apply]⟩
    if G.vertexPred v g then 1 else 0

lemma ofBTN_M (D : UnramData 2) {P : ℕ} (hP : 1 ≤ P) (G : BTN) (hBip : G.IsProperTwoColoring) :
    (ofBTN D hP G hBip).M = G.edgeCount := rfl

lemma ofBTN_nRow_add_nCol (D : UnramData 2) {P : ℕ} (hP : 1 ≤ P) (G : BTN)
    (hBip : G.IsProperTwoColoring) :
    (ofBTN D hP G hBip).nRow + (ofBTN D hP G hBip).nCol = Fintype.card G.V := by
  change (btnRowSet G).card + (btnColSet G).card = Fintype.card G.V
  have hdisj : Disjoint (btnRowSet G) (btnColSet G) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [btnRowSet, btnColSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; cases h2
  have hunion : btnRowSet G ∪ btnColSet G = Finset.univ := by
    ext v; simp only [btnRowSet, btnColSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    cases G.bipartite v <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

lemma ofBTN_maxDeg_le (D : UnramData 2) {P : ℕ} (hP : 1 ≤ P) (G : BTN)
    (hBip : G.IsProperTwoColoring) :
    (ofBTN D hP G hBip).maxDeg ≤ G.maxDeg := by
  unfold WeightedBTN.maxDeg
  refine max_le (Finset.sup_le fun u _ => ?_) (Finset.sup_le fun u _ => ?_)
  · let v := ((btnRowEquiv G).symm u).1
    have hdeg_le : (ofBTN D hP G hBip).rowDeg u ≤ G.deg v := by
      unfold WeightedBTN.rowDeg BTN.deg BTN.incidentEdges incidentSet
      refine Finset.card_le_card_of_injOn (fun e => (btnEdgeEquiv G).symm e) ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        have h1 : (btnRowEnd G hBip ((btnEdgeEquiv G).symm e)).1 = v := by
          have := congrArg (fun x => ((btnRowEquiv G).symm x).1) he
          simpa [ofBTN, v] using this
        unfold btnRowEnd at h1
        split_ifs at h1
        · exact Or.inl h1
        · exact Or.inr h1
      · intro e1 _ e2 _ h; exact (btnEdgeEquiv G).symm.injective h
    exact le_trans hdeg_le (Finset.le_sup (f := G.deg) (Finset.mem_univ v))
  · let v := ((btnColEquiv G).symm u).1
    have hdeg_le : (ofBTN D hP G hBip).colDeg u ≤ G.deg v := by
      unfold WeightedBTN.colDeg BTN.deg BTN.incidentEdges incidentSet
      refine Finset.card_le_card_of_injOn (fun e => (btnEdgeEquiv G).symm e) ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        have h1 : (btnColEnd G hBip ((btnEdgeEquiv G).symm e)).1 = v := by
          have := congrArg (fun x => ((btnColEquiv G).symm x).1) he
          simpa [ofBTN, v] using this
        unfold btnColEnd at h1
        split_ifs at h1
        · exact Or.inr h1
        · exact Or.inl h1
      · intro e1 _ e2 _ h; exact (btnEdgeEquiv G).symm.injective h
    exact le_trans hdeg_le (Finset.le_sup (f := G.deg) (Finset.mem_univ v))

/-- **Exact Embedding Theorem:** The weighted partition function of `ofBTN D hP G hBip` equals
`(G.Z : D.UnramQuot P)`. -/
theorem ofBTN_weightedZ (D : UnramData 2) {P : ℕ} (hP : 1 ≤ P)
    (G : BTN) (hBip : G.IsProperTwoColoring) :
    (ofBTN D hP G hBip).weightedZ = (G.Z : D.UnramQuot P) := by
  have hcl : ∀ b : Bool, D.canonLift (P0 := P) (P1 := P) (if b then (1 : D.UnramQuot P) else 0) =
      if b then 1 else 0 := by
    intro b; cases b
    · simpa using canonLift_zero D (P0 := P) (P1 := P)
    · simpa using canonLift_one D (P0 := P) (P1 := P) hP
  unfold WeightedBTN.weightedZ WeightedBTN.rawWeightedZ WeightedBTN.rawWeightedZAt
  change 1 * ∑ x : Fin G.edgeCount → Bool, _ = (G.Z : D.UnramQuot P)
  rw [one_mul]
  let eqAssign : (G.E → Bool) ≃ (Fin G.edgeCount → Bool) :=
    Equiv.arrowCongr (btnEdgeEquiv G) (Equiv.refl Bool)
  rw [← Equiv.sum_comp eqAssign]
  have hterm : ∀ x : G.E → Bool,
      (∏ u : Fin (ofBTN D hP G hBip).nRow,
          D.canonLift (P1 := P) ((ofBTN D hP G hBip).rowVal u (fun e => eqAssign x e.1))) *
      (∏ u : Fin (ofBTN D hP G hBip).nCol,
          D.canonLift (P1 := P) ((ofBTN D hP G hBip).colVal u (fun e => eqAssign x e.1))) =
        if ∀ v : G.V, G.vertexPred v (G.restrict x (G.incidentEdges v)) = true then 1 else 0 := by
    intro x
    have hrow_prod :
        ∏ u : Fin (ofBTN D hP G hBip).nRow,
            D.canonLift (P1 := P) ((ofBTN D hP G hBip).rowVal u (fun e => eqAssign x e.1)) =
          ∏ v ∈ btnRowSet G, if G.vertexPred v (G.restrict x (G.incidentEdges v)) =
            true then (1 : D.UnramQuot P) else 0 := by
      have h1 : ∀ u : Fin (btnRowSet G).card,
          D.canonLift (P1 := P) ((ofBTN D hP G hBip).rowVal u (fun e => eqAssign x e.1)) =
            if G.vertexPred ((btnRowEquiv G).symm u).1
                (G.restrict x (G.incidentEdges ((btnRowEquiv G).symm u).1)) = true
            then (1 : D.UnramQuot P) else 0 := by
        intro u
        dsimp only [ofBTN]
        rw [hcl]
        have hf :
            (fun e : G.incidentEdges ((btnRowEquiv G).symm u).1 =>
              eqAssign x (btnEdgeEquiv G e.1)) =
            G.restrict x (G.incidentEdges ((btnRowEquiv G).symm u).1) := by
          funext e; simp [eqAssign, BTN.restrict]
        simp [hf]
      change ∏ u : Fin (btnRowSet G).card, _ = _
      simp_rw [h1]
      rw [← Finset.prod_attach (btnRowSet G)]
      exact Equiv.prod_comp (btnRowEquiv G).symm
        (fun v : {v // v ∈ btnRowSet G} =>
          if G.vertexPred v.1 (G.restrict x (G.incidentEdges v.1)) =
            true then (1 : D.UnramQuot P) else 0)
    have hcol_prod :
        ∏ u : Fin (ofBTN D hP G hBip).nCol,
            D.canonLift (P1 := P) ((ofBTN D hP G hBip).colVal u (fun e => eqAssign x e.1)) =
          ∏ v ∈ btnColSet G, if G.vertexPred v (G.restrict x (G.incidentEdges v)) =
            true then (1 : D.UnramQuot P) else 0 := by
      have h1 : ∀ u : Fin (btnColSet G).card,
          D.canonLift (P1 := P) ((ofBTN D hP G hBip).colVal u (fun e => eqAssign x e.1)) =
            if G.vertexPred ((btnColEquiv G).symm u).1
                (G.restrict x (G.incidentEdges ((btnColEquiv G).symm u).1)) = true
            then (1 : D.UnramQuot P) else 0 := by
        intro u
        dsimp only [ofBTN]
        rw [hcl]
        have hf :
            (fun e : G.incidentEdges ((btnColEquiv G).symm u).1 =>
              eqAssign x (btnEdgeEquiv G e.1)) =
            G.restrict x (G.incidentEdges ((btnColEquiv G).symm u).1) := by
          funext e; simp [eqAssign, BTN.restrict]
        simp [hf]
      change ∏ u : Fin (btnColSet G).card, _ = _
      simp_rw [h1]
      rw [← Finset.prod_attach (btnColSet G)]
      exact Equiv.prod_comp (btnColEquiv G).symm
        (fun v : {v // v ∈ btnColSet G} =>
          if G.vertexPred v.1 (G.restrict x (G.incidentEdges v.1)) =
            true then (1 : D.UnramQuot P) else 0)
    rw [hrow_prod, hcol_prod]
    have hdisj : Disjoint (btnRowSet G) (btnColSet G) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [btnRowSet, btnColSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      rw [hv1] at hv2; cases hv2
    have hunion : btnRowSet G ∪ btnColSet G = Finset.univ := by
      ext v; simp only [btnRowSet, btnColSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      cases G.bipartite v <;> simp
    rw [← Finset.prod_union hdisj, hunion]
    by_cases hall : ∀ v : G.V, G.vertexPred v (G.restrict x (G.incidentEdges v)) = true
    · rw [ite_eq_left hall]
      exact Finset.prod_eq_one (fun v _ => by rw [ite_eq_left (hall v)])
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨v0, hv0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ v0) (by rw [ite_eq_right hv0])
  change ∑ x : G.E → Bool,
      (∏ u : Fin (ofBTN D hP G hBip).nRow,
          D.canonLift (P1 := P) ((ofBTN D hP G hBip).rowVal u (fun e => eqAssign x e.1))) *
      (∏ u : Fin (ofBTN D hP G hBip).nCol,
          D.canonLift (P1 := P) ((ofBTN D hP G hBip).colVal u (fun e => eqAssign x e.1))) = _
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  simp [BTN.Z]

/-! ### 3. Isolated-Vertex Stripping (`stripIsolated`) -/

/-- Non-isolated (degree > 0) row vertices of `G`. -/
@[expose] def stripActRow {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) : Finset (Fin G.nRow) :=
  Finset.univ.filter (fun u : Fin G.nRow => 0 < G.rowDeg u)

/-- Isolated (degree 0) row vertices of `G`. -/
def stripIsoRow {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) : Finset (Fin G.nRow) :=
  Finset.univ.filter (fun u : Fin G.nRow => G.rowDeg u = 0)

/-- Non-isolated (degree > 0) column vertices of `G`. -/
@[expose] def stripActCol {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) : Finset (Fin G.nCol) :=
  Finset.univ.filter (fun v : Fin G.nCol => 0 < G.colDeg v)

/-- Isolated (degree 0) column vertices of `G`. -/
def stripIsoCol {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) : Finset (Fin G.nCol) :=
  Finset.univ.filter (fun v : Fin G.nCol => G.colDeg v = 0)

/-- Canonical `Fin` enumeration of active row vertices. -/
noncomputable def stripRowEquiv {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) :
    {u : Fin G.nRow // u ∈ stripActRow G} ≃ Fin (stripActRow G).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (stripActRow G))

/-- Canonical `Fin` enumeration of active column vertices. -/
noncomputable def stripColEquiv {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) :
    {v : Fin G.nCol // v ∈ stripActCol G} ≃ Fin (stripActCol G).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (stripActCol G))

/-- Strip all degree-0 vertices from a `WeightedBTN D P`, absorbing their constant tensor values
into `scalar`. Preserves `weightedZ`, `M`,
  and `maxDeg` while guaranteeing `nRow <= M` and `nCol <= M`. -/
@[expose] noncomputable def stripIsolated {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P)
    : WeightedBTN D P where
  nRow := (stripActRow G).card
  nCol := (stripActCol G).card
  M := G.M
  rowOf e := stripRowEquiv G ⟨G.rowOf e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩
  colOf e := stripColEquiv G ⟨G.colOf e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩
  scalar := G.scalar *
    (∏ u ∈ stripIsoRow G, D.canonLift (P1 := P) (G.rowVal u (fun _ => false))) *
    (∏ v ∈ stripIsoCol G, D.canonLift (P1 := P) (G.colVal v (fun _ => false)))
  rowPrec u := G.rowPrec ((stripRowEquiv G).symm u).1
  colPrec v := G.colPrec ((stripColEquiv G).symm v).1
  hRowPrec u := G.hRowPrec ((stripRowEquiv G).symm u).1
  hColPrec v := G.hColPrec ((stripColEquiv G).symm v).1
  rowVal u f :=
    G.rowVal ((stripRowEquiv G).symm u).1 (fun e => f ⟨e.1, by
      have hsub : (⟨G.rowOf e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pos.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩ :
          {x // x ∈ stripActRow G}) = (stripRowEquiv G).symm u := Subtype.ext e.2
      change stripRowEquiv G _ = u
      rw [hsub, (stripRowEquiv G).apply_symm_apply]⟩)
  colVal v f :=
    G.colVal ((stripColEquiv G).symm v).1 (fun e => f ⟨e.1, by
      have hsub : (⟨G.colOf e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pos.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩ :
          {x // x ∈ stripActCol G}) = (stripColEquiv G).symm v := Subtype.ext e.2
      change stripColEquiv G _ = v
      rw [hsub, (stripColEquiv G).apply_symm_apply]⟩)

lemma stripIsolated_M {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) :
    (stripIsolated G).M = G.M := rfl

lemma stripIsolated_nRow_le {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) :
    (stripIsolated G).nRow ≤ G.M := by
  change (stripActRow G).card ≤ G.M
  have h1 : (stripActRow G).card ≤ ∑ u ∈ stripActRow G, G.rowDeg u := by
    calc (stripActRow G).card = ∑ _u ∈ stripActRow G, 1 := by simp
      _ ≤ ∑ u ∈ stripActRow G, G.rowDeg u :=
          Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2)
  have h2 : ∑ u ∈ stripActRow G, G.rowDeg u ≤ ∑ u : Fin G.nRow, G.rowDeg u :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h3 : ∑ u : Fin G.nRow, G.rowDeg u = G.M := by
    unfold WeightedBTN.rowDeg
    have h := Finset.card_eq_sum_card_fiberwise (f := G.rowOf)
      (s := (Finset.univ : Finset (Fin G.M))) (t := (Finset.univ : Finset (Fin G.nRow)))
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  omega

lemma stripIsolated_nCol_le {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) :
    (stripIsolated G).nCol ≤ G.M := by
  change (stripActCol G).card ≤ G.M
  have h1 : (stripActCol G).card ≤ ∑ v ∈ stripActCol G, G.colDeg v := by
    calc (stripActCol G).card = ∑ _v ∈ stripActCol G, 1 := by simp
      _ ≤ ∑ v ∈ stripActCol G, G.colDeg v :=
          Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
  have h2 : ∑ v ∈ stripActCol G, G.colDeg v ≤ ∑ v : Fin G.nCol, G.colDeg v :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h3 : ∑ v : Fin G.nCol, G.colDeg v = G.M := by
    unfold WeightedBTN.colDeg
    have h := Finset.card_eq_sum_card_fiberwise (f := G.colOf)
      (s := (Finset.univ : Finset (Fin G.M))) (t := (Finset.univ : Finset (Fin G.nCol)))
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  omega

lemma stripIsolated_maxDeg_le {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) :
    (stripIsolated G).maxDeg ≤ G.maxDeg := by
  unfold WeightedBTN.maxDeg
  refine max_le (Finset.sup_le fun u _ => ?_) (Finset.sup_le fun v _ => ?_)
  · let u' : Fin (stripActRow G).card := u
    have heq : (stripIsolated G).rowDeg u = G.rowDeg ((stripRowEquiv G).symm u').1 := by
      unfold WeightedBTN.rowDeg
      refine Finset.card_bij (fun e _ => e) ?_ (fun _ _ _ _ h => h) ?_
      · intro e he
        have h := (Finset.mem_filter.mp he).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 := congrArg (fun x => ((stripRowEquiv G).symm x).1) h
        simpa [stripIsolated, u'] using h1
      · intro e he
        have h := (Finset.mem_filter.mp he).2
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hsub : (⟨G.rowOf e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩ :
            {x // x ∈ stripActRow G}) = (stripRowEquiv G).symm u' := Subtype.ext h
        change stripRowEquiv G _ = u'
        rw [hsub, (stripRowEquiv G).apply_symm_apply]
    rw [heq]; exact G.rowDeg_le_maxDeg _
  · let v' : Fin (stripActCol G).card := v
    have heq : (stripIsolated G).colDeg v = G.colDeg ((stripColEquiv G).symm v').1 := by
      unfold WeightedBTN.colDeg
      refine Finset.card_bij (fun e _ => e) ?_ (fun _ _ _ _ h => h) ?_
      · intro e he
        have h := (Finset.mem_filter.mp he).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 := congrArg (fun x => ((stripColEquiv G).symm x).1) h
        simpa [stripIsolated, v'] using h1
      · intro e he
        have h := (Finset.mem_filter.mp he).2
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hsub : (⟨G.colOf e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩ :
            {x // x ∈ stripActCol G}) = (stripColEquiv G).symm v' := Subtype.ext h
        change stripColEquiv G _ = v'
        rw [hsub, (stripColEquiv G).apply_symm_apply]
    rw [heq]; exact G.colDeg_le_maxDeg _

theorem stripIsolated_weightedZ {D : UnramData 2} {P : ℕ} (G : WeightedBTN D P) :
    (stripIsolated G).weightedZ = G.weightedZ := by
  have hRowSplit : ∀ x : Fin G.M → Bool,
      ∏ u : Fin G.nRow, D.canonLift (P1 := P) (G.rowVal u (fun e => x e.1)) =
        (∏ u ∈ stripIsoRow G, D.canonLift (P1 := P) (G.rowVal u (fun _ => false))) *
        (∏ u : Fin (stripIsolated G).nRow,
            D.canonLift (P1 := P) ((stripIsolated G).rowVal u (fun e => x e.1))) := by
    intro x
    have hdisj : Disjoint (stripIsoRow G) (stripActRow G) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [stripIsoRow, stripActRow, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hunion : stripIsoRow G ∪ stripActRow G = Finset.univ := by
      ext u; simp only [stripIsoRow, stripActRow, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ,
        true_and, iff_true]; omega
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl (fun u hu => ?_)
      have h0 : G.rowDeg u = 0 := (Finset.mem_filter.mp hu).2
      have hfn : (fun e : {e : Fin G.M // G.rowOf e = u} => x e.1) = (fun _ => false) := by
        funext e; exfalso
        have hpos : 0 < G.rowDeg u :=
          Finset.card_pos.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
        omega
      rw [hfn]
    · rw [← Finset.prod_attach (stripActRow G)]
      exact (Equiv.prod_comp (stripRowEquiv G).symm (fun u : {u // u ∈ stripActRow G} =>
        D.canonLift (P1 := P) (G.rowVal u.1 (fun e => x e.1)))).symm
  have hColSplit : ∀ x : Fin G.M → Bool,
      ∏ v : Fin G.nCol, D.canonLift (P1 := P) (G.colVal v (fun e => x e.1)) =
        (∏ v ∈ stripIsoCol G, D.canonLift (P1 := P) (G.colVal v (fun _ => false))) *
        (∏ v : Fin (stripIsolated G).nCol,
            D.canonLift (P1 := P) ((stripIsolated G).colVal v (fun e => x e.1))) := by
    intro x
    have hdisj : Disjoint (stripIsoCol G) (stripActCol G) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [stripIsoCol, stripActCol, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hunion : stripIsoCol G ∪ stripActCol G = Finset.univ := by
      ext v; simp only [stripIsoCol, stripActCol, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ,
        true_and, iff_true]; omega
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl (fun v hv => ?_)
      have h0 : G.colDeg v = 0 := (Finset.mem_filter.mp hv).2
      have hfn : (fun e : {e : Fin G.M // G.colOf e = v} => x e.1) = (fun _ => false) := by
        funext e; exfalso
        have hpos : 0 < G.colDeg v :=
          Finset.card_pos.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
        omega
      rw [hfn]
    · rw [← Finset.prod_attach (stripActCol G)]
      exact (Equiv.prod_comp (stripColEquiv G).symm (fun v : {v // v ∈ stripActCol G} =>
        D.canonLift (P1 := P) (G.colVal v.1 (fun e => x e.1)))).symm
  unfold WeightedBTN.weightedZ WeightedBTN.rawWeightedZ WeightedBTN.rawWeightedZAt
  change (G.scalar * _ * _) * ∑ x : Fin G.M → Bool, _ = G.scalar * ∑ x : Fin G.M → Bool, _
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hRowSplit x, hColSplit x]
  ring

/-! ### 4. Deformed Polynomial `FPolyField` and Shifted Integral `FShiftedDVR` (Eq. (D.8)) -/

/-- Affine bit indicator `aff false z = 1 - z`, `aff true z = z`. -/
@[expose] def aff {R : Type*} [Ring R] (b : Bool) (z : R) : R :=
  if b then z else 1 - z

lemma aff_map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (b : Bool) (z : R) :
    φ (aff b z) = aff b (φ z) := by
  cases b <;> simp [aff]

lemma aff_natDegree_le {R : Type*} [Ring R] (b : Bool) (P : R[X]) :
    (aff b P).natDegree ≤ P.natDegree := by
  cases b
  · simp only [aff, Bool.false_eq_true, ↓reduceIte]
    exact (Polynomial.natDegree_sub_le 1 P).trans (by simp)
  · simp [aff]

section DeformedPoly

variable {D : UnramData 2} {P r a : ℕ}
variable (G : WeightedBTN D P) (pk : PacketPacking G.rowOf G.colOf r a)

/-- Cauchy-deformed weight polynomial for edge `e` over `K[X]`. -/
noncomputable def WRowField (e : Fin G.M) (xBits : Fin G.M → Bool) : D.UnramField[X] :=
  ∑ e' ∈ Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pk.edgePkt e),
    if xBits e' then
      (WPoly 2 a ((pk.edgeSlot e').val - (pk.edgeSlot e).val)).map (AdjoinRoot.of D.fRat)
    else 0

/-- Global Cauchy-deformed partition polynomial `F(X)` over `K[X]`. -/
noncomputable def FPolyField : D.UnramField[X] :=
  ∑ xBits : Fin G.M → Bool, ∑ yBits : Fin G.M → Bool,
    C (D.dvrToField (G.rowProdDVR yBits * G.colProdDVR xBits)) *
      ∏ e : Fin G.M, aff (yBits e) (WRowField G pk e xBits)

/-- Shifted integral weight polynomial for edge `e` over `O[X]`. -/
noncomputable def WRowShiftedDVR (t : ℤ) (e : Fin G.M) (xBits : Fin G.M → Bool) : D.UnramDVR[X] :=
  ∑ e' ∈ Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pk.edgePkt e),
    if xBits e' then WShiftedDVR D a t ((pk.edgeSlot e').val - (pk.edgeSlot e).val) else 0

/-- Shifted integral deformed polynomial `F(t + 2^(a+1) X)` over `O[X]`. -/
noncomputable def FShiftedDVR (t : ℤ) : D.UnramDVR[X] :=
  ∑ xBits : Fin G.M → Bool, ∑ yBits : Fin G.M → Bool,
    C (G.rowProdDVR yBits * G.colProdDVR xBits) *
      ∏ e : Fin G.M, aff (yBits e) (WRowShiftedDVR G pk t e xBits)

/-- Reduced shifted edge weight evaluated at `zeta_q` in `O/(2^P1)`. -/
@[expose] noncomputable def WRowShiftedQuot (P1 : ℕ) (t : ℤ) (ζq : D.UnramQuot P1)
    (e : Fin G.M) (xBits : Fin G.M → Bool) : D.UnramQuot P1 :=
  ∑ e' ∈ Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pk.edgePkt e),
    if xBits e' then (WShiftedQuot D a P1 t ((pk.edgeSlot e').val -
      (pk.edgeSlot e).val)).eval ζq else 0

/-- Reduced shifted deformed polynomial evaluated at `zeta_q` in `O/(2^P1)`. -/
@[expose]
noncomputable def FShiftedEvalQuot (P1 : ℕ) (t : ℤ) (ζq : D.UnramQuot P1) : D.UnramQuot P1 :=
  ∑ xBits : Fin G.M → Bool, ∑ yBits : Fin G.M → Bool,
    (∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => yBits e.1))) *
    (∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => xBits e.1))) *
      ∏ e : Fin G.M, aff (yBits e) (WRowShiftedQuot G pk P1 t ζq e xBits)

theorem FPolyField_natDegree_le :
    (FPolyField G pk).natDegree ≤ G.M * (2 * 2 ^ a - 1) := by
  unfold FPolyField
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun xBits _ => ?_)
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun yBits _ => ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ e : Fin G.M, (aff (yBits e) (WRowField G pk e xBits)).natDegree
      ≤ ∑ _e : Fin G.M, (2 * 2 ^ a - 1) := by
        refine Finset.sum_le_sum (fun e _ => (aff_natDegree_le _ _).trans ?_)
        unfold WRowField
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e' _ => ?_)
        change (if xBits e' then _ else (0 : D.UnramField[X])).natDegree ≤ _
        split_ifs
        · refine (Polynomial.natDegree_map_le).trans ?_
          rw [WPoly_natDegree Nat.prime_two
            (sub_mem_gridS (pk.edgeSlot e).isLt (pk.edgeSlot e').isLt)]
        · simp
    _ = G.M * (2 * 2 ^ a - 1) := by simp

theorem FPolyField_eval_zero :
    (FPolyField G pk).eval 0 = D.dvrToField G.rawWeightedZDVR := by
  have hrow0 : ∀ (e : Fin G.M) (xBits : Fin G.M → Bool),
      (WRowField G pk e xBits).eval 0 = if xBits e then 1 else 0 := by
    intro e xBits
    unfold WRowField
    change evalRingHom (0 : D.UnramField) _ = _
    rw [map_sum]
    rw [Finset.sum_eq_single e]
    · split_ifs
      · change ((WPoly 2 a _).map (AdjoinRoot.of D.fRat)).eval 0 = 1
        rw [sub_self, ← map_zero (AdjoinRoot.of D.fRat), Polynomial.eval_map_apply,
          WPoly_eval_zero Nat.prime_two (zero_mem_gridS Nat.prime_two a)]
        simp
      · simp
    · intro e' he' hne
      have hpkt : pk.edgePkt e' = pk.edgePkt e := (Finset.mem_filter.mp he').2
      have hslot_ne : pk.edgeSlot e' ≠ pk.edgeSlot e := by
        intro hs; exact hne (pk.edge_inj (Prod.ext hpkt hs))
      have hd_ne : ((pk.edgeSlot e').val : ℤ) - ((pk.edgeSlot e).val : ℤ) ≠ 0 := by
        intro h0; exact hslot_ne (Fin.ext (by omega))
      split_ifs
      · change ((WPoly 2 a _).map (AdjoinRoot.of D.fRat)).eval 0 = 0
        rw [← map_zero (AdjoinRoot.of D.fRat), Polynomial.eval_map_apply,
          WPoly_eval_zero Nat.prime_two
            (sub_mem_gridS (pk.edgeSlot e).isLt (pk.edgeSlot e').isLt)]
        simp [hd_ne]
      · simp
    · intro hnot
      have hmem : e ∈ Finset.univ.filter (fun e' : Fin G.M => pk.edgePkt e' = pk.edgePkt e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩
      exact absurd hmem hnot
  unfold FPolyField WeightedBTN.rawWeightedZDVR
  change evalRingHom (0 : D.UnramField) _ = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun xBits _ => ?_)
  rw [map_sum]
  rw [Finset.sum_eq_single xBits]
  · change (C (D.dvrToField (G.rowProdDVR xBits * G.colProdDVR xBits)) * _).eval 0 = _
    rw [eval_mul, eval_C, eval_prod]
    have hprod1 : ∏ e : Fin G.M, (aff (xBits e) (WRowField G pk e xBits)).eval 0 = 1 := by
      refine Finset.prod_eq_one (fun e _ => ?_)
      change evalRingHom (0 : D.UnramField) (aff (xBits e) (WRowField G pk e xBits)) = 1
      rw [aff_map]
      change aff (xBits e) ((WRowField G pk e xBits).eval 0) = 1
      rw [hrow0]
      cases xBits e <;> simp [aff]
    rw [hprod1, mul_one]
  · intro yBits _ hYX
    change (C (D.dvrToField (G.rowProdDVR yBits * G.colProdDVR xBits)) * _).eval 0 = 0
    rw [eval_mul, eval_C, eval_prod]
    have hex : ∃ e : Fin G.M, yBits e ≠ xBits e := by
      by_contra hall; push Not at hall; exact hYX (funext hall)
    rcases hex with ⟨e0, he0⟩
    have hprod0 : ∏ e : Fin G.M, (aff (yBits e) (WRowField G pk e xBits)).eval 0 = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ e0) ?_
      change evalRingHom (0 : D.UnramField) (aff (yBits e0) (WRowField G pk e0 xBits)) = 0
      rw [aff_map]
      change aff (yBits e0) ((WRowField G pk e0 xBits).eval 0) = 0
      rw [hrow0]
      cases h1 : yBits e0 <;> cases h2 : xBits e0 <;> simp_all [aff]
    rw [hprod0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ xBits) hnot

theorem FShiftedDVR_map_field {t : ℤ} (ht : t ∈ gridS 2 a) :
    (FShiftedDVR G pk t).map D.dvrToField =
      (FPolyField G pk).comp (C (t : D.UnramField) + C ((2 ^ (a +
        1) : ℕ) : D.UnramField) * Polynomial.X) := by
  have hW_map : ∀ (e : Fin G.M) (xBits : Fin G.M → Bool),
      (WRowShiftedDVR G pk t e xBits).map D.dvrToField =
        (WRowField G pk e xBits).comp
          (C (t : D.UnramField) + C ((2 ^ (a + 1) : ℕ) : D.UnramField) * Polynomial.X) := by
    intro e xBits
    unfold WRowShiftedDVR WRowField
    rw [Polynomial.map_sum, Polynomial.sum_comp]
    refine Finset.sum_congr rfl (fun e' _ => ?_)
    split_ifs
    · have hcomp : D.dvrToField.comp (AdjoinRoot.of D.fZLoc) =
          (AdjoinRoot.of D.fRat).comp (ZLoc 2).subtype := by
        ext q; simp [UnramData.dvrToField]
      have hd := sub_mem_gridS (pk.edgeSlot e).isLt (pk.edgeSlot e').isLt
      unfold WShiftedDVR
      rw [Polynomial.map_map, hcomp, ← Polynomial.map_map, WShiftedZLoc_map_eq 2 a ht hd]
      unfold WShifted
      rw [Polynomial.map_comp]
      congr 1
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
        Polynomial.map_X,
        map_intCast, map_natCast]
    · simp
  unfold FShiftedDVR FPolyField
  rw [Polynomial.map_sum, Polynomial.sum_comp]
  refine Finset.sum_congr rfl (fun xBits _ => ?_)
  rw [Polynomial.map_sum, Polynomial.sum_comp]
  refine Finset.sum_congr rfl (fun yBits _ => ?_)
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.prod_comp]
  congr 1
  refine Finset.prod_congr rfl (fun e _ => ?_)
  cases yBits e
  · simp only [aff, Bool.false_eq_true, ↓reduceIte, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.sub_comp, Polynomial.one_comp, hW_map]
  · simp only [aff, ↓reduceIte, hW_map]

theorem FShiftedDVR_map_quot_eval {P1 : ℕ} (hP1 : 1 ≤ P1) (t : ℤ) (ζq : D.UnramQuot P1) :
    ((FShiftedDVR G pk t).map (D.dvrToQuot P1)).eval ζq = FShiftedEvalQuot G pk P1 t ζq := by
  let φ : D.UnramDVR[X] →+* D.UnramQuot P1 :=
    (evalRingHom ζq).comp (Polynomial.mapRingHom (D.dvrToQuot P1))
  change φ (FShiftedDVR G pk t) = FShiftedEvalQuot G pk P1 t ζq
  unfold FShiftedDVR FShiftedEvalQuot
  rw [map_sum]
  refine Finset.sum_congr rfl (fun xBits _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun yBits _ => ?_)
  rw [map_mul]
  have hC : φ (C (G.rowProdDVR yBits * G.colProdDVR xBits)) =
      (∏ u : Fin G.nRow, D.canonLift (P1 := P1) (G.rowVal u (fun e => yBits e.1))) *
      (∏ v : Fin G.nCol, D.canonLift (P1 := P1) (G.colVal v (fun e => xBits e.1))) := by
    change ((C (G.rowProdDVR yBits * G.colProdDVR xBits)).map (D.dvrToQuot P1)).eval ζq = _
    rw [Polynomial.map_C, eval_C, map_mul, G.dvrToQuot_rowProdDVR hP1, G.dvrToQuot_colProdDVR hP1]
  rw [hC]
  congr 1
  rw [map_prod]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  rw [aff_map]
  congr 1
  unfold WRowShiftedDVR WRowShiftedQuot
  rw [map_sum]
  refine Finset.sum_congr rfl (fun e' _ => ?_)
  split_ifs
  · rfl
  · exact map_zero φ

theorem FShiftedDVR_natDegree_le {t : ℤ} (ht : t ∈ gridS 2 a) :
    (FShiftedDVR G pk t).natDegree ≤ G.M * (2 * 2 ^ a - 1) := by
  have hmap := FShiftedDVR_map_field G pk ht
  have hinj : Function.Injective D.dvrToField := D.dvrToField_injective
  have hdeg_eq : (FShiftedDVR G pk t).natDegree =
    ((FShiftedDVR G pk t).map D.dvrToField).natDegree :=
    (Polynomial.natDegree_map_eq_of_injective hinj _).symm
  rw [hdeg_eq, hmap]
  have hlin : (C (t : D.UnramField) + C ((2 ^ (a +
    1) : ℕ) : D.UnramField) * Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  exact (Polynomial.natDegree_comp_le).trans (by
    have h1 := FPolyField_natDegree_le G pk
    calc (FPolyField G pk).natDegree *
            (C (t : D.UnramField) + C ((2 ^ (a + 1) : ℕ) : D.UnramField) * Polynomial.X).natDegree
        ≤ (G.M * (2 * 2 ^ a - 1)) * 1 := Nat.mul_le_mul h1 hlin
      _ = G.M * (2 * 2 ^ a - 1) := mul_one _)

end DeformedPoly

/-! ### 5. Combinatorial Product-Mode Extraction (Zero `MvPolynomial` Overhead!) -/

section ModeExtraction

variable {R : Type*} [CommRing R]
variable {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- Multiplicity of mode `m` under an assignment `f : S -> Option T`. -/
def choiceCount (f : S → Option T) (m : T) : ℕ :=
  (Finset.univ.filter (fun e : S => f e = some m)).card

/-- Product of local/mode weights for one assignment `f`. -/
def choiceProd (loc : S → R) (coeff : S → T → R) (f : S → Option T) : R :=
  ∏ e : S, match f e with | none => loc e | some m => coeff e m

/-- Total coefficient of mode multiplicity vector `beta` in the product. -/
def extractCoeff (loc : S → R) (coeff : S → T → R) (β : T → ℕ) : R :=
  ∑ f ∈ Finset.univ.filter (fun f : S → Option T => choiceCount f = β), choiceProd loc coeff f

omit [DecidableEq S] [Fintype T] in
lemma choiceCount_le_card (f : S → Option T) (m : T) : choiceCount f m ≤ Fintype.card S :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem prod_add_sum_eq_sum_extractCoeff (loc : S → R) (coeff : S → T → R) (val : T → R) :
    ∏ e : S, (loc e + ∑ m : T, coeff e m * val m) =
      ∑ β : T → Fin (Fintype.card S + 1),
        extractCoeff loc coeff (fun m => (β m).val) * ∏ m : T, (val m) ^ (β m).val := by
  have hopt : ∀ e : S,
      loc e + ∑ m : T, coeff e m * val m =
        ∑ o : Option T, match o with | none => loc e | some m => coeff e m * val m := by
    intro e
    rw [Fintype.sum_option]
  simp_rw [hopt]
  rw [Fintype.prod_sum]
  have hfactor : ∀ f : S → Option T,
      (∏ e : S, match f e with | none => loc e | some m => coeff e m * val m) =
        choiceProd loc coeff f * ∏ m : T, (val m) ^ (choiceCount f m) := by
    intro f
    have hsplit : ∀ e : S,
        (match f e with | none => loc e | some m => coeff e m * val m) =
          (match f e with | none => loc e | some m => coeff e m) *
          (match f e with | none => (1 : R) | some m => val m) := by
      intro e; cases f e <;> simp
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    have hfib := Finset.prod_fiberwise_of_maps_to
      (g := f) (s := (Finset.univ : Finset S)) (t := (Finset.univ : Finset (Option T)))
      (fun _ _ => Finset.mem_univ _)
      (fun e => match f e with | none => (1 : R) | some m => val m)
    rw [← hfib, Fintype.prod_option]
    have hnone : ∏ e ∈ Finset.univ.filter (fun e : S => f e = none),
        (match f e with | none => (1 : R) | some m => val m) = 1 :=
      Finset.prod_eq_one (fun e he => by rw [(Finset.mem_filter.mp he).2])
    rw [hnone, one_mul]
    refine Finset.prod_congr rfl (fun m _ => ?_)
    have hconst : ∏ e ∈ Finset.univ.filter (fun e : S => f e = some m),
        (match f e with | none => (1 : R) | some k => val k) =
        ∏ _e ∈ Finset.univ.filter (fun e : S => f e = some m), val m :=
      Finset.prod_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2])
    rw [hconst, Finset.prod_const]
    rfl
  simp_rw [hfactor]
  let toFin : (S → Option T) → (T → Fin (Fintype.card S + 1)) :=
    fun f m => ⟨choiceCount f m, Nat.lt_succ_of_le (choiceCount_le_card f m)⟩
  have hfib := Finset.sum_fiberwise_of_maps_to
    (g := toFin) (s := (Finset.univ : Finset (S → Option T)))
    (t := (Finset.univ : Finset (T → Fin (Fintype.card S + 1))))
    (fun _ _ => Finset.mem_univ _)
    (fun f => choiceProd loc coeff f * ∏ m : T, (val m) ^ (choiceCount f m))
  rw [← hfib]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  have hsame : Finset.univ.filter (fun f : S → Option T => toFin f = β) =
      Finset.univ.filter (fun f : S → Option T => choiceCount f = fun m => (β m).val) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, toFin, Fin.ext_iff]
  rw [hsame]
  unfold extractCoeff
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun f hf => ?_)
  rw [(Finset.mem_filter.mp hf).2]

theorem extractCoeff_dvd_of_mode_dvd (loc : S → R) (coeff : S → T → R) (w : T → ℕ)
    (hdvd : ∀ e m, (2 : R) ^ (w m) ∣ coeff e m) (β : T → ℕ) :
    (2 : R) ^ (∑ m : T, w m * β m) ∣ extractCoeff loc coeff β := by
  unfold extractCoeff
  refine Finset.dvd_sum (fun f hf => ?_)
  have hcf : choiceCount f = β := (Finset.mem_filter.mp hf).2
  unfold choiceProd
  have hfib := Finset.prod_fiberwise_of_maps_to
    (g := f) (s := (Finset.univ : Finset S)) (t := (Finset.univ : Finset (Option T)))
    (fun _ _ => Finset.mem_univ _)
    (fun e => match f e with | none => loc e | some m => coeff e m)
  rw [← hfib, Fintype.prod_option]
  refine dvd_mul_of_dvd_right ?_ _
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_dvd_prod_of_dvd _ _ (fun m _ => ?_)
  have hpow : (2 : R) ^ (w m * β m) = ∏ _e ∈ Finset.univ.filter (fun e : S => f e =
    some m), (2 : R) ^ (w m) := by
    rw [Finset.prod_const, ← pow_mul]
    congr 1
    have hcm : choiceCount f m = β m := congrFun hcf m
    rw [← hcm]; rfl
  rw [hpow]
  refine Finset.prod_dvd_prod_of_dvd _ _ (fun e he => ?_)
  rw [(Finset.mem_filter.mp he).2]
  exact hdvd e m

theorem prod_add_sum_eq_sum_extractCoeff_quot {D : UnramData 2} {P1 : ℕ} (hP1 : 1 ≤ P1)
    (loc : S → D.UnramQuot P1) (coeff : S → T → D.UnramQuot P1) (val : T → D.UnramQuot P1)
    (w : T → ℕ) (hw : ∀ m, 1 ≤ w m) (hdvd : ∀ e m, (2 : D.UnramQuot P1) ^ (w m) ∣ coeff e m) :
    ∏ e : S, (loc e + ∑ m : T, coeff e m * val m) =
      ∑ β : T → Fin P1,
        extractCoeff loc coeff (fun m => (β m).val) * ∏ m : T, (val m) ^ (β m).val := by
  have h2P1_zero : (2 : D.UnramQuot P1) ^ P1 = 0 := by
    have h0 : ((2 ^ P1 : ℕ) : ZMod (2 ^ P1)) = 0 := ZMod.natCast_self (2 ^ P1)
    have h1 : (2 : D.UnramQuot P1) ^ P1 =
      AdjoinRoot.of (D.fModPow P1) ((2 ^ P1 : ℕ) : ZMod (2 ^ P1)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat]
    rw [h1, h0, map_zero]
  have hzero_of_ge : ∀ β : T → ℕ, (∃ m : T, P1 ≤ β m) → extractCoeff loc coeff β = 0 := by
    intro β ⟨m0, hm0⟩
    have hsum_ge : P1 ≤ ∑ m : T, w m * β m := by
      have hterm : w m0 * β m0 ≤ ∑ m : T, w m * β m :=
        Finset.single_le_sum (f :=
          fun m : T => w m * β m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m0)
      have hw0 := hw m0
      nlinarith
    have h1 : (2 : D.UnramQuot P1) ^ P1 ∣ extractCoeff loc coeff β :=
      dvd_trans (pow_dvd_pow _ hsum_ge) (extractCoeff_dvd_of_mode_dvd loc coeff w hdvd β)
    rw [h2P1_zero, zero_dvd_iff] at h1
    exact h1
  have hzero_of_gt_card : ∀ β : T → ℕ, (∃ m : T, Fintype.card S < β m) →
    extractCoeff loc coeff β = 0 := by
    intro β ⟨m0, hm0⟩
    unfold extractCoeff
    refine Finset.sum_eq_zero (fun f hf => ?_)
    exfalso
    have hcf : choiceCount f m0 = β m0 := congrFun (Finset.mem_filter.mp hf).2 m0
    have hle := choiceCount_le_card f m0
    omega
  rw [prod_add_sum_eq_sum_extractCoeff]
  let M := min (Fintype.card S + 1) P1
  have hLHS :
      ∑ β : T → Fin (Fintype.card S + 1),
          extractCoeff loc coeff (fun m => (β m).val) * ∏ m : T, (val m) ^ (β m).val =
        ∑ β ∈ Finset.univ.filter (fun β : T → Fin (Fintype.card S + 1) => ∀ m : T, (β m).val < M),
          extractCoeff loc coeff (fun m => (β m).val) * ∏ m : T, (val m) ^ (β m).val := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun β _ hnot => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hnot
    rcases hnot with ⟨m0, hm0⟩
    have hm_ge : P1 ≤ (β m0).val := by
      have hlt := (β m0).isLt
      simp only [M, min_le_iff] at hm0
      omega
    rw [hzero_of_ge _ ⟨m0, hm_ge⟩, zero_mul]
  have hRHS :
      ∑ β : T → Fin P1,
          extractCoeff loc coeff (fun m => (β m).val) * ∏ m : T, (val m) ^ (β m).val =
        ∑ β ∈ Finset.univ.filter (fun β : T → Fin P1 => ∀ m : T, (β m).val < M),
          extractCoeff loc coeff (fun m => (β m).val) * ∏ m : T, (val m) ^ (β m).val := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun β _ hnot => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hnot
    rcases hnot with ⟨m0, hm0⟩
    have hm_gt : Fintype.card S < (β m0).val := by
      have hlt := (β m0).isLt
      simp only [M, min_le_iff] at hm0
      omega
    rw [hzero_of_gt_card _ ⟨m0, hm_gt⟩, zero_mul]
  rw [hLHS, hRHS]
  refine Finset.sum_nbij'
    (fun β m => if h : (β m).val < P1 then ⟨(β m).val, h⟩ else ⟨0, hP1⟩)
    (fun β m => if h : (β m).val < Fintype.card S + 1 then ⟨(β m).val, h⟩ else ⟨0, Nat.succ_pos _⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
    intro m
    have hlt : (β m).val < P1 := lt_of_lt_of_le (hβ m) (min_le_right _ _)
    simpa [hlt] using hβ m
  · intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
    intro m
    have hlt : (β m).val < Fintype.card S + 1 := lt_of_lt_of_le (hβ m) (min_le_left _ _)
    simpa [hlt] using hβ m
  · intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    funext m; apply Fin.ext
    have hlt1 : (β m).val < P1 := lt_of_lt_of_le (hβ m) (min_le_right _ _)
    simp [hlt1, (β m).isLt]
  · intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    funext m; apply Fin.ext
    have hlt1 : (β m).val < Fintype.card S + 1 := lt_of_lt_of_le (hβ m) (min_le_left _ _)
    simp [hlt1, (β m).isLt]
  · intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    have hpt : ∀ m : T, (if h : (β m).val < P1 then (⟨(β m).val, h⟩ : Fin P1) else ⟨0, hP1⟩).val =
      (β m).val := by
      intro m
      have hlt : (β m).val < P1 := lt_of_lt_of_le (hβ m) (min_le_right _ _)
      simp [hlt]
    have hfn : (fun m : T => (if h : (β m).val < P1 then (⟨(β m).val, h⟩ : Fin P1) else ⟨0,
      hP1⟩).val) =
        (fun m : T => (β m).val) := funext hpt
    rw [hfn]
    congr 1
    exact Finset.prod_congr rfl (fun m _ => by rw [hpt m])

end ModeExtraction

end Papers.unconditional_subexp_factoring.ChildFactorization
