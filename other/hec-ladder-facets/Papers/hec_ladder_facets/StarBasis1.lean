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

public import Papers.hec_ladder_facets.MinCut

/-!
# StarBasis1

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

/-- Sum of star arm weights `w p` over parties `p : Fin P` inside `X` (`X p = true`). -/
def starSumTrue {P : Nat} (w : Fin P → Nat) (X : Fin P → Bool) : Nat :=
  sumFin P (fun p => if X p then w p else 0)

/-- Sum of star arm weights `w p` over parties `p : Fin P` outside `X` (`X p = false`). -/
def starSumFalse {P : Nat} (w : Fin P → Nat) (X : Fin P → Bool) : Nat :=
  sumFin P (fun p => if X p then 0 else w p)

/-- Total arm weight `∑_{p : Fin P} w p` of a star/flower weight assignment. -/
def starTotalWeight {P : Nat} (w : Fin P → Nat) : Nat :=
  sumFin P w

/-- Closed-form star/flower min-cut entropy formula `min(∑_{X p = true} w p, ∑_{X p = false} w p)`. -/
def starEntropy {P : Nat} (w : Fin P → Nat) (X : Fin P → Bool) : Nat :=
  Nat.min (starSumTrue w X) (starSumFalse w X)

theorem starSumTrue_add_starSumFalse {P : Nat} (w : Fin P → Nat) (X : Fin P → Bool) :
    starSumTrue w X + starSumFalse w X = starTotalWeight w := by
  unfold starSumTrue starSumFalse starTotalWeight
  induction P with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    have hprev := ih (fun i => w i.castSucc) (fun i => X i.castSucc)
    cases X (Fin.last n) <;> simp at * <;> omega

theorem starEntropy_eq_min_total_sub {P : Nat} (w : Fin P → Nat) (X : Fin P → Bool) :
    starEntropy w X = Nat.min (starSumTrue w X) (starTotalWeight w - starSumTrue w X) := by
  unfold starEntropy
  have hsum := starSumTrue_add_starSumFalse w X
  have hsub : starSumFalse w X = starTotalWeight w - starSumTrue w X := by omega
  rw [hsub]

theorem starEntropy_empty {P : Nat} (w : Fin P → Nat) :
    starEntropy w (fun _ => false) = 0 := by
  have hzero : starSumTrue w (fun _ => false) = 0 := by
    unfold starSumTrue
    induction P with
    | zero => rfl
    | succ n ih =>
      simp only [sumFin, ih (fun i => w i.castSucc)]
      rfl
  unfold starEntropy
  rw [hzero]
  exact Nat.zero_min _

theorem starEntropy_compl {P : Nat} (w : Fin P → Nat) (X : Fin P → Bool) :
    starEntropy w (fun p => !(X p)) = starEntropy w X := by
  have hT : starSumTrue w (fun p => !(X p)) = starSumFalse w X := by
    unfold starSumTrue starSumFalse
    apply sumFin_congr
    intro p
    cases hxp : X p <;> simp [hxp]
  have hF : starSumFalse w (fun p => !(X p)) = starSumTrue w X := by
    unfold starSumTrue starSumFalse
    apply sumFin_congr
    intro p
    cases hxp : X p <;> simp [hxp]
  unfold starEntropy
  rw [hT, hF]
  exact Nat.min_comm (starSumFalse w X) (starSumTrue w X)

/-! ## Boundary coloring and weighted star graphs -/

/-- Central bulk vertex `Fin.last P` in `Fin (P + 1)`. -/
def starFlowerCenter (P : Nat) : Fin (P + 1) :=
  Fin.last P

/-- Single-terminal boundary embedding `p ↦ p.castSucc : Fin (P + 1)`. -/
def starFlowerBdy (P : Nat) (p : Fin P) : Fin (P + 1) :=
  p.castSucc

/-- Multi-vertex boundary region coloring on `Fin (P + 1)`:
    vertices `0 .. P - 1` belong to boundary parties `0 .. P - 1`, and vertex `P` (`center`) is bulk (`none`). -/
def starFlowerBdyRegion (P : Nat) (v : Fin (P + 1)) : Option (Fin P) :=
  if h : v.val < P then some ⟨v.val, h⟩ else none

theorem starFlowerBdyRegion_center (P : Nat) :
    starFlowerBdyRegion P (Fin.last P) = none := by
  unfold starFlowerBdyRegion
  simp

theorem starFlowerBdyRegion_valid (P : Nat) :
    ValidBdyRegion (starFlowerBdyRegion P) := by
  have starFlowerBdyRegion_castSucc (P : Nat) (p : Fin P) :
      starFlowerBdyRegion P p.castSucc = some p := by
    unfold starFlowerBdyRegion
    simp
  intro p
  exact ⟨p.castSucc, starFlowerBdyRegion_castSucc P p⟩

theorem starFlowerBdyRegion_eq_terminalToRegion (P : Nat) :
    starFlowerBdyRegion P = terminalToRegion (starFlowerBdy P) := by
  have starFlowerBdy_injective (P : Nat) : Function.Injective (starFlowerBdy P) := by
    intro p1 p2 h
    exact Fin.ext (by simpa [starFlowerBdy] using congrArg Fin.val h)
  funext v
  by_cases hv : v.val < P
  · let p : Fin P := ⟨v.val, hv⟩
    have h1 : starFlowerBdyRegion P v = some p := by
      unfold starFlowerBdyRegion
      simp [hv, p]
    have h2 : terminalToRegion (starFlowerBdy P) v = some p :=
      (terminalToRegion_eq_some_iff (starFlowerBdy_injective P) v p).mpr
        (Fin.ext (by simp [starFlowerBdy, p]))
    rw [h1, h2]
  · have h1 : starFlowerBdyRegion P v = none := by
      unfold starFlowerBdyRegion
      simp [hv]
    rw [h1]
    cases ht : terminalToRegion (starFlowerBdy P) v with
    | none => rfl
    | some p =>
      have hbp : starFlowerBdy P p = v :=
        (terminalToRegion_eq_some_iff (starFlowerBdy_injective P) v p).mp ht
      have hlt : v.val < P := by
        rw [← hbp]
        exact p.isLt
      exact absurd hlt hv

/-- Raw unfiltered star edges `(p.castSucc, Fin.last P, w p)` for `p : Fin P`. -/
def starFlowerRawEdges {P : Nat} (w : Fin P → Nat) :
    List (Fin (P + 1) × Fin (P + 1) × Nat) :=
  listOfFin P (fun p => (p.castSucc, Fin.last P, w p))

/-- Single-hub star graph retaining only arms with positive weight `0 < w p`. -/
def starFlowerEdges {P : Nat} (w : Fin P → Nat) :
    List (Fin (P + 1) × Fin (P + 1) × Nat) :=
  (starFlowerRawEdges w).filter (fun e => decide (0 < e.2.2))

/-- Every edge in `starFlowerEdges w` has strictly positive weight `e.2.2 > 0`. -/
theorem starFlowerEdges_pos {P : Nat} (w : Fin P → Nat) :
    ∀ e ∈ starFlowerEdges w, 0 < e.2.2 := by
  intro e he
  unfold starFlowerEdges at he
  have hf := List.mem_filter.mp he
  exact of_decide_eq_true hf.2

/-- Every edge in `starFlowerEdges w` has non-negative weight `0 ≤ e.2.2`. -/
theorem starFlowerEdges_nonneg {P : Nat} (w : Fin P → Nat) :
    ∀ e ∈ starFlowerEdges w, (0 : Nat) ≤ e.2.2 := by
  intro e _
  exact Nat.zero_le _

/-- Whenever at least one arm has positive weight `0 < w p`, `starFlowerEdges w` is non-empty. -/
theorem starFlowerEdges_nonempty {P : Nat} (w : Fin P → Nat)
    (p : Fin P) (hp : 0 < w p) :
    starFlowerEdges w ≠ [] := by
  have hmem_listOfFin : ∀ (n : Nat) (g : Fin n → Fin (P + 1) × Fin (P + 1) × Nat) (i : Fin n),
      g i ∈ listOfFin n g := by
    intro n
    induction n with
    | zero => intro _ i; exact Fin.elim0 i
    | succ m ih =>
      intro g i
      simp only [listOfFin, List.mem_append, List.mem_singleton]
      refine Fin.lastCases ?_ ?_ i
      · exact Or.inr rfl
      · intro j
        exact Or.inl (ih (fun k => g k.castSucc) j)
  have hraw : (p.castSucc, Fin.last P, w p) ∈ starFlowerRawEdges w :=
    hmem_listOfFin P (fun q => (q.castSucc, Fin.last P, w q)) p
  have hfilt : (p.castSucc, Fin.last P, w p) ∈ starFlowerEdges w := by
    unfold starFlowerEdges
    exact List.mem_filter.mpr ⟨hraw, decide_eq_true hp⟩
  intro hnil
  rw [hnil] at hfilt
  cases hfilt

/-! ## Evaluation of `cutWeightW` and `minCutEntropy` on star graphs -/

/-- Homologous cut placing the central hub on the `false` side. -/
def starCutCenterFalse {P : Nat} (X : Fin P → Bool) (v : Fin (P + 1)) : Bool :=
  if h : v.val < P then X ⟨v.val, h⟩ else false

/-- Homologous cut placing the central hub on the `true` side. -/
def starCutCenterTrue {P : Nat} (X : Fin P → Bool) (v : Fin (P + 1)) : Bool :=
  if h : v.val < P then X ⟨v.val, h⟩ else true

/-- On `starFlowerEdges w`, `minCutEntropy` equals `starEntropy w` for all `P`, `w`, and `X`. -/
theorem minCutEntropy_starFlowerEdges_eq {P : Nat}
    (w : Fin P → Nat) (X : Fin P → Bool) :
    minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion P) X = starEntropy w X := by
  have starCutCenterTrue_homologous {P : Nat} (X : Fin P → Bool) :
      IsHomologousRegion (starFlowerBdyRegion P) (starCutCenterTrue X) X := by
    intro v p hv
    unfold starFlowerBdyRegion at hv
    by_cases hlt : v.val < P
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hv
      unfold starCutCenterTrue
      simp [hlt, hv]
    · simp [hlt] at hv
  have starCutCenterFalse_homologous {P : Nat} (X : Fin P → Bool) :
      IsHomologousRegion (starFlowerBdyRegion P) (starCutCenterFalse X) X := by
    intro v p hv
    unfold starFlowerBdyRegion at hv
    by_cases hlt : v.val < P
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hv
      unfold starCutCenterFalse
      simp [hlt, hv]
    · simp [hlt] at hv
  have cutWeightW_starFlowerEdges_of_homologous {P : Nat}
      (w : Fin P → Nat) (X : Fin P → Bool) (cut : Fin (P + 1) → Bool)
      (hhom : IsHomologousRegion (starFlowerBdyRegion P) cut X) :
      cutWeightW (starFlowerEdges w) cut =
        if cut (Fin.last P) then starSumFalse w X else starSumTrue w X := by
    have cutWeightW_listOfFin_nat {V n : Nat}
        (g : Fin n → Fin V × Fin V × Nat) (cut : Fin V → Bool) :
        cutWeightW (listOfFin n g) cut =
          sumFin n (fun i => if cut (g i).1 != cut (g i).2.1 then (g i).2.2 else 0) := by
      have cutWeightW_append_nat {V : Nat}
          (L1 L2 : List (Fin V × Fin V × Nat)) (cut : Fin V → Bool) :
          cutWeightW (L1 ++ L2) cut = cutWeightW L1 cut + cutWeightW L2 cut := by
        induction L1 with
        | nil => simp [cutWeightW]
        | cons hd tl ih =>
          rcases hd with ⟨u, v, wt⟩
          simp only [List.cons_append, cutWeightW, ih, Nat.add_assoc]
      induction n with
      | zero => rfl
      | succ m ih =>
        simp only [listOfFin, sumFin]
        rw [cutWeightW_append_nat, ih (fun i => g i.castSucc)]
        rcases hlast : g (Fin.last m) with ⟨u, v, wt⟩
        simp [cutWeightW]
    have cutWeightW_filter_pos_nat {V : Nat}
        (L : List (Fin V × Fin V × Nat)) (cut : Fin V → Bool) :
        cutWeightW (L.filter (fun e => decide (0 < e.2.2))) cut = cutWeightW L cut := by
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨u, v, wt⟩
        by_cases hpos : 0 < wt
        · simp [List.filter, decide_eq_true hpos, cutWeightW, ih]
        · have hzero : wt = 0 := by omega
          subst hzero
          simp [List.filter, cutWeightW, ih]
    have starFlowerBdyRegion_castSucc (P : Nat) (p : Fin P) :
        starFlowerBdyRegion P p.castSucc = some p := by
      unfold starFlowerBdyRegion
      simp
    unfold starFlowerEdges starFlowerRawEdges
    rw [cutWeightW_filter_pos_nat, cutWeightW_listOfFin_nat]
    have hbdy : ∀ p : Fin P, cut p.castSucc = X p := fun p =>
      hhom p.castSucc p (starFlowerBdyRegion_castSucc P p)
    cases hc : cut (Fin.last P)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold starSumTrue
      apply sumFin_congr
      intro p
      rw [hbdy p, hc]
      cases X p <;> rfl
    · simp only [↓reduceIte]
      unfold starSumFalse
      apply sumFin_congr
      intro p
      rw [hbdy p, hc]
      cases X p <;> rfl
  unfold starEntropy
  apply Nat.le_antisymm
  · have hleF : minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion P) X ≤ starSumTrue w X := by
      have h1 := minCutEntropy_le_of_homologous (starFlowerEdges w) (starFlowerBdyRegion P) X
        (starCutCenterFalse X) (starCutCenterFalse_homologous X)
      have hc0 : starCutCenterFalse X (Fin.last P) = false := by
        unfold starCutCenterFalse
        simp
      rw [cutWeightW_starFlowerEdges_of_homologous w X (starCutCenterFalse X)
            (starCutCenterFalse_homologous X), hc0] at h1
      simpa using h1
    have hleT : minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion P) X ≤ starSumFalse w X := by
      have h1 := minCutEntropy_le_of_homologous (starFlowerEdges w) (starFlowerBdyRegion P) X
        (starCutCenterTrue X) (starCutCenterTrue_homologous X)
      have hc1 : starCutCenterTrue X (Fin.last P) = true := by
        unfold starCutCenterTrue
        simp
      rw [cutWeightW_starFlowerEdges_of_homologous w X (starCutCenterTrue X)
            (starCutCenterTrue_homologous X), hc1] at h1
      simpa using h1
    exact Nat.le_min.mpr ⟨hleF, hleT⟩
  · let opt := optimalHomologousCut (starFlowerEdges w) (starFlowerBdyRegion P) X
    have hopt_hom : IsHomologousRegion (starFlowerBdyRegion P) opt X :=
      optimalHomologousCut_homologous (starFlowerEdges w) (starFlowerBdyRegion P) X
    have hval : minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion P) X =
        if opt (Fin.last P) then starSumFalse w X else starSumTrue w X :=
      cutWeightW_starFlowerEdges_of_homologous w X opt hopt_hom
    rw [hval]
    cases opt (Fin.last P)
    · exact Nat.min_le_left _ _
    · exact Nat.min_le_right _ _

theorem _flower_nat_arith {mc m d : Nat} (hcardL : mc = m + 1) (hcard : 4 ≤ mc) (hd_le : d ≤ m) :
    3 ≤ m ∧
    mc - 3 = m - 2 ∧
    m + (m - 2) = 2 * m - 2 ∧
    (∀ t f : Nat, t + f = 2 * m - 2 → t = d → f = (2 * m - 2) - d) ∧
    (∀ t f : Nat, t + f = 2 * m - 2 → f = d → t = (2 * m - 2) - d) ∧
    (d ≠ m → (if d ≤ (2 * m - 2) - d then d else (2 * m - 2) - d) + 2 * 0 = d) ∧
    ((if m ≤ (2 * m - 2) - m then m else (2 * m - 2) - m) + 2 * 1 = m) := by
  refine ⟨by omega, by omega, by omega, fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega,
          fun hne => by split <;> omega, by split <;> omega⟩

/-! ## Section 1: Subset Cardinality, `trueElems`, and Star/Flower Weight Constructors -/

/-- Number of parties `p : Fin P` satisfying `M p = true`. -/
def cardBool {P : Nat} (M : Fin P → Bool) : Nat :=
  sumFin P (fun p => if M p then 1 else 0)

/-- Strictly increasing list of elements `p : Fin P` with `pred p = true`. -/
def trueElems {P : Nat} (pred : Fin P → Bool) : List (Fin P) :=
  (listOfFin P id).filter pred

theorem mem_trueElems_iff {P : Nat} (pred : Fin P → Bool) (p : Fin P) :
    p ∈ trueElems pred ↔ pred p = true := by
  have mem_listOfFin_id {P : Nat} (p : Fin P) : p ∈ listOfFin P id := by
    have listOfFin_map {α β : Type} (n : Nat) (f : Fin n → α) (g : α → β) :
        listOfFin n (fun i => g (f i)) = (listOfFin n f).map g := by
      induction n with
      | zero => rfl
      | succ m ih =>
        simp only [listOfFin, List.map_append, List.map_cons, List.map_nil]
        rw [ih (fun i => f i.castSucc)]
    induction P with
    | zero => exact Fin.elim0 p
    | succ n ih =>
      simp only [listOfFin, List.mem_append, List.mem_singleton]
      refine Fin.lastCases ?_ ?_ p
      · exact Or.inr rfl
      · intro j
        have hmap : listOfFin n (fun i : Fin n => (id i.castSucc : Fin (n + 1))) =
            (listOfFin n id).map Fin.castSucc :=
          listOfFin_map n id Fin.castSucc
        rw [hmap]
        exact Or.inl (List.mem_map.mpr ⟨j, ih j, rfl⟩)
  unfold trueElems
  rw [List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_listOfFin_id p, h⟩⟩

theorem pairwise_lt_listOfFin_id (P : Nat) :
    List.Pairwise (fun a b : Fin P => a.val < b.val) (listOfFin P id) := by
  have listOfFin_map {α β : Type} (n : Nat) (f : Fin n → α) (g : α → β) :
      listOfFin n (fun i => g (f i)) = (listOfFin n f).map g := by
    induction n with
    | zero => rfl
    | succ m ih =>
      simp only [listOfFin, List.map_append, List.map_cons, List.map_nil]
      rw [ih (fun i => f i.castSucc)]
  induction P with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    have hmap : listOfFin n (fun i : Fin n => (id i.castSucc : Fin (n + 1))) =
        (listOfFin n id).map Fin.castSucc :=
      listOfFin_map n id Fin.castSucc
    simp only [listOfFin]
    rw [hmap, List.pairwise_append]
    refine ⟨List.Pairwise.map Fin.castSucc (fun a b h => h) ih,
            List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rcases List.mem_map.mp ha with ⟨j, _, rfl⟩
    rcases List.mem_singleton.mp hb with rfl
    exact j.isLt

theorem pairwise_lt_trueElems {P : Nat} (pred : Fin P → Bool) :
    List.Pairwise (fun a b : Fin P => a.val < b.val) (trueElems pred) :=
  List.Pairwise.filter pred (pairwise_lt_listOfFin_id P)

theorem length_trueElems {P : Nat} (pred : Fin P → Bool) :
    (trueElems pred).length = cardBool pred := by
  have listOfFin_map {α β : Type} (n : Nat) (f : Fin n → α) (g : α → β) :
      listOfFin n (fun i => g (f i)) = (listOfFin n f).map g := by
    induction n with
    | zero => rfl
    | succ m ih =>
      simp only [listOfFin, List.map_append, List.map_cons, List.map_nil]
      rw [ih (fun i => f i.castSucc)]
  unfold trueElems cardBool
  induction P with
  | zero => rfl
  | succ n ih =>
    have hmap : listOfFin n (fun i : Fin n => (id i.castSucc : Fin (n + 1))) =
        (listOfFin n id).map Fin.castSucc :=
      listOfFin_map n id Fin.castSucc
    have hfilt_map : ((listOfFin n id).map Fin.castSucc).filter pred =
        ((listOfFin n id).filter (fun i => pred i.castSucc)).map Fin.castSucc := by
      rw [List.filter_map]
      rfl
    simp only [listOfFin, sumFin, List.filter_append, hmap, hfilt_map,
               List.length_append, List.length_map]
    rw [ih (fun i => pred i.castSucc)]
    cases hlast : pred (Fin.last n) <;> simp [List.filter, hlast]

/-- 2-arm unit Bell-pair star weight assignment `K_2(u, v)` (`u ≠ v`). -/
def wBellPair {P : Nat} (u v : Fin P) (p : Fin P) : Nat :=
  (if p == u then 1 else 0) + (if p == v then 1 else 0)

/-- Unit-weight multi-arm star `K_m(M)` (`1` on `M`, `0` outside `M`). -/
def wUnitStar {P : Nat} (M : Fin P → Bool) (p : Fin P) : Nat :=
  if M p then 1 else 0

/-- Weighted star on `M` giving arm weight `|M| - 3` to `h` and `1` to each other element of `M`. -/
def wFlower {P : Nat} (M : Fin P → Bool) (h : Fin P) (p : Fin P) : Nat :=
  if M p then (if p == h then cardBool M - 3 else 1) else 0

theorem wFlower_eq_wUnitStar_of_card4 {P : Nat} (M : Fin P → Bool) (h : Fin P)
    (hcard : cardBool M = 4) :
    wFlower M h = wUnitStar M := by
  funext p
  unfold wFlower wUnitStar
  rw [hcard]
  cases M p <;> cases (p == h) <;> rfl

/-- Boolean predicate checking whether `X` strictly separates `h` from `M \ {h}`
    (i.e. `∀ q ∈ M, q ≠ h → X q ≠ X h`). -/
def isSeparating {P : Nat} (M : Fin P → Bool) (h : Fin P) (X : Fin P → Bool) : Bool :=
  allFin P (fun q => if M q && (q != h) then X q != X h else true)

/-- `0/1`-valued separation indicator `1[X separates h from M \ {h}]`. -/
def sepFun {P : Nat} (M : Fin P → Bool) (h : Fin P) (X : Fin P → Bool) : Nat :=
  if isSeparating M h X then 1 else 0

/-! ## Section 2: Two-arm stars and the weighted-star separation identity -/

theorem sumFin_ite_eq {P : Nat} (u : Fin P) (f : Fin P → Nat) :
    sumFin P (fun p => if p == u then f p else 0) = f u := by
  induction P with
  | zero => exact Fin.elim0 u
  | succ n ih =>
    simp only [sumFin]
    refine Fin.lastCases ?_ ?_ u
    · have h0 : sumFin n (fun i : Fin n => if i.castSucc == Fin.last n then f i.castSucc else 0) =
          sumFin n (fun _ => 0) := by
        apply sumFin_congr; intro i
        have hne : i.castSucc ≠ Fin.last n := fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
        simp [beq_false_of_ne hne]
      have hz : ∀ m : Nat, sumFin m (fun _ => 0) = 0 := by
        intro m; induction m with | zero => rfl | succ m ihm => simp [sumFin, ihm]
      rw [h0, hz]; simp
    · intro j
      have hlast : (Fin.last n == j.castSucc) = false :=
        beq_false_of_ne (fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h).symm)
      have hcast : sumFin n (fun i : Fin n => if i.castSucc == j.castSucc then f i.castSucc else 0) =
          sumFin n (fun i : Fin n => if i == j then f i.castSucc else 0) := by
        apply sumFin_congr; intro i
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
          simp [beq_false_of_ne hij, beq_false_of_ne hne]
      rw [hlast, hcast, ih j (fun i => f i.castSucc)]
      simp

theorem sumFin_add_nat (n : Nat) (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

/-- For any two parties `u, v : Fin P`, `starEntropy (wBellPair u v) X = boolDist (X u) (X v)`. -/
theorem starEntropy_wBellPair {P : Nat} {u v : Fin P} (_hne : u ≠ v) (X : Fin P → Bool) :
    starEntropy (wBellPair u v) X = boolDist (X u) (X v) := by
  have hT : starSumTrue (wBellPair u v) X =
      (if X u then 1 else 0) + (if X v then 1 else 0) := by
    unfold starSumTrue wBellPair
    have hsplit : sumFin P (fun p => if X p then (if p == u then 1 else 0) + (if p == v then 1 else 0) else 0) =
        sumFin P (fun p => (if p == u then (if X p then 1 else 0) else 0) +
                           (if p == v then (if X p then 1 else 0) else 0)) := by
      apply sumFin_congr; intro p
      cases X p <;> cases (p == u) <;> cases (p == v) <;> rfl
    rw [hsplit, sumFin_add_nat, sumFin_ite_eq u, sumFin_ite_eq v]
  have hTot : starTotalWeight (wBellPair u v) = 2 := by
    unfold starTotalWeight wBellPair
    rw [sumFin_add_nat, sumFin_ite_eq u (fun _ => 1), sumFin_ite_eq v (fun _ => 1)]
  rw [starEntropy_eq_min_total_sub, hT, hTot]
  unfold boolDist
  cases X u <;> cases X v <;> decide

/-! ## Section 4: Tuple star graphs -/

/-- Build a party weight assignment `Fin P → Nat` from a tuple `pts : Fin r → Fin P` and slot weights `slotW : Fin r → Nat`. -/
def tupleWeight {P r : Nat} (pts : Fin r → Fin P) (slotW : Fin r → Nat) (p : Fin P) : Nat :=
  sumFin r (fun i => if pts i == p then slotW i else 0)

/-- Local slot-entropy function on `r`-bit patterns `bits : Fin r → Bool`. -/
def slotStarEntropy {r : Nat} (slotW : Fin r → Nat) (bits : Fin r → Bool) : Nat :=
  Nat.min (sumFin r (fun i => if bits i then slotW i else 0))
          (sumFin r (fun i => if bits i then 0 else slotW i))

theorem starEntropy_tupleWeight {P r : Nat} (pts : Fin r → Fin P) (slotW : Fin r → Nat)
    (X : Fin P → Bool) :
    starEntropy (tupleWeight pts slotW) X = slotStarEntropy slotW (fun i => X (pts i)) := by
  have starSumTrue_tupleWeight {P r : Nat} (pts : Fin r → Fin P) (slotW : Fin r → Nat)
      (X : Fin P → Bool) :
      starSumTrue (tupleWeight pts slotW) X =
        sumFin r (fun i => if X (pts i) then slotW i else 0) := by
    unfold starSumTrue tupleWeight
    induction r with
    | zero =>
      have hz : sumFin P (fun p => if X p then 0 else 0) = 0 := by
        have hcongr : sumFin P (fun p => if X p then 0 else 0) = sumFin P (fun _ => 0) :=
          sumFin_congr P _ _ (fun p => by cases X p <;> rfl)
        rw [hcongr]
        have h0 : ∀ n, sumFin n (fun _ => 0) = 0 := fun n => by
          induction n with | zero => rfl | succ m ihm => simp [sumFin, ihm]
        exact h0 P
      exact hz
    | succ m ih =>
      simp only [sumFin]
      have hsplit : sumFin P (fun p =>
          if X p then
            sumFin m (fun i => if pts i.castSucc == p then slotW i.castSucc else 0) +
              (if pts (Fin.last m) == p then slotW (Fin.last m) else 0)
          else 0) =
        sumFin P (fun p =>
          (if X p then sumFin m (fun i => if pts i.castSucc == p then slotW i.castSucc else 0) else 0) +
          (if p == pts (Fin.last m) then (if X p then slotW (Fin.last m) else 0) else 0)) := by
        apply sumFin_congr; intro p
        by_cases hp : pts (Fin.last m) = p
        · subst hp; cases X (pts (Fin.last m)) <;> simp
        · have hne : p ≠ pts (Fin.last m) := fun h => hp h.symm
          cases X p <;> simp [beq_false_of_ne hp, beq_false_of_ne hne]
      rw [hsplit, sumFin_add_nat, ih (fun i => pts i.castSucc) (fun i => slotW i.castSucc),
          sumFin_ite_eq (pts (Fin.last m))]
  have hT := starSumTrue_tupleWeight pts slotW X
  have hF : starSumFalse (tupleWeight pts slotW) X =
      sumFin r (fun i => if X (pts i) then 0 else slotW i) := by
    have heq1 : starSumFalse (tupleWeight pts slotW) X =
        starSumTrue (tupleWeight pts slotW) (fun p => !(X p)) := by
      unfold starSumFalse starSumTrue
      apply sumFin_congr; intro p; cases hxp : X p <;> simp [hxp]
    rw [heq1, starSumTrue_tupleWeight pts slotW (fun p => !(X p))]
    apply sumFin_congr; intro i; cases X (pts i) <;> simp
  unfold starEntropy slotStarEntropy
  rw [hT, hF]

/-- Pointwise relation between weighted-star entropy `wFlower M h`, pairwise distances from `h`, and the separation indicator `sepFun M h`. -/
theorem starEntropy_wFlower_add_two_sep {P : Nat}
    (M : Fin P → Bool) (h : Fin P) (hM : M h = true) (hcard : 4 ≤ cardBool M)
    (X : Fin P → Bool) :
    starEntropy (wFlower M h) X + 2 * sepFun M h X =
      sumFin P (fun q => if M q && (q != h) then boolDist (X h) (X q) else 0) := by
  have sumFin_sub_indicator_le_and_eq {P : Nat}
      (L : Fin P → Bool) (pred : Fin P → Bool) :
      sumFin P (fun q => if L q then (if pred q then 1 else 0) else 0) ≤
        sumFin P (fun q => if L q then 1 else 0) ∧
      (sumFin P (fun q => if L q then (if pred q then 1 else 0) else 0) =
        sumFin P (fun q => if L q then 1 else 0) ↔
        allFin P (fun q => if L q then pred q else true) = true) := by
    induction P with
    | zero => simp [sumFin, allFin]
    | succ n ih =>
      rcases ih (fun i => L i.castSucc) (fun i => pred i.castSucc) with ⟨hle, hiff⟩
      simp only [sumFin, allFin, Bool.and_eq_true]
      cases hL : L (Fin.last n) <;> cases hp : pred (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, and_true]; exact ⟨hle, hiff⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, and_true]; exact ⟨hle, hiff⟩
      · simp only [↓reduceIte, Bool.false_eq_true, and_false, iff_false]; omega
      · simp only [↓reduceIte, and_true]
        exact ⟨by omega, ⟨fun h => hiff.mp (by omega), fun h => by have := hiff.mpr h; omega⟩⟩
  let L : Fin P → Bool := fun q => M q && (q != h)
  have hcardL : cardBool M = cardBool L + 1 := by
    unfold cardBool
    have hsplit : sumFin P (fun p => if M p then 1 else 0) =
        sumFin P (fun p => (if L p then 1 else 0) + (if p == h then (if M p then 1 else 0) else 0)) := by
      apply sumFin_congr; intro p
      dsimp only [L]
      by_cases hph : p = h
      · subst hph; simp [hM]
      · simp [beq_false_of_ne hph, bne_iff_ne.mpr hph]
    rw [hsplit, sumFin_add_nat, sumFin_ite_eq h]
    simp [hM]
  let m := cardBool L
  have hm3 : 3 ≤ m := (_flower_nat_arith hcardL hcard (Nat.zero_le m)).1
  have hcm : cardBool M - 3 = m - 2 := (_flower_nat_arith hcardL hcard (Nat.zero_le m)).2.1
  have hw_split : ∀ p : Fin P,
      wFlower M h p = (if L p then 1 else 0) + (if p == h then m - 2 else 0) := by
    intro p
    unfold wFlower
    rw [hcm]
    dsimp only [L]
    by_cases hph : p = h
    · subst hph; simp [hM]
    · simp [beq_false_of_ne hph, bne_iff_ne.mpr hph]
  let d := sumFin P (fun q => if L q then boolDist (X h) (X q) else 0)
  have hd_prop : d ≤ m ∧ (d = m ↔ isSeparating M h X = true) := by
    have hbd : d = sumFin P (fun q => if L q then (if (X q != X h) then 1 else 0) else 0) := by
      apply sumFin_congr; intro q; unfold boolDist
      cases L q <;> cases X h <;> cases X q <;> rfl
    rw [hbd]
    exact sumFin_sub_indicator_le_and_eq L (fun q => X q != X h)
  have hT_F : (X h = false → starSumTrue (wFlower M h) X = d ∧ starSumFalse (wFlower M h) X = (2 * m - 2) - d) ∧
              (X h = true  → starSumFalse (wFlower M h) X = d ∧ starSumTrue (wFlower M h) X = (2 * m - 2) - d) := by
    have htot : starTotalWeight (wFlower M h) = 2 * m - 2 := by
      unfold starTotalWeight
      have hs : sumFin P (wFlower M h) =
          sumFin P (fun p => (if L p then 1 else 0) + (if p == h then m - 2 else 0)) :=
        sumFin_congr P _ _ hw_split
      rw [hs, sumFin_add_nat, sumFin_ite_eq h (fun _ => m - 2)]
      exact (_flower_nat_arith hcardL hcard (Nat.zero_le m)).2.2.1
    have hsum := starSumTrue_add_starSumFalse (wFlower M h) X
    rw [htot] at hsum
    constructor
    · intro hxh
      have ht : starSumTrue (wFlower M h) X = d := by
        unfold starSumTrue
        have hs2 : sumFin P (fun p => if X p then wFlower M h p else 0) =
            sumFin P (fun p => (if L p then boolDist false (X p) else 0) +
                               (if p == h then (if X p then m - 2 else 0) else 0)) := by
          apply sumFin_congr; intro p; rw [hw_split p]; unfold boolDist
          cases X p <;> cases L p <;> cases (p == h) <;> simp
        rw [hs2, sumFin_add_nat, sumFin_ite_eq h]
        dsimp only [d]
        simp [hxh]
      exact ⟨ht, (_flower_nat_arith hcardL hcard hd_prop.1).2.2.2.1 _ _ hsum ht⟩
    · intro hxh
      have hf : starSumFalse (wFlower M h) X = d := by
        unfold starSumFalse
        have hs2 : sumFin P (fun p => if X p then 0 else wFlower M h p) =
            sumFin P (fun p => (if L p then boolDist true (X p) else 0) +
                               (if p == h then (if X p then 0 else m - 2) else 0)) := by
          apply sumFin_congr; intro p; rw [hw_split p]; unfold boolDist
          cases X p <;> cases L p <;> cases (p == h) <;> simp
        rw [hs2, sumFin_add_nat, sumFin_ite_eq h]
        dsimp only [d]
        simp [hxh]
      exact ⟨hf, (_flower_nat_arith hcardL hcard hd_prop.1).2.2.2.2.1 _ _ hsum hf⟩
  change Nat.min (starSumTrue (wFlower M h) X) (starSumFalse (wFlower M h) X) +
      2 * (if isSeparating M h X then 1 else 0) = d
  have hmin_ite : ∀ a b : Nat, Nat.min a b = if a ≤ b then a else b := fun _ _ => rfl
  rcases hd_prop with ⟨hd_le, hd_iff⟩
  cases hxh : X h
  · rcases hT_F.1 hxh with ⟨h1, h2⟩
    rw [h1, h2, hmin_ite]
    rcases _flower_nat_arith hcardL hcard hd_le with ⟨_, _, _, _, _, h_ne_m, h_eq_m⟩
    cases hsep : isSeparating M h X
    · have hne : d ≠ m := fun heq => by rw [hd_iff.mp heq] at hsep; cases hsep
      simp only [Bool.false_eq_true, ↓reduceIte]; exact h_ne_m hne
    · have heq : d = m := hd_iff.mpr hsep
      rw [heq]; simp only [↓reduceIte]; exact h_eq_m
  · rcases hT_F.2 hxh with ⟨h1, h2⟩
    have hmin_symm : Nat.min ((2 * m - 2) - d) d = Nat.min d ((2 * m - 2) - d) := Nat.min_comm _ _
    rw [h1, h2, hmin_symm, hmin_ite]
    rcases _flower_nat_arith hcardL hcard hd_le with ⟨_, _, _, _, _, h_ne_m, h_eq_m⟩
    cases hsep : isSeparating M h X
    · have hne : d ≠ m := fun heq => by rw [hd_iff.mp heq] at hsep; cases hsep
      simp only [Bool.false_eq_true, ↓reduceIte]; exact h_ne_m hne
    · have heq : d = m := hd_iff.mpr hsep
      rw [heq]; simp only [↓reduceIte]; exact h_eq_m

/-- Canonical embedding of the 7 base parties `Fin 7` into `Fin (6 + k + 1)` (`0..5 ↦ 0..5, 6 ↦ 6 + k`). -/
def liftBaseParty (k : Nat) (q : Fin 7) : Fin (6 + k + 1) :=
  if h : q.val < 6 then ⟨q.val, by omega⟩ else ⟨6 + k, by omega⟩

theorem liftBaseParty_strictMono (k : Nat) {q1 q2 : Fin 7} (hlt : q1.val < q2.val) :
    (liftBaseParty k q1).val < (liftBaseParty k q2).val := by
  unfold liftBaseParty
  have h1 : q1.val < 6 := by omega
  by_cases h2 : q2.val < 6 <;> simp [h1, h2] <;> omega

/-- Slot weights `(2, 1, 1, 1, 1)` for a five-arm weighted star with heavy slot `hIdx : Fin 5`. -/
def flower5SlotW (hIdx : Fin 5) (i : Fin 5) : Nat :=
  if i == hIdx then 2 else 1

/-! ## Section 1: Boolean-Cube Functional Pairing, Even-Parity Basis, & Walsh-Hadamard Inversion -/

/-- Append a final bit `b : Bool` at `Fin.last N` to a vector `A : Fin N → Bool`. -/
def consBoolVec {N : Nat} (b : Bool) (A : Fin N → Bool) : Fin (N + 1) → Bool :=
  Fin.lastCases b A

/-- Drop the final bit at `Fin.last N` from `X : Fin (N + 1) → Bool`. -/
def initBoolVec {N : Nat} (X : Fin (N + 1) → Bool) : Fin N → Bool :=
  fun i => X i.castSucc

/-- Embed a physical subset `A : Fin N → Bool` into `Fin (N + 1) → Bool` with purifier `false`. -/
def extendPhys {N : Nat} (A : Fin N → Bool) : Fin (N + 1) → Bool :=
  consBoolVec false A

/-- Sum an integer-valued function over all `2^N` Boolean vectors `A : Fin N → Bool`. -/
def sumBoolVec : (N : Nat) → ((Fin N → Bool) → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f =>
      sumBoolVec n (fun A => f (consBoolVec false A)) +
      sumBoolVec n (fun A => f (consBoolVec true A))

theorem sumBoolVec_congr {N : Nat} {f g : (Fin N → Bool) → Int}
    (h : ∀ A, f A = g A) : sumBoolVec N f = sumBoolVec N g := by
  induction N with
  | zero => exact h _
  | succ n ih =>
    simp only [sumBoolVec, ih (fun A => h (consBoolVec false A)),
               ih (fun A => h (consBoolVec true A))]

theorem sumBoolVec_add {N : Nat} (f g : (Fin N → Bool) → Int) :
    sumBoolVec N (fun A => f A + g A) = sumBoolVec N f + sumBoolVec N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumBoolVec, ih (fun A => f (consBoolVec false A)) (fun A => g (consBoolVec false A)),
               ih (fun A => f (consBoolVec true A)) (fun A => g (consBoolVec true A))]
    omega

theorem sumBoolVec_sub {N : Nat} (f g : (Fin N → Bool) → Int) :
    sumBoolVec N (fun A => f A - g A) = sumBoolVec N f - sumBoolVec N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumBoolVec, ih (fun A => f (consBoolVec false A)) (fun A => g (consBoolVec false A)),
               ih (fun A => f (consBoolVec true A)) (fun A => g (consBoolVec true A))]
    omega

theorem sumBoolVec_ite_eq {N : Nat} (B : Fin N → Bool) (f : (Fin N → Bool) → Int) :
    sumBoolVec N (fun A => if subsetEqBool B A then f A else 0) = f B := by
  have sumBoolVec_zero (N : Nat) : sumBoolVec N (fun _ => 0) = 0 := by
    induction N with
    | zero => rfl
    | succ n ih => simp [sumBoolVec, ih]
  have initBoolVec_consBoolVec {N : Nat} (b : Bool) (A : Fin N → Bool) :
      initBoolVec (consBoolVec b A) = A := by
    funext i; simp [initBoolVec, consBoolVec]
  have consBoolVec_init_last {N : Nat} (X : Fin (N + 1) → Bool) :
      consBoolVec (X (Fin.last N)) (initBoolVec X) = X := by
    funext p
    unfold consBoolVec initBoolVec
    refine Fin.lastCases ?_ ?_ p <;> simp
  induction N with
  | zero =>
    have heq : (fun i : Fin 0 => Fin.elim0 i) = B := by funext i; exact Fin.elim0 i
    dsimp only [sumBoolVec]
    rw [heq, (subsetEqBool_eq_true_iff B B).mpr rfl]
    rfl
  | succ n ih =>
    simp only [sumBoolVec]
    cases hb : B (Fin.last n)
    · have hfalse : sumBoolVec n (fun A => if subsetEqBool B (consBoolVec false A) then f (consBoolVec false A) else 0) =
          sumBoolVec n (fun A => if subsetEqBool (initBoolVec B) A then f (consBoolVec false A) else 0) := by
        apply sumBoolVec_congr; intro A
        by_cases hA : initBoolVec B = A
        · have hBA : B = consBoolVec false A := by
            rw [← hA, ← hb]; exact (consBoolVec_init_last B).symm
          rw [(subsetEqBool_eq_true_iff _ _).mpr hA, (subsetEqBool_eq_true_iff _ _).mpr hBA]
        · have hBA : B ≠ consBoolVec false A := fun h => hA (by rw [h, initBoolVec_consBoolVec])
          have hf1 : subsetEqBool (initBoolVec B) A = false :=
            Bool.eq_false_iff.mpr (fun h => hA ((subsetEqBool_eq_true_iff _ _).mp h))
          have hf2 : subsetEqBool B (consBoolVec false A) = false :=
            Bool.eq_false_iff.mpr (fun h => hBA ((subsetEqBool_eq_true_iff _ _).mp h))
          rw [hf1, hf2]
      have htrue : sumBoolVec n (fun A => if subsetEqBool B (consBoolVec true A) then f (consBoolVec true A) else 0) = 0 := by
        rw [sumBoolVec_congr (g := fun _ => 0)]
        · exact sumBoolVec_zero n
        · intro A
          have hne : B ≠ consBoolVec true A := fun h => by
            have hl := congrFun h (Fin.last n)
            simp [consBoolVec, hb] at hl
          have hf2 : subsetEqBool B (consBoolVec true A) = false :=
            Bool.eq_false_iff.mpr (fun h => hne ((subsetEqBool_eq_true_iff _ _).mp h))
          rw [hf2]; rfl
      rw [hfalse, htrue, ih (initBoolVec B) (fun A => f (consBoolVec false A)), Int.add_zero]
      rw [← hb, consBoolVec_init_last]
    · have hfalse : sumBoolVec n (fun A => if subsetEqBool B (consBoolVec false A) then f (consBoolVec false A) else 0) = 0 := by
        rw [sumBoolVec_congr (g := fun _ => 0)]
        · exact sumBoolVec_zero n
        · intro A
          have hne : B ≠ consBoolVec false A := fun h => by
            have hl := congrFun h (Fin.last n)
            simp [consBoolVec, hb] at hl
          have hf2 : subsetEqBool B (consBoolVec false A) = false :=
            Bool.eq_false_iff.mpr (fun h => hne ((subsetEqBool_eq_true_iff _ _).mp h))
          rw [hf2]; rfl
      have htrue : sumBoolVec n (fun A => if subsetEqBool B (consBoolVec true A) then f (consBoolVec true A) else 0) =
          sumBoolVec n (fun A => if subsetEqBool (initBoolVec B) A then f (consBoolVec true A) else 0) := by
        apply sumBoolVec_congr; intro A
        by_cases hA : initBoolVec B = A
        · have hBA : B = consBoolVec true A := by
            rw [← hA, ← hb]; exact (consBoolVec_init_last B).symm
          rw [(subsetEqBool_eq_true_iff _ _).mpr hA, (subsetEqBool_eq_true_iff _ _).mpr hBA]
        · have hBA : B ≠ consBoolVec true A := fun h => hA (by rw [h, initBoolVec_consBoolVec])
          have hf1 : subsetEqBool (initBoolVec B) A = false :=
            Bool.eq_false_iff.mpr (fun h => hA ((subsetEqBool_eq_true_iff _ _).mp h))
          have hf2 : subsetEqBool B (consBoolVec true A) = false :=
            Bool.eq_false_iff.mpr (fun h => hBA ((subsetEqBool_eq_true_iff _ _).mp h))
          rw [hf1, hf2]
      rw [hfalse, htrue, ih (initBoolVec B) (fun A => f (consBoolVec true A)), Int.zero_add]
      rw [← hb, consBoolVec_init_last]

/-- Pairing `⟨D, S⟩` of a physical-subset functional `D : (Fin N → Bool) → Int`
    with any boundary+purifier function `S : (Fin (N + 1) → Bool) → Int`. -/
def evalPhys {N : Nat} (D : (Fin N → Bool) → Int) (S : (Fin (N + 1) → Bool) → Int) : Int :=
  sumBoolVec N (fun A => D A * S (extendPhys A))

theorem evalPhys_sub {N : Nat} (D : (Fin N → Bool) → Int) (S1 S2 : (Fin (N + 1) → Bool) → Int) :
    evalPhys D (fun X => S1 X - S2 X) = evalPhys D S1 - evalPhys D S2 := by
  unfold evalPhys
  rw [sumBoolVec_congr (fun A => Int.mul_sub (D A) (S1 (extendPhys A)) (S2 (extendPhys A)))]
  exact sumBoolVec_sub _ _

theorem evalPhys_smul {N : Nat} (D : (Fin N → Bool) → Int) (c : Int) (S : (Fin (N + 1) → Bool) → Int) :
    evalPhys D (fun X => c * S X) = c * evalPhys D S := by
  have sumBoolVec_mul_left {N : Nat} (c : Int) (f : (Fin N → Bool) → Int) :
      sumBoolVec N (fun A => c * f A) = c * sumBoolVec N f := by
    induction N with
    | zero => rfl
    | succ n ih =>
      simp only [sumBoolVec, ih (fun A => f (consBoolVec false A)),
                 ih (fun A => f (consBoolVec true A)), Int.mul_add]
  unfold evalPhys
  have hcomm : ∀ A, D A * (c * S (extendPhys A)) = c * (D A * S (extendPhys A)) := by
    intro A; rw [← Int.mul_assoc, Int.mul_comm (D A) c, Int.mul_assoc]
  rw [sumBoolVec_congr hcomm, sumBoolVec_mul_left]

/-- `GF(2)` dot-product parity `|M ∩ X| mod 2` (`0` or `1` as `Nat`, `0` or `1` as `Int`). -/
def evenParityNat {P : Nat} (M X : Fin P → Bool) : Nat :=
  (cardBool (fun p => M p && X p)) % 2

/-- Auxiliary definition `evenParityInt` in `StarBasis1`. -/
def evenParityInt {P : Nat} (M X : Fin P → Bool) : Int :=
  Int.ofNat (evenParityNat M X)

/-- Walsh character `(-1)^{|U ∩ A|} = 1 - 2 * evenParityInt U A ∈ {+1, -1}`. -/
def walshSign {N : Nat} (U A : Fin N → Bool) : Int :=
  1 - 2 * evenParityInt U A

/-- Canonical even-cardinality lift `U ↦ M ⊆ Fin (N + 1)` using purifier `Fin.last N` as parity bit. -/
def liftEvenSubset {N : Nat} (U : Fin N → Bool) : Fin (N + 1) → Bool :=
  consBoolVec (decide (cardBool U % 2 = 1)) U

/-- If `D` vanishes on the empty set and on every non-empty even-cardinality parity functional, then `D = 0`. -/
theorem phys_functional_eq_zero_of_evenParity_zero {N : Nat}
    (D : (Fin N → Bool) → Int)
    (hD0 : D (fun _ => false) = 0)
    (heven : ∀ M : Fin (N + 1) → Bool, 2 ≤ cardBool M → cardBool M % 2 = 0 →
      evalPhys D (evenParityInt M) = 0) :
    ∀ A : Fin N → Bool, D A = 0 := by
  have two_evenParityInt_liftEvenSubset {N : Nat} (U A : Fin N → Bool) :
      2 * evenParityInt (liftEvenSubset U) (extendPhys A) = 1 - walshSign U A := by
    have heq : evenParityNat (liftEvenSubset U) (extendPhys A) = evenParityNat U A := by
      unfold evenParityNat cardBool liftEvenSubset extendPhys
      simp only [sumFin]
      have hinit : sumFin N (fun i : Fin N => if (consBoolVec (decide (cardBool U % 2 = 1)) U i.castSucc &&
                                                  consBoolVec false A i.castSucc) then 1 else 0) =
          sumFin N (fun i : Fin N => if (U i && A i) then 1 else 0) := by
        apply sumFin_congr; intro i; simp [consBoolVec]
      rw [hinit]
      simp [consBoolVec]
    unfold walshSign evenParityInt
    rw [heq]; omega
  have liftEvenSubset_even_and_ge2 {N : Nat} (U : Fin N → Bool)
      (hne : U ≠ (fun _ => false)) :
      2 ≤ cardBool (liftEvenSubset U) ∧ cardBool (liftEvenSubset U) % 2 = 0 := by
    have hcard : cardBool (liftEvenSubset U) =
        cardBool U + (if cardBool U % 2 = 1 then 1 else 0) := by
      unfold liftEvenSubset cardBool
      simp only [sumFin]
      have hinit : sumFin N (fun i : Fin N => if consBoolVec (decide (sumFin N (fun j => if U j then 1 else 0) % 2 = 1)) U i.castSucc then 1 else 0) =
          sumFin N (fun i : Fin N => if U i then 1 else 0) := by
        apply sumFin_congr; intro i; simp [consBoolVec]
      rw [hinit]
      simp [consBoolVec]
    have hpos : 0 < cardBool U := by
      by_cases h0 : cardBool U = 0
      · exfalso; apply hne; funext i
        by_cases hi : U i = true
        · have hle : 1 ≤ cardBool U := by
            have h1 : (if U i then 1 else 0) ≤ cardBool U := by
              unfold cardBool
              have hle_sum : ∀ (m : Nat) (f : Fin m → Nat) (x : Fin m), f x ≤ sumFin m f := by
                intro m; induction m with
                | zero => intro _ x; exact Fin.elim0 x
                | succ m' ihm =>
                  intro f x; simp only [sumFin]
                  refine Fin.lastCases ?_ ?_ x
                  · omega
                  · intro j; have := ihm (fun k => f k.castSucc) j; omega
              exact hle_sum N (fun p => if U p then 1 else 0) i
            simpa [hi] using h1
          omega
        · exact Bool.eq_false_iff.mpr hi
      · omega
    rw [hcard]
    split <;> omega
  have sumBoolVec_mul_left {N : Nat} (c : Int) (f : (Fin N → Bool) → Int) :
      sumBoolVec N (fun A => c * f A) = c * sumBoolVec N f := by
    induction N with
    | zero => rfl
    | succ n ih =>
      simp only [sumBoolVec, ih (fun A => f (consBoolVec false A)),
                 ih (fun A => f (consBoolVec true A)), Int.mul_add]
  have sumBoolVec_walshSign_orthog {N : Nat} (A B : Fin N → Bool) :
      sumBoolVec N (fun U => walshSign U A * walshSign U B) =
        if subsetEqBool A B then (2 : Int) ^ N else 0 := by
    have walshSign_cons {N : Nat} (u a : Bool) (U A : Fin N → Bool) :
        walshSign (consBoolVec u U) (consBoolVec a A) =
          (if u && a then -1 else 1) * walshSign U A := by
      unfold walshSign evenParityInt evenParityNat cardBool
      simp only [sumFin]
      have hinit : sumFin N (fun i : Fin N => if (consBoolVec u U i.castSucc && consBoolVec a A i.castSucc) then 1 else 0) =
          sumFin N (fun i : Fin N => if (U i && A i) then 1 else 0) := by
        apply sumFin_congr; intro i; simp [consBoolVec]
      rw [hinit]
      simp only [consBoolVec, Fin.lastCases_last]
      let s := sumFin N (fun i : Fin N => if (U i && A i) then 1 else 0)
      change 1 - 2 * Int.ofNat ((s + if (u && a) then 1 else 0) % 2) =
             (if (u && a) then -1 else 1) * (1 - 2 * Int.ofNat (s % 2))
      cases (u && a) <;> simp <;> omega
    have initBoolVec_consBoolVec {N : Nat} (b : Bool) (A : Fin N → Bool) :
        initBoolVec (consBoolVec b A) = A := by
      funext i; simp [initBoolVec, consBoolVec]
    have consBoolVec_init_last {N : Nat} (X : Fin (N + 1) → Bool) :
        consBoolVec (X (Fin.last N)) (initBoolVec X) = X := by
      funext p
      unfold consBoolVec initBoolVec
      refine Fin.lastCases ?_ ?_ p <;> simp
    induction N with
    | zero =>
      have hAB : A = B := by funext i; exact Fin.elim0 i
      subst hAB
      simp [sumBoolVec, (subsetEqBool_eq_true_iff A A).mpr rfl, walshSign, evenParityInt, evenParityNat, cardBool, sumFin]
    | succ n ih =>
      rw [← consBoolVec_init_last A, ← consBoolVec_init_last B]
      let a := A (Fin.last n)
      let b := B (Fin.last n)
      let A0 := initBoolVec A
      let B0 := initBoolVec B
      change sumBoolVec (n + 1) (fun U => walshSign U (consBoolVec a A0) * walshSign U (consBoolVec b B0)) =
             if subsetEqBool (consBoolVec a A0) (consBoolVec b B0) then (2 : Int) ^ (n + 1) else 0
      simp only [sumBoolVec]
      have h0 : sumBoolVec n (fun U => walshSign (consBoolVec false U) (consBoolVec a A0) *
                                       walshSign (consBoolVec false U) (consBoolVec b B0)) =
          sumBoolVec n (fun U => walshSign U A0 * walshSign U B0) := by
        apply sumBoolVec_congr; intro U
        rw [walshSign_cons false a U A0, walshSign_cons false b U B0]
        simp
      have h1 : sumBoolVec n (fun U => walshSign (consBoolVec true U) (consBoolVec a A0) *
                                       walshSign (consBoolVec true U) (consBoolVec b B0)) =
          ((if a then -1 else 1) * (if b then -1 else 1)) *
            sumBoolVec n (fun U => walshSign U A0 * walshSign U B0) := by
        rw [← sumBoolVec_mul_left]
        apply sumBoolVec_congr; intro U
        rw [walshSign_cons true a U A0, walshSign_cons true b U B0]
        simp only [Bool.true_and]
        have hmul : ∀ x y z w : Int, (x * y) * (z * w) = (x * z) * (y * w) := by
          intro x y z w
          rw [Int.mul_assoc x y (z * w), ← Int.mul_assoc y z w, Int.mul_comm y z,
              Int.mul_assoc z y w, ← Int.mul_assoc x z (y * w)]
        exact hmul _ _ _ _
      rw [h0, h1, ih A0 B0]
      by_cases hab : a = b
      · rw [← hab]
        have hsign : (if a then (-1 : Int) else 1) * (if a then -1 else 1) = 1 := by cases a <;> rfl
        have heq_iff : subsetEqBool (consBoolVec a A0) (consBoolVec a B0) = subsetEqBool A0 B0 := by
          by_cases h0eq : A0 = B0
          · rw [← h0eq, (subsetEqBool_eq_true_iff _ _).mpr rfl, (subsetEqBool_eq_true_iff _ _).mpr rfl]
          · have hne : consBoolVec a A0 ≠ consBoolVec a B0 := fun h =>
              h0eq (by simpa [initBoolVec_consBoolVec] using congrArg initBoolVec h)
            rw [Bool.eq_false_iff.mpr (fun h => h0eq ((subsetEqBool_eq_true_iff _ _).mp h)),
                Bool.eq_false_iff.mpr (fun h => hne ((subsetEqBool_eq_true_iff _ _).mp h))]
        rw [hsign, Int.one_mul, heq_iff]
        cases subsetEqBool A0 B0
        · simp
        · simp only [↓reduceIte, Int.pow_succ]; omega
      · have hsign : (if a then (-1 : Int) else 1) * (if b then -1 else 1) = -1 := by
          cases ha : a <;> cases hb : b <;> rw [ha, hb] at hab <;> first | exact absurd rfl hab | rfl
        have hne : consBoolVec a A0 ≠ consBoolVec b B0 := fun h =>
          hab (by simpa [consBoolVec] using congrFun h (Fin.last n))
        have hsubf : subsetEqBool (consBoolVec a A0) (consBoolVec b B0) = false :=
          Bool.eq_false_iff.mpr (fun h => hne ((subsetEqBool_eq_true_iff _ _).mp h))
        rw [hsign, hsubf]; simp; omega
  have walshSign_symm {N : Nat} (U A : Fin N → Bool) :
      walshSign U A = walshSign A U := by
    unfold walshSign evenParityInt evenParityNat cardBool
    have hc : sumFin N (fun p => if U p && A p then 1 else 0) =
        sumFin N (fun p => if A p && U p then 1 else 0) := by
      apply sumFin_congr; intro p; rw [Bool.and_comm]
    dsimp only
    rw [hc]
  have sumBoolVec_swap {M N : Nat} (F : (Fin M → Bool) → (Fin N → Bool) → Int) :
      sumBoolVec M (fun U => sumBoolVec N (fun A => F U A)) =
        sumBoolVec N (fun A => sumBoolVec M (fun U => F U A)) := by
    induction M with
    | zero => rfl
    | succ m ih =>
      simp only [sumBoolVec, ih (fun U A => F (consBoolVec false U) A),
                 ih (fun U A => F (consBoolVec true U) A), ← sumBoolVec_add]
  have sumBoolVec_const (N : Nat) (c : Int) :
      sumBoolVec N (fun _ => c) = (2 : Int) ^ N * c := by
    induction N with
    | zero => simp [sumBoolVec]
    | succ n ih =>
      simp only [sumBoolVec, ih]
      rw [Int.pow_succ]
      have h2 : (2 : Int) ^ n * 2 * c = (2 : Int) ^ n * c + (2 : Int) ^ n * c := by
        rw [Int.mul_assoc, Int.two_mul, Int.mul_add]
      omega
  have sumBoolVec_zero (N : Nat) : sumBoolVec N (fun _ => 0) = 0 := by
    induction N with
    | zero => rfl
    | succ n ih => simp [sumBoolVec, ih]
  let S_D : Int := sumBoolVec N D
  have hwalsh_const : ∀ U : Fin N → Bool,
      sumBoolVec N (fun A => D A * walshSign U A) = S_D := by
    intro U
    have hdiff0 : sumBoolVec N (fun A => D A * (1 - walshSign U A)) = 0 := by
      by_cases hU0 : U = (fun _ => false)
      · subst hU0
        have hw1 : ∀ A : Fin N → Bool, walshSign (fun _ => false) A = 1 := by
          intro A; unfold walshSign evenParityInt evenParityNat cardBool
          have hz : ∀ m, sumFin m (fun _ => 0) = 0 := fun m => by
            induction m with | zero => rfl | succ m' ihm => simp [sumFin, ihm]
          simp [hz N]
        rw [sumBoolVec_congr (g := fun _ => 0) (fun A => by rw [hw1 A]; simp)]
        exact sumBoolVec_zero N
      · rcases liftEvenSubset_even_and_ge2 U hU0 with ⟨hge2, hev⟩
        have h0 := heven (liftEvenSubset U) hge2 hev
        have h2 := congrArg (fun x => 2 * x) h0
        simp only [Int.mul_zero] at h2
        rw [← evalPhys_smul] at h2
        unfold evalPhys at h2
        rw [← h2]
        apply sumBoolVec_congr; intro A
        dsimp only
        rw [← two_evenParityInt_liftEvenSubset U A, ← Int.mul_assoc,
            Int.mul_comm (D A) 2, Int.mul_assoc]
    have hsplit : sumBoolVec N (fun A => D A * (1 - walshSign U A)) =
        S_D - sumBoolVec N (fun A => D A * walshSign U A) := by
      dsimp only [S_D]
      rw [← sumBoolVec_sub]
      apply sumBoolVec_congr; intro A; rw [Int.mul_sub, Int.mul_one]
    omega
  have hrecon : ∀ B : Fin N → Bool,
      (2 : Int) ^ N * D B =
        sumBoolVec N (fun U => sumBoolVec N (fun A => D A * walshSign U A * walshSign U B)) := by
    intro B
    rw [sumBoolVec_swap]
    have hinner : ∀ A : Fin N → Bool,
        sumBoolVec N (fun U => D A * walshSign U A * walshSign U B) =
          if subsetEqBool A B then (2 : Int) ^ N * D A else 0 := by
      intro A
      rw [sumBoolVec_congr (fun U => Int.mul_assoc (D A) (walshSign U A) (walshSign U B)),
          sumBoolVec_mul_left, sumBoolVec_walshSign_orthog A B]
      cases subsetEqBool A B <;> simp [Int.mul_comm]
    rw [sumBoolVec_congr hinner]
    have hsym : ∀ A : Fin N → Bool, subsetEqBool A B = subsetEqBool B A := by
      intro A
      by_cases h : A = B
      · subst h; rfl
      · have h2 : B ≠ A := fun h' => h h'.symm
        rw [Bool.eq_false_iff.mpr (fun x => h ((subsetEqBool_eq_true_iff _ _).mp x)),
            Bool.eq_false_iff.mpr (fun x => h2 ((subsetEqBool_eq_true_iff _ _).mp x))]
    rw [sumBoolVec_congr (fun A => by rw [hsym A]), sumBoolVec_ite_eq B]
  have h2pos : 0 < (2 : Int) ^ N := by
    have hpow : ∀ m : Nat, 0 < (2 : Int) ^ m := fun m => by
      induction m with
      | zero => decide
      | succ n ih => rw [Int.pow_succ]; omega
    exact hpow N
  -- Evaluate `hrecon` at `B = (fun _ => false)` to deduce `S_D = 0`:
  have hSD0 : S_D = 0 := by
    have hr0 := hrecon (fun _ => false)
    rw [hD0, Int.mul_zero] at hr0
    have hw0 : ∀ U : Fin N → Bool, walshSign U (fun _ => false) = 1 := by
      intro U; rw [walshSign_symm]; unfold walshSign evenParityInt evenParityNat cardBool
      have hz : ∀ m, sumFin m (fun _ => 0) = 0 := fun m => by
        induction m with | zero => rfl | succ m' ihm => simp [sumFin, ihm]
      simp [hz N]
    have hrhs : sumBoolVec N (fun U => sumBoolVec N (fun A => D A * walshSign U A * walshSign U (fun _ => false))) =
        (2 : Int) ^ N * S_D := by
      rw [← sumBoolVec_const N S_D]
      apply sumBoolVec_congr; intro U
      rw [sumBoolVec_congr (fun A => by rw [hw0 U, Int.mul_one]), hwalsh_const U]
    rw [hrhs] at hr0
    rcases Int.mul_eq_zero.mp hr0.symm with hpow0 | hs0
    · omega
    · exact hs0
  -- Now evaluate `hrecon` at arbitrary `B : Fin N → Bool`:
  intro B
  have hrB := hrecon B
  have hrhsB : sumBoolVec N (fun U => sumBoolVec N (fun A => D A * walshSign U A * walshSign U B)) = 0 := by
    rw [sumBoolVec_congr (g := fun _ => 0)]
    · exact sumBoolVec_zero N
    · intro U
      rw [sumBoolVec_congr (fun A => by rw [Int.mul_comm (D A * walshSign U A) (walshSign U B)]),
          sumBoolVec_mul_left, hwalsh_const U, hSD0, Int.mul_zero]
  rw [hrhsB] at hrB
  rcases Int.mul_eq_zero.mp hrB with hpow0 | hDB0
  · omega
  · exact hDB0

end HECK24

end

end Papers.hec_ladder_facets
