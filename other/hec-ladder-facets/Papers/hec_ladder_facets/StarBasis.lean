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

public import Papers.hec_ladder_facets.StarBasis2

/-!
# StarBasis

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

universe u

/-! ## Two-Stage Weighted-Hamming Composition Splitting (`l1_composition_splits`) -/


/-- Two-sided weighted contraction soundness for `minCutEntropy` over any `OrderedWeightMonoid W` with non-negative edge weights. -/
theorem two_sided_weighted_contraction_minCutEntropy_W
    {W : Type u} [OrderedWeightMonoid W]
    {V P M_in R_out : Nat}
    (alpha : Fin M_in → Nat)
    (beta  : Fin R_out → Nat)
    (F : (Fin M_in → Bool) → (Fin R_out → Bool))
    (hcontract : ∀ x y : Fin M_in → Bool,
      boolVecDist beta (F x) (F y) ≤ boolVecDist alpha x y)
    (subsetsL : Fin M_in → (Fin P → Bool))
    (subsetsR : Fin R_out → (Fin P → Bool))
    (hbdy : ∀ p : Fin P, F (fun i => subsetsL i p) = (fun j => subsetsR j p))
    (edges : List (Fin V × Fin V × W))
    (hw : ∀ e ∈ edges, (0 : W) ≤ e.2.2)
    (bdyRegion : Fin V → Option (Fin P)) :
    sumFinW R_out (fun j => nsmulW (beta j) (minCutEntropy edges bdyRegion (subsetsR j))) ≤
      sumFinW M_in (fun i => nsmulW (alpha i) (minCutEntropy edges bdyRegion (subsetsL i))) := by
  have nsmulW_mono_right : ∀ (n : Nat) {a b : W}, a ≤ b → nsmulW n a ≤ nsmulW n b := by
    intro n; induction n with
    | zero => intro _ _ _; exact owm_le_refl 0
    | succ n ih => intro a b hab; exact owm_add_le_add (ih hab) hab
  have sumFinW_weighted_cutWeightW_decomp :
      ∀ {m : Nat} (wt : Fin m → Nat) (es : List (Fin V × Fin V × W)) (cuts : Fin m → Fin V → Bool),
        sumFinW m (fun i => nsmulW (wt i) (cutWeightW es (cuts i))) =
          match es with
          | [] => 0
          | (u, v, w) :: rest =>
            nsmulW (boolVecDist wt (fun i => cuts i u) (fun i => cuts i v)) w +
            sumFinW m (fun i => nsmulW (wt i) (cutWeightW rest (cuts i))) := by
    intro m wt es cuts
    cases es with
    | nil =>
      have h0 : sumFinW m (fun i => nsmulW (wt i) (cutWeightW ([] : List (Fin V × Fin V × W)) (cuts i))) =
                sumFinW m (fun _ => (0 : W)) := by
        apply sumFinW_congr; intro i; simp [cutWeightW, nsmulW_zero_right]
      rw [h0, sumFinW_zero]
    | cons e rest =>
      rcases e with ⟨u, v, w⟩
      have hsplit : sumFinW m (fun i => nsmulW (wt i) (cutWeightW ((u, v, w) :: rest) (cuts i))) =
          sumFinW m (fun i =>
            nsmulW (if cuts i u != cuts i v then wt i else 0) w +
            nsmulW (wt i) (cutWeightW rest (cuts i))) := by
        apply sumFinW_congr; intro i
        simp only [cutWeightW, nsmulW_add_right]
        cases (cuts i u != cuts i v)
        · simp [nsmulW_zero_right, nsmulW_zero]
        · simp
      rw [hsplit, sumFinW_add, sumFinW_nsmulW]
      rfl
  let lhsCuts : Fin M_in → Fin V → Bool :=
    fun i => optimalHomologousCut edges bdyRegion (subsetsL i)
  let rhsCuts : Fin R_out → Fin V → Bool :=
    fun j v => F (fun i => lhsCuts i v) j
  have hcut_aux : ∀ (es : List (Fin V × Fin V × W)),
      (∀ e ∈ es, (0 : W) ≤ e.2.2) →
      sumFinW R_out (fun j => nsmulW (beta j) (cutWeightW es (rhsCuts j))) ≤
        sumFinW M_in (fun i => nsmulW (alpha i) (cutWeightW es (lhsCuts i))) := by
    intro es
    induction es with
    | nil =>
      intro _
      rw [sumFinW_weighted_cutWeightW_decomp, sumFinW_weighted_cutWeightW_decomp]
      exact owm_le_refl 0
    | cons e rest ih =>
      intro hw_es
      rcases e with ⟨u, v, w⟩
      rw [sumFinW_weighted_cutWeightW_decomp, sumFinW_weighted_cutWeightW_decomp]
      dsimp only [rhsCuts]
      have hw0 : (0 : W) ≤ w := hw_es (u, v, w) (.head rest)
      have hedge := nsmulW_mono_left (hcontract (fun i => lhsCuts i u) (fun i => lhsCuts i v)) hw0
      exact owm_add_le_add hedge (ih (fun e' he' => hw_es e' (.tail _ he')))
  have hrhs_le :
      sumFinW R_out (fun j => nsmulW (beta j) (minCutEntropy edges bdyRegion (subsetsR j))) ≤
        sumFinW R_out (fun j => nsmulW (beta j) (cutWeightW edges (rhsCuts j))) := by
    apply sumFinW_le; intro j
    apply nsmulW_mono_right (beta j)
    apply minCutEntropy_le_of_homologous
    intro v p hv
    dsimp only [rhsCuts, lhsCuts]
    have hlhs_v : (fun i => optimalHomologousCut edges bdyRegion (subsetsL i) v) =
        (fun i => subsetsL i p) := by
      funext i
      exact optimalHomologousCut_homologous edges bdyRegion (subsetsL i) v p hv
    rw [hlhs_v]
    exact congrFun (hbdy p) j
  exact owm_le_trans hrhs_le (hcut_aux edges hw)

/-! ### Two-Stage Feed-Forward Contraction Definitions & Stage-Balance Slacks -/

/-- Stage-1 zero-fixing condition: maps the zero input to zero state and zero output. -/
def ZeroFixingStage1 {L1 K R1 : Nat}
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool)) : Prop :=
  f1 (fun _ => false) = (fun _ => false, fun _ => false)

/-- Stage-1 weighted contraction predicate: `d_{wC}(c1, c2) + d_{wR1}(y1, y2) ≤ d_{wL1}(x1, x2)`. -/
def ContractiveStage1 {L1 K R1 : Nat}
    (wL1 : Fin L1 → Nat) (wC : Fin K → Nat) (wR1 : Fin R1 → Nat)
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool)) : Prop :=
  ∀ x y : Fin L1 → Bool,
    boolVecDist wC (f1 x).1 (f1 y).1 + boolVecDist wR1 (f1 x).2 (f1 y).2 ≤
      boolVecDist wL1 x y

/-- Stage-2 zero-fixing condition: maps zero state and zero input to zero output. -/
def ZeroFixingStage2 {K L2 R2 : Nat}
    (f2 : (Fin K → Bool) → (Fin L2 → Bool) → (Fin R2 → Bool)) : Prop :=
  f2 (fun _ => false) (fun _ => false) = (fun _ => false)

/-- Stage-2 weighted contraction predicate: `d_{wR2}(z1, z2) ≤ d_{wC}(c1, c2) + d_{wL2}(x1, x2)`. -/
def ContractiveStage2 {K L2 R2 : Nat}
    (wC : Fin K → Nat) (wL2 : Fin L2 → Nat) (wR2 : Fin R2 → Nat)
    (f2 : (Fin K → Bool) → (Fin L2 → Bool) → (Fin R2 → Bool)) : Prop :=
  ∀ (c1 c2 : Fin K → Bool) (x y : Fin L2 → Bool),
    boolVecDist wR2 (f2 c1 x) (f2 c2 y) ≤
      boolVecDist wC c1 c2 + boolVecDist wL2 x y

/-- Feed-forward composition `fComp(x1, x2) = ((f1 x1).2, f2 (f1 x1).1 x2)`. -/
def ffCompose {L1 K R1 L2 R2 : Nat}
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool))
    (f2 : (Fin K → Bool) → (Fin L2 → Bool) → (Fin R2 → Bool))
    (x : (Fin L1 → Bool) × (Fin L2 → Bool)) :
    (Fin R1 → Bool) × (Fin R2 → Bool) :=
  ((f1 x.1).2, f2 (f1 x.1).1 x.2)

/-- Induced state-region schedule `subC k p := (f1 (subL1 · p)).1 k`. -/
def ffSubC {L1 K R1 P : Nat}
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool))
    (subL1 : Fin L1 → (Fin P → Bool))
    (k : Fin K) (p : Fin P) : Bool :=
  (f1 (fun i => subL1 i p)).1 k

/-- Induced Stage-1 RHS subset schedule `subR1 j p := (f1 (subL1 · p)).2 j`. -/
def ffSubR1 {L1 K R1 P : Nat}
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool))
    (subL1 : Fin L1 → (Fin P → Bool))
    (j : Fin R1) (p : Fin P) : Bool :=
  (f1 (fun i => subL1 i p)).2 j

/-- Induced Stage-2 RHS subset schedule `subR2 j p := f2 (subC · p) (subL2 · p) j`. -/
def ffSubR2 {L1 K R1 L2 R2 P : Nat}
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool))
    (f2 : (Fin K → Bool) → (Fin L2 → Bool) → (Fin R2 → Bool))
    (subL1 : Fin L1 → (Fin P → Bool))
    (subL2 : Fin L2 → (Fin P → Bool))
    (j : Fin R2) (p : Fin P) : Bool :=
  f2 (fun k => ffSubC f1 subL1 k p) (fun i => subL2 i p) j

/-- Signed Stage-1 party balance slack `LHS_1(p) - (State(p) + RHS_1(p))`. -/
def ffDelta1 {L1 K R1 P : Nat}
    (wL1 : Fin L1 → Nat) (wC : Fin K → Nat) (wR1 : Fin R1 → Nat)
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool))
    (subL1 : Fin L1 → (Fin P → Bool)) (p : Fin P) : Int :=
  Int.ofNat (boolVecDist wL1 (fun i => subL1 i p) (fun _ => false)) -
  Int.ofNat (boolVecDist wC (fun k => ffSubC f1 subL1 k p) (fun _ => false) +
             boolVecDist wR1 (fun j => ffSubR1 f1 subL1 j p) (fun _ => false))

/-- Signed Stage-2 party balance slack `(State(p) + LHS_2(p)) - RHS_2(p)`. -/
def ffDelta2 {L1 K R1 L2 R2 P : Nat}
    (wC : Fin K → Nat) (wL2 : Fin L2 → Nat) (wR2 : Fin R2 → Nat)
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool))
    (f2 : (Fin K → Bool) → (Fin L2 → Bool) → (Fin R2 → Bool))
    (subL1 : Fin L1 → (Fin P → Bool))
    (subL2 : Fin L2 → (Fin P → Bool)) (p : Fin P) : Int :=
  Int.ofNat (boolVecDist wC (fun k => ffSubC f1 subL1 k p) (fun _ => false) +
             boolVecDist wL2 (fun i => subL2 i p) (fun _ => false)) -
  Int.ofNat (boolVecDist wR2 (fun j => ffSubR2 f1 f2 subL1 subL2 j p) (fun _ => false))

/-- Signed composed party balance slack `(LHS_1(p) + LHS_2(p)) - (RHS_1(p) + RHS_2(p))`. -/
def ffDeltaTot {L1 K R1 L2 R2 P : Nat}
    (wL1 : Fin L1 → Nat) (wR1 : Fin R1 → Nat)
    (wL2 : Fin L2 → Nat) (wR2 : Fin R2 → Nat)
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool))
    (f2 : (Fin K → Bool) → (Fin L2 → Bool) → (Fin R2 → Bool))
    (subL1 : Fin L1 → (Fin P → Bool))
    (subL2 : Fin L2 → (Fin P → Bool)) (p : Fin P) : Int :=
  Int.ofNat (boolVecDist wL1 (fun i => subL1 i p) (fun _ => false) +
             boolVecDist wL2 (fun i => subL2 i p) (fun _ => false)) -
  Int.ofNat (boolVecDist wR1 (fun j => ffSubR1 f1 subL1 j p) (fun _ => false) +
             boolVecDist wR2 (fun j => ffSubR2 f1 f2 subL1 subL2 j p) (fun _ => false))

/-- For zero-fixing contractive stages, the two stage slacks are non-negative and sum to the total slack, so global balance implies stage balance. -/
theorem l1_composition_balance_splits
    {L1 K R1 L2 R2 P : Nat}
    (wL1 : Fin L1 → Nat) (wC : Fin K → Nat) (wR1 : Fin R1 → Nat)
    (wL2 : Fin L2 → Nat) (wR2 : Fin R2 → Nat)
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool))
    (f2 : (Fin K → Bool) → (Fin L2 → Bool) → (Fin R2 → Bool))
    (hz1 : ZeroFixingStage1 f1)
    (hc1 : ContractiveStage1 wL1 wC wR1 f1)
    (hz2 : ZeroFixingStage2 f2)
    (hc2 : ContractiveStage2 wC wL2 wR2 f2)
    (subL1 : Fin L1 → (Fin P → Bool))
    (subL2 : Fin L2 → (Fin P → Bool))
    (p : Fin P) :
    0 ≤ ffDelta1 wL1 wC wR1 f1 subL1 p ∧
    0 ≤ ffDelta2 wC wL2 wR2 f1 f2 subL1 subL2 p ∧
    ffDeltaTot wL1 wR1 wL2 wR2 f1 f2 subL1 subL2 p =
      ffDelta1 wL1 wC wR1 f1 subL1 p + ffDelta2 wC wL2 wR2 f1 f2 subL1 subL2 p ∧
    (boolVecDist wR1 (fun j => ffSubR1 f1 subL1 j p) (fun _ => false) +
       boolVecDist wR2 (fun j => ffSubR2 f1 f2 subL1 subL2 j p) (fun _ => false) =
     boolVecDist wL1 (fun i => subL1 i p) (fun _ => false) +
       boolVecDist wL2 (fun i => subL2 i p) (fun _ => false) →
     ffDelta1 wL1 wC wR1 f1 subL1 p = 0 ∧
     ffDelta2 wC wL2 wR2 f1 f2 subL1 subL2 p = 0) := by
  have h1_le :
      boolVecDist wC (fun k => ffSubC f1 subL1 k p) (fun _ => false) +
      boolVecDist wR1 (fun j => ffSubR1 f1 subL1 j p) (fun _ => false) ≤
        boolVecDist wL1 (fun i => subL1 i p) (fun _ => false) := by
    have h := hc1 (fun i => subL1 i p) (fun _ => false)
    rw [hz1] at h
    exact h
  have h2_le :
      boolVecDist wR2 (fun j => ffSubR2 f1 f2 subL1 subL2 j p) (fun _ => false) ≤
        boolVecDist wC (fun k => ffSubC f1 subL1 k p) (fun _ => false) +
        boolVecDist wL2 (fun i => subL2 i p) (fun _ => false) := by
    have h := hc2 (fun k => ffSubC f1 subL1 k p) (fun _ => false)
                  (fun i => subL2 i p) (fun _ => false)
    rw [hz2] at h
    exact h
  have hd1 : 0 ≤ ffDelta1 wL1 wC wR1 f1 subL1 p :=
    Int.sub_nonneg_of_le (Int.ofNat_le.mpr h1_le)
  have hd2 : 0 ≤ ffDelta2 wC wL2 wR2 f1 f2 subL1 subL2 p :=
    Int.sub_nonneg_of_le (Int.ofNat_le.mpr h2_le)
  have hsum : ffDeltaTot wL1 wR1 wL2 wR2 f1 f2 subL1 subL2 p =
      ffDelta1 wL1 wC wR1 f1 subL1 p + ffDelta2 wC wL2 wR2 f1 f2 subL1 subL2 p := by
    unfold ffDeltaTot ffDelta1 ffDelta2
    simp only [Int.ofNat_eq_natCast, Int.natCast_add]
    simp +arith
  refine ⟨hd1, hd2, hsum, fun hbal => ?_⟩
  have htot0 : ffDeltaTot wL1 wR1 wL2 wR2 f1 f2 subL1 subL2 p = 0 := by
    unfold ffDeltaTot
    rw [hbal]
    exact Int.sub_self _
  have hsum0 : ffDelta1 wL1 wC wR1 f1 subL1 p + ffDelta2 wC wL2 wR2 f1 f2 subL1 subL2 p = 0 :=
    hsum.symm.trans htot0
  have hle1 : ffDelta1 wL1 wC wR1 f1 subL1 p ≤ 0 := by
    have h := Int.add_le_add_left hd2 (ffDelta1 wL1 wC wR1 f1 subL1 p)
    rw [Int.add_zero, hsum0] at h
    exact h
  have hle2 : ffDelta2 wC wL2 wR2 f1 f2 subL1 subL2 p ≤ 0 := by
    have h := Int.add_le_add_right hd1 (ffDelta2 wC wL2 wR2 f1 f2 subL1 subL2 p)
    rw [Int.zero_add, hsum0] at h
    exact h
  exact ⟨Int.le_antisymm hle1 hd1, Int.le_antisymm hle2 hd2⟩

/-! ### Physical functionals `ffQ1`, `ffQ2`, `ffQTot` and stage splitting -/

private def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, g => sumFinInt n (fun i => g i.castSucc) + g (Fin.last n)

/-- Non-empty physical subset coefficient functional on `Fin N → Bool` induced by a weighted wire
    family `(w : Fin M → Nat, sub : Fin M → (Fin (N + 1) → Bool))` with `0`-fixed purifier
    `Fin.last N`; vanishes identically on `∅ = (fun _ => false)`. -/
def wirePhysCoeff {N M : Nat}
    (w : Fin M → Nat) (sub : Fin M → (Fin (N + 1) → Bool))
    (A : Fin N → Bool) : Int :=
  if subsetEqBool A (fun _ => false) then 0
  else Int.ofNat (sumFin M (fun i => if subsetEqBool (initBoolVec (sub i)) A then w i else 0))

/-- Stage-1 physical subset functional `Q_1 = LHS_1 - (State + RHS_1)` on `Fin N → Bool`. -/
def ffQ1 {N L1 K R1 : Nat}
    (wL1 : Fin L1 → Nat) (wC : Fin K → Nat) (wR1 : Fin R1 → Nat)
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool))
    (subL1 : Fin L1 → (Fin (N + 1) → Bool))
    (A : Fin N → Bool) : Int :=
  wirePhysCoeff wL1 subL1 A -
    (wirePhysCoeff wC (ffSubC f1 subL1) A + wirePhysCoeff wR1 (ffSubR1 f1 subL1) A)

/-- Stage-2 physical subset functional `Q_2 = (State + LHS_2) - RHS_2` on `Fin N → Bool`. -/
def ffQ2 {N L1 K R1 L2 R2 : Nat}
    (wC : Fin K → Nat) (wL2 : Fin L2 → Nat) (wR2 : Fin R2 → Nat)
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool))
    (f2 : (Fin K → Bool) → (Fin L2 → Bool) → (Fin R2 → Bool))
    (subL1 : Fin L1 → (Fin (N + 1) → Bool))
    (subL2 : Fin L2 → (Fin (N + 1) → Bool))
    (A : Fin N → Bool) : Int :=
  (wirePhysCoeff wC (ffSubC f1 subL1) A + wirePhysCoeff wL2 subL2 A) -
    wirePhysCoeff wR2 (ffSubR2 f1 f2 subL1 subL2) A

/-- Composed physical subset-entropy functional `Q_tot = (LHS_1 + LHS_2) - (RHS_1 + RHS_2)` on `Fin N → Bool`. -/
def ffQTot {N L1 K R1 L2 R2 : Nat}
    (wL1 : Fin L1 → Nat) (wR1 : Fin R1 → Nat)
    (wL2 : Fin L2 → Nat) (wR2 : Fin R2 → Nat)
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool))
    (f2 : (Fin K → Bool) → (Fin L2 → Bool) → (Fin R2 → Bool))
    (subL1 : Fin L1 → (Fin (N + 1) → Bool))
    (subL2 : Fin L2 → (Fin (N + 1) → Bool))
    (A : Fin N → Bool) : Int :=
  (wirePhysCoeff wL1 subL1 A + wirePhysCoeff wL2 subL2 A) -
    (wirePhysCoeff wR1 (ffSubR1 f1 subL1) A + wirePhysCoeff wR2 (ffSubR2 f1 f2 subL1 subL2) A)

/-- Physical party balance functional `I_1(p) = ∑_{A : p ∈ A} Q(A)` for `p : Fin N` (`0` iff `Q` is balanced on `p`). -/
def physPartyBalance {N : Nat} (Q : (Fin N → Bool) → Int) (p : Fin N) : Int :=
  evalPhys Q (fun X => if X p.castSucc then 1 else 0)

/-- Bundles the identity `ffQTot = ffQ1 + ffQ2`, min-cut validity of both stages, and party-balance splitting. -/
def FeedForwardSplit
    {N L1 K R1 L2 R2 : Nat}
    (wL1 : Fin L1 → Nat) (wC : Fin K → Nat) (wR1 : Fin R1 → Nat)
    (wL2 : Fin L2 → Nat) (wR2 : Fin R2 → Nat)
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool))
    (f2 : (Fin K → Bool) → (Fin L2 → Bool) → (Fin R2 → Bool))
    (subL1 : Fin L1 → (Fin (N + 1) → Bool))
    (subL2 : Fin L2 → (Fin (N + 1) → Bool)) : Prop :=
  (∀ A : Fin N → Bool,
    ffQTot wL1 wR1 wL2 wR2 f1 f2 subL1 subL2 A =
      ffQ1 wL1 wC wR1 f1 subL1 A + ffQ2 wC wL2 wR2 f1 f2 subL1 subL2 A) ∧
  (ffQ1 wL1 wC wR1 f1 subL1 (fun _ => false) = 0 ∧
   ffQ2 wC wL2 wR2 f1 f2 subL1 subL2 (fun _ => false) = 0 ∧
   ffQTot wL1 wR1 wL2 wR2 f1 f2 subL1 subL2 (fun _ => false) = 0) ∧
  (∀ {V : Nat} (edges : List (Fin V × Fin V × Nat))
    (bdyRegion : Fin V → Option (Fin (N + 1))),
    0 ≤ evalPhys (ffQ1 wL1 wC wR1 f1 subL1)
          (fun X => Int.ofNat (minCutEntropy edges bdyRegion X))) ∧
  (∀ {V : Nat} (edges : List (Fin V × Fin V × Nat))
    (bdyRegion : Fin V → Option (Fin (N + 1))),
    0 ≤ evalPhys (ffQ2 wC wL2 wR2 f1 f2 subL1 subL2)
          (fun X => Int.ofNat (minCutEntropy edges bdyRegion X))) ∧
  (∀ {W : Type} [OrderedWeightMonoid W] {V : Nat}
    (edges : List (Fin V × Fin V × W)),
    (∀ e ∈ edges, (0 : W) ≤ e.2.2) →
    ∀ (bdyRegion : Fin V → Option (Fin (N + 1))),
      sumFinW K (fun k => nsmulW (wC k) (minCutEntropy edges bdyRegion (ffSubC f1 subL1 k))) +
        sumFinW R1 (fun j => nsmulW (wR1 j) (minCutEntropy edges bdyRegion (ffSubR1 f1 subL1 j))) ≤
      sumFinW L1 (fun i => nsmulW (wL1 i) (minCutEntropy edges bdyRegion (subL1 i)))) ∧
  (∀ {W : Type} [OrderedWeightMonoid W] {V : Nat}
    (edges : List (Fin V × Fin V × W)),
    (∀ e ∈ edges, (0 : W) ≤ e.2.2) →
    ∀ (bdyRegion : Fin V → Option (Fin (N + 1))),
      sumFinW R2 (fun j => nsmulW (wR2 j) (minCutEntropy edges bdyRegion (ffSubR2 f1 f2 subL1 subL2 j))) ≤
      sumFinW K (fun k => nsmulW (wC k) (minCutEntropy edges bdyRegion (ffSubC f1 subL1 k))) +
        sumFinW L2 (fun i => nsmulW (wL2 i) (minCutEntropy edges bdyRegion (subL2 i)))) ∧
  ((∀ p : Fin N, physPartyBalance (ffQTot wL1 wR1 wL2 wR2 f1 f2 subL1 subL2) p = 0) →
   (∀ p : Fin N,
     physPartyBalance (ffQ1 wL1 wC wR1 f1 subL1) p = 0 ∧
     physPartyBalance (ffQ2 wC wL2 wR2 f1 f2 subL1 subL2) p = 0))

private def appendFin {α : Type} {A B : Nat} (u : Fin A → α) (v : Fin B → α) (idx : Fin (A + B)) : α :=
  if h : idx.val < A then u ⟨idx.val, h⟩
  else v ⟨idx.val - A, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) idx.isLt⟩

/-- Every zero-fixing two-stage weighted contraction composition splits into two valid min-cut inequalities that inherit balance. -/
theorem l1_composition_splits
    {N L1 K R1 L2 R2 : Nat}
    (wL1 : Fin L1 → Nat) (wC : Fin K → Nat) (wR1 : Fin R1 → Nat)
    (wL2 : Fin L2 → Nat) (wR2 : Fin R2 → Nat)
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool))
    (f2 : (Fin K → Bool) → (Fin L2 → Bool) → (Fin R2 → Bool))
    (hz1 : ZeroFixingStage1 f1)
    (hc1 : ContractiveStage1 wL1 wC wR1 f1)
    (hz2 : ZeroFixingStage2 f2)
    (hc2 : ContractiveStage2 wC wL2 wR2 f2)
    (subL1 : Fin L1 → (Fin (N + 1) → Bool))
    (subL2 : Fin L2 → (Fin (N + 1) → Bool))
    (hpur1 : ∀ i : Fin L1, subL1 i (Fin.last N) = false)
    (hpur2 : ∀ i : Fin L2, subL2 i (Fin.last N) = false) :
    FeedForwardSplit wL1 wC wR1 wL2 wR2 f1 f2 subL1 subL2 := by
  have appendFin_castAdd : ∀ {α : Type} {A B : Nat} (u : Fin A → α) (v : Fin B → α) (i : Fin A),
      appendFin u v (Fin.castAdd B i) = u i := by
    intro _ _ _ u v i; unfold appendFin; simp [Fin.castAdd, i.isLt]
  have appendFin_natAdd : ∀ {α : Type} {A B : Nat} (u : Fin A → α) (v : Fin B → α) (j : Fin B),
      appendFin u v (Fin.natAdd A j) = v j := by
    intro _ A _ u v j; unfold appendFin
    split
    · next h =>
      exfalso
      exact Nat.not_lt.mpr (Nat.le_add_right A j.val) h
    · congr 1; apply Fin.ext; simp [Fin.natAdd]
  have sumFin_finAdd_eq : ∀ {A B : Nat} (g : Fin (A + B) → Nat),
      sumFin (A + B) g =
        sumFin A (fun i => g (Fin.castAdd B i)) +
        sumFin B (fun j => g (Fin.natAdd A j)) := by
    intro A B; induction B with
    | zero =>
      intro g
      change sumFin A g = sumFin A (fun i => g (Fin.castAdd 0 i)) + 0
      rw [Nat.add_zero]; apply sumFin_congr; intro i; rfl
    | succ b ih =>
      intro g
      change sumFin (A + b) (fun x => g x.castSucc) + g (Fin.last (A + b)) =
        sumFin A (fun i => g (Fin.castAdd (b + 1) i)) +
          (sumFin b (fun j => g (Fin.natAdd A j.castSucc)) + g (Fin.natAdd A (Fin.last b)))
      have h1 := ih (fun x => g x.castSucc)
      have hA : sumFin A (fun i => g (Fin.castAdd b i).castSucc) =
                sumFin A (fun i => g (Fin.castAdd (b + 1) i)) := by
        apply sumFin_congr; intro i; rfl
      have hB : sumFin b (fun j => g (Fin.natAdd A j).castSucc) =
                sumFin b (fun j => g (Fin.natAdd A j.castSucc)) := by
        apply sumFin_congr; intro j; congr 1
      have hL : g (Fin.last (A + b)) = g (Fin.natAdd A (Fin.last b)) := by congr 1
      rw [h1, hA, hB, hL, Nat.add_assoc]
  have sumFinW_finAdd_eq : ∀ {W : Type} [OrderedWeightMonoid W] {A B : Nat} (g : Fin (A + B) → W),
      sumFinW (A + B) g =
        sumFinW A (fun i => g (Fin.castAdd B i)) +
        sumFinW B (fun j => g (Fin.natAdd A j)) := by
    intro W _ A B; induction B with
    | zero =>
      intro g
      change sumFinW A g = sumFinW A (fun i => g (Fin.castAdd 0 i)) + 0
      rw [owm_add_zero]; apply sumFinW_congr; intro i; rfl
    | succ b ih =>
      intro g
      change sumFinW (A + b) (fun x => g x.castSucc) + g (Fin.last (A + b)) =
        sumFinW A (fun i => g (Fin.castAdd (b + 1) i)) +
          (sumFinW b (fun j => g (Fin.natAdd A j.castSucc)) + g (Fin.natAdd A (Fin.last b)))
      have h1 := ih (fun x => g x.castSucc)
      have hA : sumFinW A (fun i => g (Fin.castAdd b i).castSucc) =
                sumFinW A (fun i => g (Fin.castAdd (b + 1) i)) := by
        apply sumFinW_congr; intro i; rfl
      have hB : sumFinW b (fun j => g (Fin.natAdd A j).castSucc) =
                sumFinW b (fun j => g (Fin.natAdd A j.castSucc)) := by
        apply sumFinW_congr; intro j; congr 1
      have hL : g (Fin.last (A + b)) = g (Fin.natAdd A (Fin.last b)) := by congr 1
      rw [h1, hA, hB, hL, owm_add_assoc]
  have boolVecDist_appendFin : ∀ {A B : Nat} (wA : Fin A → Nat) (wB : Fin B → Nat)
      (u1 u2 : Fin A → Bool) (v1 v2 : Fin B → Bool),
      boolVecDist (appendFin wA wB) (appendFin u1 v1) (appendFin u2 v2) =
        boolVecDist wA u1 u2 + boolVecDist wB v1 v2 := by
    intro A B wA wB u1 u2 v1 v2
    unfold boolVecDist
    rw [sumFin_finAdd_eq]
    congr 1
    · apply sumFin_congr; intro i; simp [appendFin_castAdd]
    · apply sumFin_congr; intro j; simp [appendFin_natAdd]
  have sumFinInt_ofNat : ∀ (n : Nat) (g : Fin n → Nat),
      sumFinInt n (fun i => Int.ofNat (g i)) = Int.ofNat (sumFin n g) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro g
      simp only [sumFinInt, sumFin]
      rw [ih (fun i => g i.castSucc)]
      simp [Int.ofNat_eq_natCast, Int.natCast_add]
  have wirePhysCoeff_empty : ∀ {M : Nat} (w : Fin M → Nat) (sub : Fin M → (Fin (N + 1) → Bool)),
      wirePhysCoeff w sub (fun _ => false) = 0 := by
    intro M w sub
    unfold wirePhysCoeff
    rw [(subsetEqBool_eq_true_iff (fun _ : Fin N => false) (fun _ => false)).mpr rfl]
    rfl
  have evalPhys_wirePhysCoeff_int : ∀ {M : Nat} (w : Fin M → Nat)
      (sub : Fin M → (Fin (N + 1) → Bool)),
      (∀ i : Fin M, sub i (Fin.last N) = false) →
      ∀ (S : (Fin (N + 1) → Bool) → Int), S (fun _ => false) = 0 →
        evalPhys (wirePhysCoeff w sub) S =
          sumFinInt M (fun i => Int.ofNat (w i) * S (sub i)) := by
    have hext0 : extendPhys (fun _ : Fin N => false) = (fun _ => false) := by
      funext p; unfold extendPhys consBoolVec; refine Fin.lastCases ?_ ?_ p <;> simp
    have hext_init : ∀ {X : Fin (N + 1) → Bool}, X (Fin.last N) = false →
        extendPhys (initBoolVec X) = X := by
      intro X hlast; funext p; unfold extendPhys consBoolVec initBoolVec
      refine Fin.lastCases ?_ ?_ p
      · simp [hlast]
      · intro i; simp
    intro M w sub hpur S hS0
    have hdrop_empty :
        evalPhys (wirePhysCoeff w sub) S =
          sumBoolVec N (fun A =>
            Int.ofNat (sumFin M (fun i => if subsetEqBool (initBoolVec (sub i)) A then w i else 0)) *
            S (extendPhys A)) := by
      unfold evalPhys wirePhysCoeff
      apply sumBoolVec_congr; intro A
      cases hA : subsetEqBool A (fun _ => false)
      · rfl
      · have hA0 : A = (fun _ => false) := (subsetEqBool_eq_true_iff _ _).mp hA
        rw [hA0, hext0, hS0]
        simp
    have hsum : ∀ (m : Nat) (wm : Fin m → Nat) (subm : Fin m → (Fin (N + 1) → Bool)),
        (∀ i : Fin m, subm i (Fin.last N) = false) →
        sumBoolVec N (fun A =>
          Int.ofNat (sumFin m (fun i => if subsetEqBool (initBoolVec (subm i)) A then wm i else 0)) *
          S (extendPhys A)) =
        sumFinInt m (fun i => Int.ofNat (wm i) * S (subm i)) := by
      intro m; induction m with
      | zero =>
        intro _ _ _
        have hz : ∀ n : Nat, sumBoolVec n (fun _ => (0 : Int)) = 0 := by
          intro n; induction n with | zero => rfl | succ k ihk => simp [sumBoolVec, ihk]
        simp only [sumFin, sumFinInt]
        rw [sumBoolVec_congr (g := fun _ => 0) (fun _ => by simp)]
        exact hz N
      | succ m ih =>
        intro wm subm hpurm
        simp only [sumFin, sumFinInt]
        have hsplit :
            sumBoolVec N (fun A =>
              Int.ofNat (sumFin m (fun i => if subsetEqBool (initBoolVec (subm i.castSucc)) A then wm i.castSucc else 0) +
                         (if subsetEqBool (initBoolVec (subm (Fin.last m))) A then wm (Fin.last m) else 0)) *
              S (extendPhys A)) =
            sumBoolVec N (fun A =>
              Int.ofNat (sumFin m (fun i => if subsetEqBool (initBoolVec (subm i.castSucc)) A then wm i.castSucc else 0)) *
              S (extendPhys A)) +
            sumBoolVec N (fun A =>
              if subsetEqBool (initBoolVec (subm (Fin.last m))) A then
                Int.ofNat (wm (Fin.last m)) * S (extendPhys A)
              else 0) := by
          rw [← sumBoolVec_add]
          apply sumBoolVec_congr; intro A
          cases subsetEqBool (initBoolVec (subm (Fin.last m))) A <;>
            simp [Int.ofNat_eq_natCast, Int.natCast_add, Int.add_mul]
        rw [hsplit,
            ih (fun i => wm i.castSucc) (fun i => subm i.castSucc) (fun i => hpurm i.castSucc),
            sumBoolVec_ite_eq (initBoolVec (subm (Fin.last m))),
            hext_init (hpurm (Fin.last m))]
    rw [hdrop_empty]
    exact hsum M w sub hpur
  have evalPhys_add_left : ∀ (D1 D2 : (Fin N → Bool) → Int) (S : (Fin (N + 1) → Bool) → Int),
      evalPhys (fun A => D1 A + D2 A) S = evalPhys D1 S + evalPhys D2 S := by
    intro D1 D2 S; unfold evalPhys; rw [← sumBoolVec_add]
    apply sumBoolVec_congr; intro A; exact Int.add_mul (D1 A) (D2 A) (S (extendPhys A))
  have evalPhys_sub_left : ∀ (D1 D2 : (Fin N → Bool) → Int) (S : (Fin (N + 1) → Bool) → Int),
      evalPhys (fun A => D1 A - D2 A) S = evalPhys D1 S - evalPhys D2 S := by
    intro D1 D2 S; unfold evalPhys; rw [← sumBoolVec_sub]
    apply sumBoolVec_congr; intro A; exact Int.sub_mul (D1 A) (D2 A) (S (extendPhys A))
  have sumFinInt_ind_eq_boolVecDist : ∀ {M : Nat} (w : Fin M → Nat) (v : Fin M → Bool),
      sumFinInt M (fun i => Int.ofNat (w i) * (if v i then (1 : Int) else 0)) =
        Int.ofNat (boolVecDist w v (fun _ => false)) := by
    intro M w v; unfold boolVecDist; rw [← sumFinInt_ofNat]
    induction M with
    | zero => rfl
    | succ m ih =>
      simp only [sumFinInt]
      rw [ih (fun i => w i.castSucc) (fun i => v i.castSucc)]
      cases v (Fin.last m) <;> simp
  have hpurC : ∀ k : Fin K, ffSubC f1 subL1 k (Fin.last N) = false := by
    intro k; unfold ffSubC
    have h0 : (fun i => subL1 i (Fin.last N)) = (fun _ => false) := funext hpur1
    rw [h0, hz1]
  have hpurR1 : ∀ j : Fin R1, ffSubR1 f1 subL1 j (Fin.last N) = false := by
    intro j; unfold ffSubR1
    have h0 : (fun i => subL1 i (Fin.last N)) = (fun _ => false) := funext hpur1
    rw [h0, hz1]
  have hpurR2 : ∀ j : Fin R2, ffSubR2 f1 f2 subL1 subL2 j (Fin.last N) = false := by
    intro j; unfold ffSubR2
    have hC0 : (fun k => ffSubC f1 subL1 k (Fin.last N)) = (fun _ => false) := funext hpurC
    have hL0 : (fun i => subL2 i (Fin.last N)) = (fun _ => false) := funext hpur2
    rw [hC0, hL0, hz2]
  have hStage1W :
      ∀ {W : Type} [OrderedWeightMonoid W] {V : Nat}
        (edges : List (Fin V × Fin V × W)),
        (∀ e ∈ edges, (0 : W) ≤ e.2.2) →
        ∀ (bdyRegion : Fin V → Option (Fin (N + 1))),
          sumFinW K (fun k => nsmulW (wC k) (minCutEntropy edges bdyRegion (ffSubC f1 subL1 k))) +
            sumFinW R1 (fun j => nsmulW (wR1 j) (minCutEntropy edges bdyRegion (ffSubR1 f1 subL1 j))) ≤
          sumFinW L1 (fun i => nsmulW (wL1 i) (minCutEntropy edges bdyRegion (subL1 i))) := by
    intro W _ V edges hw bdyRegion
    let F1 : (Fin L1 → Bool) → (Fin (K + R1) → Bool) :=
      fun x => appendFin (f1 x).1 (f1 x).2
    have hF1_contr : ∀ x y : Fin L1 → Bool,
        boolVecDist (appendFin wC wR1) (F1 x) (F1 y) ≤ boolVecDist wL1 x y := by
      intro x y; dsimp only [F1]; rw [boolVecDist_appendFin]; exact hc1 x y
    have hF1_bdy : ∀ p : Fin (N + 1),
        F1 (fun i => subL1 i p) = (fun idx => appendFin (ffSubC f1 subL1) (ffSubR1 f1 subL1) idx p) := by
      intro p; funext idx; dsimp only [F1]
      by_cases hlt : idx.val < K
      · simp [appendFin, hlt, ffSubC]
      · simp [appendFin, hlt, ffSubR1]
    have hmain := two_sided_weighted_contraction_minCutEntropy_W
      wL1 (appendFin wC wR1) F1 hF1_contr subL1 (appendFin (ffSubC f1 subL1) (ffSubR1 f1 subL1))
      hF1_bdy edges hw bdyRegion
    rw [sumFinW_finAdd_eq] at hmain
    have hK : sumFinW K (fun k => nsmulW (appendFin wC wR1 (Fin.castAdd R1 k))
          (minCutEntropy edges bdyRegion (appendFin (ffSubC f1 subL1) (ffSubR1 f1 subL1) (Fin.castAdd R1 k)))) =
        sumFinW K (fun k => nsmulW (wC k) (minCutEntropy edges bdyRegion (ffSubC f1 subL1 k))) := by
      apply sumFinW_congr; intro k; simp [appendFin_castAdd]
    have hR : sumFinW R1 (fun j => nsmulW (appendFin wC wR1 (Fin.natAdd K j))
          (minCutEntropy edges bdyRegion (appendFin (ffSubC f1 subL1) (ffSubR1 f1 subL1) (Fin.natAdd K j)))) =
        sumFinW R1 (fun j => nsmulW (wR1 j) (minCutEntropy edges bdyRegion (ffSubR1 f1 subL1 j))) := by
      apply sumFinW_congr; intro j; simp [appendFin_natAdd]
    rwa [hK, hR] at hmain
  have hStage2W :
      ∀ {W : Type} [OrderedWeightMonoid W] {V : Nat}
        (edges : List (Fin V × Fin V × W)),
        (∀ e ∈ edges, (0 : W) ≤ e.2.2) →
        ∀ (bdyRegion : Fin V → Option (Fin (N + 1))),
          sumFinW R2 (fun j => nsmulW (wR2 j) (minCutEntropy edges bdyRegion (ffSubR2 f1 f2 subL1 subL2 j))) ≤
          sumFinW K (fun k => nsmulW (wC k) (minCutEntropy edges bdyRegion (ffSubC f1 subL1 k))) +
            sumFinW L2 (fun i => nsmulW (wL2 i) (minCutEntropy edges bdyRegion (subL2 i))) := by
    intro W _ V edges hw bdyRegion
    let F2 : (Fin (K + L2) → Bool) → (Fin R2 → Bool) :=
      fun z => f2 (fun k => z (Fin.castAdd L2 k)) (fun i => z (Fin.natAdd K i))
    have hsplit_in : ∀ z : Fin (K + L2) → Bool,
        z = appendFin (fun k => z (Fin.castAdd L2 k)) (fun i => z (Fin.natAdd K i)) := by
      intro z; funext idx; unfold appendFin
      by_cases hlt : idx.val < K
      · simp [hlt, Fin.castAdd]
      · simp only [hlt, ↓reduceDIte]
        congr 1; apply Fin.ext; simp [Fin.natAdd, Nat.add_sub_of_le (Nat.le_of_not_lt hlt)]
    have hF2_contr : ∀ z1 z2 : Fin (K + L2) → Bool,
        boolVecDist wR2 (F2 z1) (F2 z2) ≤ boolVecDist (appendFin wC wL2) z1 z2 := by
      intro z1 z2
      have h := hc2 (fun k => z1 (Fin.castAdd L2 k)) (fun k => z2 (Fin.castAdd L2 k))
                    (fun i => z1 (Fin.natAdd K i)) (fun i => z2 (Fin.natAdd K i))
      have hd : boolVecDist (appendFin wC wL2) z1 z2 =
          boolVecDist wC (fun k => z1 (Fin.castAdd L2 k)) (fun k => z2 (Fin.castAdd L2 k)) +
          boolVecDist wL2 (fun i => z1 (Fin.natAdd K i)) (fun i => z2 (Fin.natAdd K i)) := by
        conv => lhs; rw [hsplit_in z1, hsplit_in z2]
        exact boolVecDist_appendFin wC wL2 _ _ _ _
      rw [hd]; exact h
    have hF2_bdy : ∀ p : Fin (N + 1),
        F2 (fun idx => appendFin (ffSubC f1 subL1) subL2 idx p) =
          (fun j => ffSubR2 f1 f2 subL1 subL2 j p) := by
      intro p; funext j; dsimp only [F2, ffSubR2]
      have hC_p : (fun k => appendFin (ffSubC f1 subL1) subL2 (Fin.castAdd L2 k) p) =
          (fun k => ffSubC f1 subL1 k p) := by funext k; rw [appendFin_castAdd]
      have hL_p : (fun i => appendFin (ffSubC f1 subL1) subL2 (Fin.natAdd K i) p) =
          (fun i => subL2 i p) := by funext i; rw [appendFin_natAdd]
      rw [hC_p, hL_p]
    have hmain := two_sided_weighted_contraction_minCutEntropy_W
      (appendFin wC wL2) wR2 F2 hF2_contr (appendFin (ffSubC f1 subL1) subL2)
      (ffSubR2 f1 f2 subL1 subL2) hF2_bdy edges hw bdyRegion
    rw [sumFinW_finAdd_eq] at hmain
    have hK : sumFinW K (fun k => nsmulW (appendFin wC wL2 (Fin.castAdd L2 k))
          (minCutEntropy edges bdyRegion (appendFin (ffSubC f1 subL1) subL2 (Fin.castAdd L2 k)))) =
        sumFinW K (fun k => nsmulW (wC k) (minCutEntropy edges bdyRegion (ffSubC f1 subL1 k))) := by
      apply sumFinW_congr; intro k; simp [appendFin_castAdd]
    have hL : sumFinW L2 (fun i => nsmulW (appendFin wC wL2 (Fin.natAdd K i))
          (minCutEntropy edges bdyRegion (appendFin (ffSubC f1 subL1) subL2 (Fin.natAdd K i)))) =
        sumFinW L2 (fun i => nsmulW (wL2 i) (minCutEntropy edges bdyRegion (subL2 i))) := by
      apply sumFinW_congr; intro i; simp [appendFin_natAdd]
    rwa [hK, hL] at hmain
  have hsumW_nat : ∀ {M : Nat} (wt : Fin M → Nat) (f : Fin M → Nat),
      sumFinW M (fun i => nsmulW (wt i) (f i)) = sumFin M (fun i => wt i * f i) := by
    have hns_nat : ∀ a b : Nat, nsmulW a b = a * b := by
      intro a b; induction a with
      | zero => simp [nsmulW]
      | succ a iha => simp only [nsmulW, iha, Nat.succ_mul]
    intro M wt f; induction M with
    | zero => rfl
    | succ m ihm =>
      simp only [sumFinW, sumFin]
      rw [ihm (fun i => wt i.castSucc) (fun i => f i.castSucc), hns_nat]
  have hmul_sum : ∀ {M : Nat} (wt : Fin M → Nat) (f : Fin M → Nat),
      sumFinInt M (fun i => Int.ofNat (wt i) * Int.ofNat (f i)) =
        Int.ofNat (sumFin M (fun i => wt i * f i)) := by
    intro M wt f
    rw [← sumFinInt_ofNat]
    induction M with
    | zero => rfl
    | succ m ihm =>
      simp only [sumFinInt]
      rw [ihm (fun i => wt i.castSucc) (fun i => f i.castSucc)]
      simp [Int.ofNat_eq_natCast, Int.natCast_mul]
  refine ⟨?_, ?_, ?_, ?_, hStage1W, hStage2W, ?_⟩
  · intro A; unfold ffQTot ffQ1 ffQ2; simp +arith
  · unfold ffQ1 ffQ2 ffQTot; simp [wirePhysCoeff_empty]
  · intro V edges bdyRegion
    let S := minCutEntropy edges bdyRegion
    have hS0 : (Int.ofNat (S (fun _ => false))) = 0 := by
      have hz : S (fun _ => false) = 0 :=
        minCutEntropy_empty_eq_zero edges (fun _ _ => Nat.zero_le _) bdyRegion
      rw [hz]; rfl
    unfold ffQ1
    rw [evalPhys_sub_left, evalPhys_add_left,
        evalPhys_wirePhysCoeff_int wL1 subL1 hpur1 _ hS0,
        evalPhys_wirePhysCoeff_int wC (ffSubC f1 subL1) hpurC _ hS0,
        evalPhys_wirePhysCoeff_int wR1 (ffSubR1 f1 subL1) hpurR1 _ hS0,
        hmul_sum, hmul_sum, hmul_sum]
    have hineq := hStage1W edges (fun _ _ => Nat.zero_le _) bdyRegion
    rw [hsumW_nat, hsumW_nat, hsumW_nat] at hineq
    have hcast : Int.ofNat (sumFin K (fun i => wC i * S (ffSubC f1 subL1 i))) +
                 Int.ofNat (sumFin R1 (fun i => wR1 i * S (ffSubR1 f1 subL1 i))) =
                 Int.ofNat (sumFin K (fun i => wC i * S (ffSubC f1 subL1 i)) +
                            sumFin R1 (fun i => wR1 i * S (ffSubR1 f1 subL1 i))) := by
      simp [Int.ofNat_eq_natCast, Int.natCast_add]
    rw [hcast]
    exact Int.sub_nonneg_of_le (Int.ofNat_le.mpr hineq)
  · intro V edges bdyRegion
    let S := minCutEntropy edges bdyRegion
    have hS0 : (Int.ofNat (S (fun _ => false))) = 0 := by
      have hz : S (fun _ => false) = 0 :=
        minCutEntropy_empty_eq_zero edges (fun _ _ => Nat.zero_le _) bdyRegion
      rw [hz]; rfl
    unfold ffQ2
    rw [evalPhys_sub_left, evalPhys_add_left,
        evalPhys_wirePhysCoeff_int wC (ffSubC f1 subL1) hpurC _ hS0,
        evalPhys_wirePhysCoeff_int wL2 subL2 hpur2 _ hS0,
        evalPhys_wirePhysCoeff_int wR2 (ffSubR2 f1 f2 subL1 subL2) hpurR2 _ hS0,
        hmul_sum, hmul_sum, hmul_sum]
    have hineq := hStage2W edges (fun _ _ => Nat.zero_le _) bdyRegion
    rw [hsumW_nat, hsumW_nat, hsumW_nat] at hineq
    have hcast : Int.ofNat (sumFin K (fun i => wC i * S (ffSubC f1 subL1 i))) +
                 Int.ofNat (sumFin L2 (fun i => wL2 i * S (subL2 i))) =
                 Int.ofNat (sumFin K (fun i => wC i * S (ffSubC f1 subL1 i)) +
                            sumFin L2 (fun i => wL2 i * S (subL2 i))) := by
      simp [Int.ofNat_eq_natCast, Int.natCast_add]
    rw [hcast]
    exact Int.sub_nonneg_of_le (Int.ofNat_le.mpr hineq)
  · intro hbal p
    let Sp : (Fin (N + 1) → Bool) → Int := fun X => if X p.castSucc then 1 else 0
    have hSp0 : Sp (fun _ => false) = 0 := rfl
    have hQ1_p : physPartyBalance (ffQ1 wL1 wC wR1 f1 subL1) p =
        ffDelta1 wL1 wC wR1 f1 subL1 p.castSucc := by
      unfold physPartyBalance ffQ1 ffDelta1
      change evalPhys _ Sp = _
      rw [evalPhys_sub_left, evalPhys_add_left,
          evalPhys_wirePhysCoeff_int wL1 subL1 hpur1 Sp hSp0,
          evalPhys_wirePhysCoeff_int wC (ffSubC f1 subL1) hpurC Sp hSp0,
          evalPhys_wirePhysCoeff_int wR1 (ffSubR1 f1 subL1) hpurR1 Sp hSp0,
          sumFinInt_ind_eq_boolVecDist, sumFinInt_ind_eq_boolVecDist, sumFinInt_ind_eq_boolVecDist]
      simp [Int.ofNat_eq_natCast, Int.natCast_add]
    have hQ2_p : physPartyBalance (ffQ2 wC wL2 wR2 f1 f2 subL1 subL2) p =
        ffDelta2 wC wL2 wR2 f1 f2 subL1 subL2 p.castSucc := by
      unfold physPartyBalance ffQ2 ffDelta2
      change evalPhys _ Sp = _
      rw [evalPhys_sub_left, evalPhys_add_left,
          evalPhys_wirePhysCoeff_int wC (ffSubC f1 subL1) hpurC Sp hSp0,
          evalPhys_wirePhysCoeff_int wL2 subL2 hpur2 Sp hSp0,
          evalPhys_wirePhysCoeff_int wR2 (ffSubR2 f1 f2 subL1 subL2) hpurR2 Sp hSp0,
          sumFinInt_ind_eq_boolVecDist, sumFinInt_ind_eq_boolVecDist, sumFinInt_ind_eq_boolVecDist]
      simp [Int.ofNat_eq_natCast, Int.natCast_add]
    have hQT_p : physPartyBalance (ffQTot wL1 wR1 wL2 wR2 f1 f2 subL1 subL2) p =
        ffDeltaTot wL1 wR1 wL2 wR2 f1 f2 subL1 subL2 p.castSucc := by
      unfold physPartyBalance ffQTot ffDeltaTot
      change evalPhys _ Sp = _
      rw [evalPhys_sub_left, evalPhys_add_left, evalPhys_add_left,
          evalPhys_wirePhysCoeff_int wL1 subL1 hpur1 Sp hSp0,
          evalPhys_wirePhysCoeff_int wL2 subL2 hpur2 Sp hSp0,
          evalPhys_wirePhysCoeff_int wR1 (ffSubR1 f1 subL1) hpurR1 Sp hSp0,
          evalPhys_wirePhysCoeff_int wR2 (ffSubR2 f1 f2 subL1 subL2) hpurR2 Sp hSp0,
          sumFinInt_ind_eq_boolVecDist, sumFinInt_ind_eq_boolVecDist,
          sumFinInt_ind_eq_boolVecDist, sumFinInt_ind_eq_boolVecDist]
      simp [Int.ofNat_eq_natCast, Int.natCast_add]
    rcases l1_composition_balance_splits wL1 wC wR1 wL2 wR2 f1 f2
        hz1 hc1 hz2 hc2 subL1 subL2 p.castSucc with ⟨hd1_nn, hd2_nn, hd_sum, _⟩
    have htot0 : ffDeltaTot wL1 wR1 wL2 wR2 f1 f2 subL1 subL2 p.castSucc = 0 := by
      rw [← hQT_p]; exact hbal p
    have hsum0 : ffDelta1 wL1 wC wR1 f1 subL1 p.castSucc +
                 ffDelta2 wC wL2 wR2 f1 f2 subL1 subL2 p.castSucc = 0 :=
      hd_sum.symm.trans htot0
    have hle1 : ffDelta1 wL1 wC wR1 f1 subL1 p.castSucc ≤ 0 := by
      have h := Int.add_le_add_left hd2_nn (ffDelta1 wL1 wC wR1 f1 subL1 p.castSucc)
      rw [Int.add_zero, hsum0] at h; exact h
    have hle2 : ffDelta2 wC wL2 wR2 f1 f2 subL1 subL2 p.castSucc ≤ 0 := by
      have h := Int.add_le_add_right hd1_nn (ffDelta2 wC wL2 wR2 f1 f2 subL1 subL2 p.castSucc)
      rw [Int.zero_add, hsum0] at h; exact h
    rw [hQ1_p, hQ2_p]
    exact ⟨Int.le_antisymm hle1 hd1_nn, Int.le_antisymm hle2 hd2_nn⟩

/-- A zero-fixing two-stage transducer whose state metric embeds isometrically into a weighted Hamming space reduces to `FeedForwardSplit`. -/
theorem l1_transducer_splits
    {N L1 K R1 L2 R2 : Nat} {Q : Type}
    (M : PseudometricSpace Q) (q0 : Q)
    (wL1 : Fin L1 → Nat) (wC : Fin K → Nat) (wR1 : Fin R1 → Nat)
    (wL2 : Fin L2 → Nat) (wR2 : Fin R2 → Nat)
    (g1 : (Fin L1 → Bool) → Q × (Fin R1 → Bool))
    (g2 : Q → (Fin L2 → Bool) → (Fin R2 → Bool))
    (hg1_zero : g1 (fun _ => false) = (q0, fun _ => false))
    (hg1_valid : ValidMetricInit M wL1 wR1 g1)
    (hg2_zero : g2 q0 (fun _ => false) = (fun _ => false))
    (iota : Q → (Fin K → Bool))
    (hiota_zero : iota q0 = (fun _ => false))
    (hiota_iso : ∀ q1 q2 : Q, boolVecDist wC (iota q1) (iota q2) = M.phi q1 q2)
    (f2 : (Fin K → Bool) → (Fin L2 → Bool) → (Fin R2 → Bool))
    (hf2_ext : ∀ (q : Q) (x : Fin L2 → Bool), f2 (iota q) x = g2 q x)
    (hf2_contr : ContractiveStage2 wC wL2 wR2 f2)
    (subL1 : Fin L1 → (Fin (N + 1) → Bool))
    (subL2 : Fin L2 → (Fin (N + 1) → Bool))
    (hpur1 : ∀ i : Fin L1, subL1 i (Fin.last N) = false)
    (hpur2 : ∀ i : Fin L2, subL2 i (Fin.last N) = false) :
    (∀ (x1 : Fin L1 → Bool) (x2 : Fin L2 → Bool),
      ffCompose (fun x => (iota (g1 x).1, (g1 x).2)) f2 (x1, x2) =
        ((g1 x1).2, g2 (g1 x1).1 x2)) ∧
    FeedForwardSplit wL1 wC wR1 wL2 wR2
      (fun x => (iota (g1 x).1, (g1 x).2)) f2 subL1 subL2 := by
  let f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool) :=
    fun x => (iota (g1 x).1, (g1 x).2)
  have hz1 : ZeroFixingStage1 f1 := by
    unfold ZeroFixingStage1; dsimp only [f1]; rw [hg1_zero, hiota_zero]
  have hc1 : ContractiveStage1 wL1 wC wR1 f1 := by
    intro x y; dsimp only [f1]; rw [hiota_iso]; exact hg1_valid x y
  have hz2 : ZeroFixingStage2 f2 := by
    unfold ZeroFixingStage2; rw [← hiota_zero, hf2_ext, hg2_zero]
  refine ⟨fun x1 x2 => by unfold ffCompose; dsimp only; rw [hf2_ext],
          l1_composition_splits wL1 wC wR1 wL2 wR2 f1 f2
            hz1 hc1 hz2 hf2_contr subL1 subL2 hpur1 hpur2⟩

end HECK24

end

end Papers.hec_ladder_facets
