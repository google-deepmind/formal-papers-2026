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

public import Papers.hec_ladder_facets.MinCut1

/-!
# MinCut

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

universe u

/-! ## Multiplicity merging in `OrderedWeightMonoid W` -/

/-- Evaluate a list of weighted terms `[(c_1, X_1), ..., (c_r, X_r)]` on `S : α → W`. -/
def evalWeightedTerms {W : Type u} [Zero W] [Add W] {α : Type}
    (S : α → W) : List (Nat × α) → W
  | [] => 0
  | (c, x) :: rest => nsmulW c (S x) + evalWeightedTerms S rest

/-- Total natural-number multiplicity of `x : α` in `terms : List (Nat × α)` under boolean equality `eqB`. -/
def coeffOf {α : Type} (eqB : α → α → Bool) (terms : List (Nat × α)) (x : α) : Nat :=
  match terms with
  | [] => 0
  | (c, y) :: rest => (if eqB y x then c else 0) + coeffOf eqB rest x

/-- Auxiliary definition `removeKey` in `MinCut`. -/
def removeKey {α : Type} (eqB : α → α → Bool) (x : α) : List (Nat × α) → List (Nat × α)
  | [] => []
  | (c, y) :: rest => if eqB y x then removeKey eqB x rest else (c, y) :: removeKey eqB x rest

section EvalWeightedTermsLemmas
variable {W : Type u} [OrderedWeightMonoid W] {α : Type}

theorem evalWeightedTerms_append (S : α → W) (L1 L2 : List (Nat × α)) :
    evalWeightedTerms S (L1 ++ L2) = evalWeightedTerms S L1 + evalWeightedTerms S L2 := by
  induction L1 with
  | nil => simp [evalWeightedTerms, owm_zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨c, x⟩
    simp only [List.cons_append, evalWeightedTerms, ih, owm_add_assoc]

theorem coeffOf_append (eqB : α → α → Bool) (L1 L2 : List (Nat × α)) (x : α) :
    coeffOf eqB (L1 ++ L2) x = coeffOf eqB L1 x + coeffOf eqB L2 x := by
  induction L1 with
  | nil => simp [coeffOf]
  | cons hd tl ih =>
    rcases hd with ⟨c, y⟩
    simp only [List.cons_append, coeffOf, ih]
    omega

/-- Two weighted term lists with equal multiplicities for every key evaluate to the same element of `W`. -/
theorem evalWeightedTerms_eq_of_coeffOf_eq (eqB : α → α → Bool)
    (heqB : ∀ a b : α, eqB a b = true ↔ a = b)
    (S : α → W) :
    ∀ (L1 L2 : List (Nat × α)),
      (∀ z : α, coeffOf eqB L1 z = coeffOf eqB L2 z) →
      evalWeightedTerms S L1 = evalWeightedTerms S L2 := by
  have rem_len : ∀ (x : α) (L : List (Nat × α)), (removeKey eqB x L).length ≤ L.length := by
    intro x L; induction L with
    | nil => exact Nat.le_refl 0
    | cons hd tl ih => rcases hd with ⟨c, y⟩; simp only [removeKey]; split <;> simp <;> omega
  have coeff_rem : ∀ (x : α) (L : List (Nat × α)) (z : α),
      coeffOf eqB (removeKey eqB x L) z = if eqB x z then 0 else coeffOf eqB L z := by
    intro x L z; induction L with
    | nil => simp only [removeKey, coeffOf]; split <;> rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, y⟩; simp only [removeKey, coeffOf]
      by_cases hyx : eqB y x = true
      · simp only [hyx, ↓reduceIte, ih]
        have hyx_eq : y = x := (heqB y x).mp hyx; subst hyx_eq
        by_cases hyz : eqB y z = true
        · simp [hyz]
        · simp [Bool.eq_false_iff.mpr hyz]
      · have hyxf : eqB y x = false := Bool.eq_false_iff.mpr hyx
        simp only [hyxf, Bool.false_eq_true, ↓reduceIte, coeffOf, ih]
        by_cases hxz : eqB x z = true
        · have hxz_eq : x = z := (heqB x z).mp hxz; subst hxz_eq; simp [hxz, hyxf]
        · simp [Bool.eq_false_iff.mpr hxz]
  have eval_ext : ∀ (L : List (Nat × α)) (x : α),
      evalWeightedTerms S L =
        nsmulW (coeffOf eqB L x) (S x) + evalWeightedTerms S (removeKey eqB x L) := by
    intro L x; induction L with
    | nil => simp [evalWeightedTerms, coeffOf, removeKey, nsmulW, owm_zero_add]
    | cons hd tl ih =>
      rcases hd with ⟨c, y⟩; simp only [evalWeightedTerms, coeffOf, removeKey]
      by_cases hyx : eqB y x = true
      · have hyx_eq : y = x := (heqB y x).mp hyx; subst hyx_eq
        simp only [hyx, ↓reduceIte, ih, nsmulW_add, owm_add_assoc]
      · have hyxf : eqB y x = false := Bool.eq_false_iff.mpr hyx
        simp only [hyxf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, evalWeightedTerms, ih]
        exact owm_add_left_comm (nsmulW c (S y)) (nsmulW (coeffOf eqB tl x) (S x)) _
  have eval_zero : ∀ (L : List (Nat × α)), (∀ z : α, coeffOf eqB L z = 0) → evalWeightedTerms S L = 0 := by
    intro L h0; induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, y⟩
      have hy := h0 y
      have hyy : eqB y y = true := (heqB y y).mpr rfl
      simp only [coeffOf, hyy, ↓reduceIte] at hy
      have hc : c = 0 := by omega
      subst hc
      have htl : ∀ z : α, coeffOf eqB tl z = 0 := by
        intro z; have hz := h0 z; simp only [coeffOf] at hz; cases eqB y z <;> simpa using hz
      simp [evalWeightedTerms, nsmulW, owm_zero_add, ih htl]
  suffices hlen : ∀ (n : Nat) (L1 L2 : List (Nat × α)),
      L1.length ≤ n →
      (∀ z : α, coeffOf eqB L1 z = coeffOf eqB L2 z) →
      evalWeightedTerms S L1 = evalWeightedTerms S L2 by
    intro L1 L2 h; exact hlen L1.length L1 L2 (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro L1 L2 hlen hcoeff
    cases L1 with
    | nil =>
      symm; apply eval_zero L2
      intro z; simpa [coeffOf] using (hcoeff z).symm
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro L1 L2 hlen hcoeff
    cases L1 with
    | nil =>
      symm; apply eval_zero L2
      intro z; simpa [coeffOf] using (hcoeff z).symm
    | cons hd tl =>
      rcases hd with ⟨c, x⟩
      rw [eval_ext ((c, x) :: tl) x, eval_ext L2 x, hcoeff x]
      congr 1
      have hxx : eqB x x = true := (heqB x x).mpr rfl
      have hrem1 : removeKey eqB x ((c, x) :: tl) = removeKey eqB x tl := by simp [removeKey, hxx]
      rw [hrem1]
      have hlen' : (removeKey eqB x tl).length ≤ n := by
        have := rem_len x tl; simp at hlen; omega
      apply ih (removeKey eqB x tl) (removeKey eqB x L2) hlen'
      intro z
      rw [← hrem1, coeff_rem, coeff_rem, hcoeff z]

end EvalWeightedTermsLemmas

/-! ## Section 3: Closed-form region lists for `F_{6+k}` -/

/-- Decidable boolean equality on `(P)`-party subsets `Fin P → Bool`. -/
def subsetEqBool {P : Nat} (X Y : Fin P → Bool) : Bool :=
  allFin P (fun p => X p == Y p)


theorem subsetEqBool_eq_true_iff {P : Nat} (X Y : Fin P → Bool) :
    subsetEqBool X Y = true ↔ X = Y := by
  unfold subsetEqBool
  rw [allFin_eq_true_iff]
  constructor
  · intro h; funext p; exact eq_of_beq (h p)
  · intro h p; subst h; exact beq_self_eq_true (X p)


/-! ### Finite Indexed List Builders `listOfFin` and `listOfNat` -/

/-- Auxiliary definition `listOfFin` in `MinCut`. -/
def listOfFin {α : Type} : (n : Nat) → (Fin n → α) → List α
  | 0, _ => []
  | n + 1, f => listOfFin n (fun i => f i.castSucc) ++ [f (Fin.last n)]

/-- Auxiliary definition `listOfNat` in `MinCut`. -/
def listOfNat {α : Type} (n : Nat) (f : Nat → α) : List α :=
  listOfFin n (fun i => f i.val)

theorem listOfNat_zero {α : Type} (f : Nat → α) : listOfNat 0 f = [] := rfl

theorem listOfNat_succ {α : Type} (n : Nat) (f : Nat → α) :
    listOfNat (n + 1) f = listOfNat n f ++ [f n] := rfl


theorem listOfFin_congr {α : Type} (n : Nat) (f g : Fin n → α) (h : ∀ i, f i = g i) :
    listOfFin n f = listOfFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [listOfFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h (Fin.last n)]

theorem listOfNat_succ_head {α : Type} (n : Nat) (f : Nat → α) :
    listOfNat (n + 1) f = f 0 :: listOfNat n (fun i => f (i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [listOfNat_succ (n + 1) f, ih, listOfNat_succ n (fun i => f (i + 1))]
    rfl

theorem mem_listOfNat_iff {α : Type} {n : Nat} {f : Nat → α} {x : α} :
    x ∈ listOfNat n f ↔ ∃ i, i < n ∧ f i = x := by
  induction n with
  | zero =>
    simp only [listOfNat_zero, List.not_mem_nil, false_iff]
    rintro ⟨i, hi, _⟩; omega
  | succ n ih =>
    rw [listOfNat_succ, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases hlt : i < n
      · exact Or.inl ⟨i, hlt, rfl⟩
      · have heq : i = n := by omega
        subst heq
        exact Or.inr rfl


/-- Recursive predicate asserting all subset keys in `L : List (Nat × α)` are pairwise distinct. -/
def PairwiseDistinctKeys {α : Type} (L : List (Nat × α)) : Prop :=
  List.rec True (fun p tl ih => (∀ q ∈ tl, p.2 ≠ q.2) ∧ ih) L

/-- Pseudometric state space `(Q, phi)` with `Nat`-valued distance. -/
structure PseudometricSpace (Q : Type) where
  /-- Field `phi`. -/
  phi : Q → Q → Nat
  /-- Field `phi_self`. -/
  phi_self : ∀ q : Q, phi q q = 0
  /-- Field `phi_symm`. -/
  phi_symm : ∀ q1 q2 : Q, phi q1 q2 = phi q2 q1
  /-- Field `phi_triangle`. -/
  phi_triangle : ∀ q1 q2 q3 : Q, phi q1 q3 ≤ phi q1 q2 + phi q2 q3


/-- Weighted Hamming distance between boolean vectors `x y : Fin n → Bool` with weights `w : Fin n → Nat`. -/
def boolVecDist {n : Nat} (w : Fin n → Nat) (x y : Fin n → Bool) : Nat :=
  sumFin n (fun i => if x i != y i then w i else 0)

theorem boolVecDist_eq_weightedHamming {n : Nat} (w : Fin n → Nat) (x y : Fin n → Bool) :
    boolVecDist w x y = weightedHammingDistNat n w (encodeBits n x).val (encodeBits n y).val := by
  unfold boolVecDist weightedHammingDistNat
  apply sumFin_congr
  intro i
  rw [bitAt_encodeBits n x i, bitAt_encodeBits n y i]

theorem boolVecDist_eq_hammingDist_unit {n : Nat} (x y : Fin n → Bool) :
    boolVecDist (fun _ => 1) x y = hammingDistNat n (encodeBits n x).val (encodeBits n y).val := by
  unfold boolVecDist hammingDistNat
  apply sumFin_congr
  intro i
  rw [bitAt_encodeBits n x i, bitAt_encodeBits n y i]

/-- Initializer contraction condition: `phi_0(q1, q2) + d_R(y1, y2) ≤ d_L(x1, x2)`. -/
def ValidMetricInit {L0 R0 : Nat} {Q0 : Type}
    (M0 : PseudometricSpace Q0)
    (wL0 : Fin L0 → Nat) (wR0 : Fin R0 → Nat)
    (initFn : (Fin L0 → Bool) → Q0 × (Fin R0 → Bool)) : Prop :=
  ∀ x1 x2 : Fin L0 → Bool,
    M0.phi (initFn x1).1 (initFn x2).1 + boolVecDist wR0 (initFn x1).2 (initFn x2).2 ≤
      boolVecDist wL0 x1 x2

/-- Single heterogeneous step contraction condition from `(Q_in, M_in)` to `(Q_out, M_out)`:
    `phi_out(q1', q2') + d_R(y1, y2) ≤ phi_in(q1, q2) + d_L(u1, u2)`. -/
def ValidMetricStep {Ls Rs : Nat} {Qin Qout : Type}
    (Min : PseudometricSpace Qin) (Mout : PseudometricSpace Qout)
    (wLs : Fin Ls → Nat) (wRs : Fin Rs → Nat)
    (stepFn : Qin → (Fin Ls → Bool) → Qout × (Fin Rs → Bool)) : Prop :=
  ∀ (q1 q2 : Qin) (u1 u2 : Fin Ls → Bool),
    Mout.phi (stepFn q1 u1).1 (stepFn q2 u2).1 + boolVecDist wRs (stepFn q1 u1).2 (stepFn q2 u2).2 ≤
      Min.phi q1 q2 + boolVecDist wLs u1 u2

/-- Terminal cap contraction condition from `(Q_m, M_m)`:
    `d_R(y1, y2) ≤ phi_m(q1, q2) + d_L(z1, z2)`. -/
def ValidMetricCap {Lc Rc : Nat} {Qm : Type}
    (Mm : PseudometricSpace Qm)
    (wLc : Fin Lc → Nat) (wRc : Fin Rc → Nat)
    (capFn : Qm → (Fin Lc → Bool) → (Fin Rc → Bool)) : Prop :=
  ∀ (q1 q2 : Qm) (z1 z2 : Fin Lc → Bool),
    boolVecDist wRc (capFn q1 z1) (capFn q2 z2) ≤
      Mm.phi q1 q2 + boolVecDist wLc z1 z2

/-- Runs `m` heterogeneous steps over state spaces `Q t` with per-step widths `Ls t` and `Rs t`. -/
def runHeteroSteps (Q : Nat → Type) (Ls Rs : Nat → Nat)
    (stepFn : (t : Nat) → Q t → (Fin (Ls t) → Bool) → Q (t + 1) × (Fin (Rs t) → Bool)) :
    (m : Nat) → Q 0 → ((t : Fin m) → Fin (Ls t.val) → Bool) →
      Q m × ((t : Fin m) → Fin (Rs t.val) → Bool)
  | 0, q0, _ => (q0, fun t => Fin.elim0 t)
  | m + 1, q0, us =>
      let prev := runHeteroSteps Q Ls Rs stepFn m q0 (fun t => us t.castSucc)
      let cur := stepFn m prev.1 (us (Fin.last m))
      (cur.1, Fin.lastCases cur.2 (fun t => prev.2 t))

/-- Total step-chain weighted Hamming distance across `m` heterogeneous stages. -/
def heteroChainDist (m : Nat) (W_len : Nat → Nat)
    (wStep : (t : Nat) → Fin (W_len t) → Nat)
    (xs ys : (t : Fin m) → Fin (W_len t.val) → Bool) : Nat :=
  sumFin m (fun t => boolVecDist (wStep t.val) (xs t) (ys t))

/-- Running `m` contractive steps telescopes intermediate state distances `phi_1, ..., phi_{m-1}`. -/
theorem runSteps_telescopes
    (Q : Nat → Type) (M : (t : Nat) → PseudometricSpace (Q t))
    (Ls Rs : Nat → Nat)
    (wLs : (t : Nat) → Fin (Ls t) → Nat)
    (wRs : (t : Nat) → Fin (Rs t) → Nat)
    (stepFn : (t : Nat) → Q t → (Fin (Ls t) → Bool) → Q (t + 1) × (Fin (Rs t) → Bool))
    (m : Nat)
    (hsteps : ∀ t : Nat, t < m →
      ValidMetricStep (M t) (M (t + 1)) (wLs t) (wRs t) (stepFn t))
    (q1 q2 : Q 0)
    (us1 us2 : (t : Fin m) → Fin (Ls t.val) → Bool) :
    let r1 := runHeteroSteps Q Ls Rs stepFn m q1 us1
    let r2 := runHeteroSteps Q Ls Rs stepFn m q2 us2
    (M m).phi r1.1 r2.1 + heteroChainDist m Rs wRs r1.2 r2.2 ≤
      (M 0).phi q1 q2 + heteroChainDist m Ls wLs us1 us2 := by
  induction m with
  | zero =>
    simp [runHeteroSteps, heteroChainDist, sumFin]
  | succ m ih =>
    have hprev := ih (fun t ht => hsteps t (Nat.lt_succ_of_lt ht))
      (fun t => us1 t.castSucc) (fun t => us2 t.castSucc)
    dsimp only at hprev
    let p1 := runHeteroSteps Q Ls Rs stepFn m q1 (fun t => us1 t.castSucc)
    let p2 := runHeteroSteps Q Ls Rs stepFn m q2 (fun t => us2 t.castSucc)
    have hcur := hsteps m (Nat.lt_succ_self m) p1.1 p2.1 (us1 (Fin.last m)) (us2 (Fin.last m))
    simp only [runHeteroSteps, heteroChainDist, sumFin]
    have hcastR : sumFin m (fun i : Fin m =>
        boolVecDist (wRs i.castSucc.val)
          (Fin.lastCases (stepFn m p1.1 (us1 (Fin.last m))).2 (fun t => p1.2 t) i.castSucc)
          (Fin.lastCases (stepFn m p2.1 (us2 (Fin.last m))).2 (fun t => p2.2 t) i.castSucc)) =
      sumFin m (fun i : Fin m => boolVecDist (wRs i.val) (p1.2 i) (p2.2 i)) := by
      apply sumFin_congr
      intro i
      simp [Fin.lastCases_castSucc]
    have hlastR : boolVecDist (wRs (Fin.last m).val)
        (Fin.lastCases (stepFn m p1.1 (us1 (Fin.last m))).2 (fun t => p1.2 t) (Fin.last m))
        (Fin.lastCases (stepFn m p2.1 (us2 (Fin.last m))).2 (fun t => p2.2 t) (Fin.last m)) =
      boolVecDist (wRs m) (stepFn m p1.1 (us1 (Fin.last m))).2 (stepFn m p2.1 (us2 (Fin.last m))).2 := by
      rw [Fin.lastCases_last, Fin.lastCases_last]
      rfl
    rw [hcastR, hlastR]
    change (M (m + 1)).phi (stepFn m p1.1 (us1 (Fin.last m))).1 (stepFn m p2.1 (us2 (Fin.last m))).1 +
           (heteroChainDist m Rs wRs p1.2 p2.2 +
            boolVecDist (wRs m) (stepFn m p1.1 (us1 (Fin.last m))).2 (stepFn m p2.1 (us2 (Fin.last m))).2) ≤
           (M 0).phi q1 q2 +
           (heteroChainDist m Ls wLs (fun t => us1 t.castSucc) (fun t => us2 t.castSucc) +
            boolVecDist (wLs m) (us1 (Fin.last m)) (us2 (Fin.last m)))
    have h1 :
        (M (m + 1)).phi (stepFn m p1.1 (us1 (Fin.last m))).1 (stepFn m p2.1 (us2 (Fin.last m))).1 +
          (heteroChainDist m Rs wRs p1.2 p2.2 +
           boolVecDist (wRs m) (stepFn m p1.1 (us1 (Fin.last m))).2 (stepFn m p2.1 (us2 (Fin.last m))).2) =
        ((M (m + 1)).phi (stepFn m p1.1 (us1 (Fin.last m))).1 (stepFn m p2.1 (us2 (Fin.last m))).1 +
          boolVecDist (wRs m) (stepFn m p1.1 (us1 (Fin.last m))).2 (stepFn m p2.1 (us2 (Fin.last m))).2) +
          heteroChainDist m Rs wRs p1.2 p2.2 := by
      simp +arith
    rw [h1]
    have h2 := Nat.add_le_add_right hcur (heteroChainDist m Rs wRs p1.2 p2.2)
    have h3 : ((M m).phi p1.1 p2.1 + boolVecDist (wLs m) (us1 (Fin.last m)) (us2 (Fin.last m))) +
        heteroChainDist m Rs wRs p1.2 p2.2 =
      ((M m).phi p1.1 p2.1 + heteroChainDist m Rs wRs p1.2 p2.2) +
        boolVecDist (wLs m) (us1 (Fin.last m)) (us2 (Fin.last m)) := by
      simp +arith
    rw [h3] at h2
    have h4 := Nat.add_le_add_right hprev (boolVecDist (wLs m) (us1 (Fin.last m)) (us2 (Fin.last m)))
    have h5 : ((M 0).phi q1 q2 + heteroChainDist m Ls wLs (fun t => us1 t.castSucc) (fun t => us2 t.castSucc)) +
        boolVecDist (wLs m) (us1 (Fin.last m)) (us2 (Fin.last m)) =
      (M 0).phi q1 q2 +
        (heteroChainDist m Ls wLs (fun t => us1 t.castSucc) (fun t => us2 t.castSucc) +
         boolVecDist (wLs m) (us1 (Fin.last m)) (us2 (Fin.last m))) := by
      simp +arith
    rw [h5] at h4
    exact Nat.le_trans h2 h4

/-- Structured global input and output bundles for an `m`-stage heterogeneous Mealy transducer. -/
structure HeteroInput (L0 : Nat) (Ls : Nat → Nat) (Lc m : Nat) where
  /-- Field `xInit`. -/
  xInit : Fin L0 → Bool
  /-- Field `xStep`. -/
  xStep : (t : Fin m) → Fin (Ls t.val) → Bool
  /-- Field `xCap`. -/
  xCap  : Fin Lc → Bool

/-- Auxiliary definition `HeteroOutput` in `MinCut`. -/
structure HeteroOutput (R0 : Nat) (Rs : Nat → Nat) (Rc m : Nat) where
  /-- Field `yInit`. -/
  yInit : Fin R0 → Bool
  /-- Field `yStep`. -/
  yStep : (t : Fin m) → Fin (Rs t.val) → Bool
  /-- Field `yCap`. -/
  yCap  : Fin Rc → Bool

/-- Auxiliary definition `heteroInputDist` in `MinCut`. -/
def heteroInputDist {L0 Lc m : Nat} {Ls : Nat → Nat}
    (wL0 : Fin L0 → Nat) (wLs : (t : Nat) → Fin (Ls t) → Nat) (wLc : Fin Lc → Nat)
    (a b : HeteroInput L0 Ls Lc m) : Nat :=
  boolVecDist wL0 a.xInit b.xInit +
  heteroChainDist m Ls wLs a.xStep b.xStep +
  boolVecDist wLc a.xCap b.xCap

/-- Auxiliary definition `heteroOutputDist` in `MinCut`. -/
def heteroOutputDist {R0 Rc m : Nat} {Rs : Nat → Nat}
    (wR0 : Fin R0 → Nat) (wRs : (t : Nat) → Fin (Rs t) → Nat) (wRc : Fin Rc → Nat)
    (a b : HeteroOutput R0 Rs Rc m) : Nat :=
  boolVecDist wR0 a.yInit b.yInit +
  heteroChainDist m Rs wRs a.yStep b.yStep +
  boolVecDist wRc a.yCap b.yCap

/-- Flattened execution of an `m`-stage transducer (initializer, `m` steps, and cap). -/
def runHeteroTransducer {L0 R0 Lc Rc : Nat}
    (Q : Nat → Type) (Ls Rs : Nat → Nat)
    (initFn : (Fin L0 → Bool) → Q 0 × (Fin R0 → Bool))
    (stepFn : (t : Nat) → Q t → (Fin (Ls t) → Bool) → Q (t + 1) × (Fin (Rs t) → Bool))
    (capFn  : (m : Nat) → Q m → (Fin Lc → Bool) → (Fin Rc → Bool))
    (m : Nat) (inp : HeteroInput L0 Ls Lc m) : HeteroOutput R0 Rs Rc m :=
  let (q0, y0) := initFn inp.xInit
  let (qm, ys) := runHeteroSteps Q Ls Rs stepFn m q0 inp.xStep
  let yc := capFn m qm inp.xCap
  { yInit := y0, yStep := ys, yCap := yc }

/-- Composing contractive initializer, `m` step, and cap cells eliminates state distances and yields a contraction map. -/
theorem transducer_contraction
    {L0 R0 Lc Rc : Nat}
    (Q : Nat → Type) (M : (t : Nat) → PseudometricSpace (Q t))
    (Ls Rs : Nat → Nat)
    (wL0 : Fin L0 → Nat) (wR0 : Fin R0 → Nat)
    (wLs : (t : Nat) → Fin (Ls t) → Nat) (wRs : (t : Nat) → Fin (Rs t) → Nat)
    (wLc : Fin Lc → Nat) (wRc : Fin Rc → Nat)
    (initFn : (Fin L0 → Bool) → Q 0 × (Fin R0 → Bool))
    (stepFn : (t : Nat) → Q t → (Fin (Ls t) → Bool) → Q (t + 1) × (Fin (Rs t) → Bool))
    (capFn  : (m : Nat) → Q m → (Fin Lc → Bool) → (Fin Rc → Bool))
    (m : Nat)
    (hinit : ValidMetricInit (M 0) wL0 wR0 initFn)
    (hstep : ∀ t : Nat, t < m → ValidMetricStep (M t) (M (t + 1)) (wLs t) (wRs t) (stepFn t))
    (hcap  : ValidMetricCap (M m) wLc wRc (capFn m))
    (inp1 inp2 : HeteroInput L0 Ls Lc m) :
    heteroOutputDist wR0 wRs wRc
      (runHeteroTransducer Q Ls Rs initFn stepFn capFn m inp1)
      (runHeteroTransducer Q Ls Rs initFn stepFn capFn m inp2) ≤
    heteroInputDist wL0 wLs wLc inp1 inp2 := by
  unfold runHeteroTransducer heteroOutputDist heteroInputDist
  dsimp only
  let i1 := initFn inp1.xInit
  let i2 := initFn inp2.xInit
  let s1 := runHeteroSteps Q Ls Rs stepFn m i1.1 inp1.xStep
  let s2 := runHeteroSteps Q Ls Rs stepFn m i2.1 inp2.xStep
  have hi := hinit inp1.xInit inp2.xInit
  have hs := runSteps_telescopes Q M Ls Rs wLs wRs stepFn m hstep i1.1 i2.1 inp1.xStep inp2.xStep
  have hc := hcap s1.1 s2.1 inp1.xCap inp2.xCap
  dsimp only [i1, i2, s1, s2] at hi hs hc ⊢
  have h_sc :
      heteroChainDist m Rs wRs s1.2 s2.2 + boolVecDist wRc (capFn m s1.1 inp1.xCap) (capFn m s2.1 inp2.xCap) ≤
      (M 0).phi i1.1 i2.1 + heteroChainDist m Ls wLs inp1.xStep inp2.xStep + boolVecDist wLc inp1.xCap inp2.xCap := by
    have h1 := Nat.add_le_add_left hc (heteroChainDist m Rs wRs s1.2 s2.2)
    have h2 : heteroChainDist m Rs wRs s1.2 s2.2 + ((M m).phi s1.1 s2.1 + boolVecDist wLc inp1.xCap inp2.xCap) =
        ((M m).phi s1.1 s2.1 + heteroChainDist m Rs wRs s1.2 s2.2) + boolVecDist wLc inp1.xCap inp2.xCap := by
      simp +arith
    rw [h2] at h1
    exact Nat.le_trans h1 (Nat.add_le_add_right hs (boolVecDist wLc inp1.xCap inp2.xCap))
  have h_all := Nat.add_le_add_left h_sc (boolVecDist wR0 i1.2 i2.2)
  have h_mid :
      boolVecDist wR0 i1.2 i2.2 +
        ((M 0).phi i1.1 i2.1 + heteroChainDist m Ls wLs inp1.xStep inp2.xStep + boolVecDist wLc inp1.xCap inp2.xCap) =
      ((M 0).phi i1.1 i2.1 + boolVecDist wR0 i1.2 i2.2) +
        heteroChainDist m Ls wLs inp1.xStep inp2.xStep + boolVecDist wLc inp1.xCap inp2.xCap := by
    simp +arith
  rw [h_mid] at h_all
  have h_lhs :
      boolVecDist wR0 i1.2 i2.2 + heteroChainDist m Rs wRs s1.2 s2.2 +
        boolVecDist wRc (capFn m s1.1 inp1.xCap) (capFn m s2.1 inp2.xCap) =
      boolVecDist wR0 i1.2 i2.2 +
        (heteroChainDist m Rs wRs s1.2 s2.2 + boolVecDist wRc (capFn m s1.1 inp1.xCap) (capFn m s2.1 inp2.xCap)) := by
    simp +arith
  rw [h_lhs]
  exact Nat.le_trans h_all
    (Nat.add_le_add_right (Nat.add_le_add_right hi (heteroChainDist m Ls wLs inp1.xStep inp2.xStep))
      (boolVecDist wLc inp1.xCap inp2.xCap))

/-- A contractive flattened map satisfying the party boundary conditions yields a valid inequality
    for `minCutEntropy` on every graph with non-negative edge weights in an `OrderedWeightMonoid W`. -/
theorem transducer_soundness
    {W : Type u} [OrderedWeightMonoid W]
    {V P M_in R_out : Nat}
    (alpha : Fin M_in → Nat)
    (F : (Fin M_in → Bool) → (Fin R_out → Bool))
    (hcontract : ∀ x y : Fin M_in → Bool,
      boolVecDist (fun _ => 1) (F x) (F y) ≤ boolVecDist alpha x y)
    (subsetsL : Fin M_in → (Fin P → Bool))
    (subsetsR : Fin R_out → (Fin P → Bool))
    (hbdy : ∀ p : Fin P, F (fun i => subsetsL i p) = (fun j => subsetsR j p))
    (edges : List (Fin V × Fin V × W))
    (hw : ∀ e ∈ edges, (0 : W) ≤ e.2.2)
    (bdyRegion : Fin V → Option (Fin P)) :
    sumFinW R_out (fun j => minCutEntropy edges bdyRegion (subsetsR j)) ≤
      sumFinW M_in (fun i => nsmulW (alpha i) (minCutEntropy edges bdyRegion (subsetsL i))) := by
  let fFin : Fin (2 ^ M_in) → Fin (2 ^ R_out) :=
    fun x => encodeBits R_out (F (decodeCut M_in x))
  have hdec_enc : ∀ z : Fin (2 ^ M_in), encodeBits M_in (decodeCut M_in z) = z := by
    intro z; apply fin_eq_of_bitAt_eq; intro i
    rw [bitAt_encodeBits]; rfl
  have hf_contract : ∀ x y : Fin (2 ^ M_in),
      hammingDistNat R_out (fFin x).val (fFin y).val ≤
        weightedHammingDistNat M_in alpha x.val y.val := by
    intro x y
    have hc := hcontract (decodeCut M_in x) (decodeCut M_in y)
    rw [boolVecDist_eq_hammingDist_unit, boolVecDist_eq_weightedHamming] at hc
    dsimp only [fFin]
    rw [hdec_enc x, hdec_enc y] at hc
    exact hc
  let occL : Fin P → Fin (2 ^ M_in) := fun p => encodeBits M_in (fun i => subsetsL i p)
  let occR : Fin P → Fin (2 ^ R_out) := fun p => encodeBits R_out (fun j => subsetsR j p)
  have hf_bdy : ∀ p : Fin P, fFin (occL p) = occR p := by
    intro p
    dsimp only [fFin, occL, occR]
    have hdec_p : decodeCut M_in (encodeBits M_in (fun i => subsetsL i p)) = (fun i => subsetsL i p) := by
      funext i; unfold decodeCut; exact bitAt_encodeBits M_in _ i
    rw [hdec_p, hbdy p]
  have hmain := weighted_contraction_implies_minCutEntropy_inequality alpha fFin hf_contract
    occL occR hf_bdy edges hw bdyRegion
  have hsubR : ∀ j : Fin R_out, (fun p => bitAt R_out (occR p).val j) = subsetsR j := by
    intro j; funext p; exact bitAt_encodeBits R_out _ j
  have hsubL : ∀ i : Fin M_in, (fun p => bitAt M_in (occL p).val i) = subsetsL i := by
    intro i; funext p; exact bitAt_encodeBits M_in _ i
  simp only [hsubR, hsubL] at hmain
  exact hmain


/-! ## Direct Heterogeneous Pseudometric State-Transducer Min-Cut Inequality -/

theorem sumFinW_boolVecDist_cutWeightW {W : Type u} [OrderedWeightMonoid W] {V n : Nat}
    (w : Fin n → Nat)
    (edges : List (Fin V × Fin V × W))
    (cuts : Fin n → Fin V → Bool) :
    sumFinW n (fun i => nsmulW (w i) (cutWeightW edges (cuts i))) =
      match edges with
      | [] => 0
      | (u, v, wt) :: rest =>
        nsmulW (boolVecDist w (fun i => cuts i u) (fun i => cuts i v)) wt +
        sumFinW n (fun i => nsmulW (w i) (cutWeightW rest (cuts i))) := by
  cases edges with
  | nil =>
    have h0 : sumFinW n (fun i => nsmulW (w i) (cutWeightW ([] : List (Fin V × Fin V × W)) (cuts i))) =
              sumFinW n (fun _ => (0 : W)) := by
      apply sumFinW_congr; intro i; simp [cutWeightW, nsmulW_zero_right]
    rw [h0, sumFinW_zero]
  | cons e rest =>
    rcases e with ⟨u, v, wt⟩
    have hsplit : sumFinW n (fun i => nsmulW (w i) (cutWeightW ((u, v, wt) :: rest) (cuts i))) =
        sumFinW n (fun i =>
          nsmulW (if cuts i u != cuts i v then w i else 0) wt +
          nsmulW (w i) (cutWeightW rest (cuts i))) := by
      apply sumFinW_congr; intro i
      simp only [cutWeightW, nsmulW_add_right]
      cases (cuts i u != cuts i v)
      · simp [nsmulW_zero_right, nsmulW_zero]
      · simp
    rw [hsplit, sumFinW_add, sumFinW_nsmulW]
    rfl

theorem sumFinW_unit_cutWeightW {W : Type u} [OrderedWeightMonoid W] {V n : Nat}
    (edges : List (Fin V × Fin V × W))
    (cuts : Fin n → Fin V → Bool) :
    sumFinW n (fun i => cutWeightW edges (cuts i)) =
      sumFinW n (fun i => nsmulW ((fun _ : Fin n => 1) i) (cutWeightW edges (cuts i))) := by
  apply sumFinW_congr; intro i; simp [nsmulW_one]

theorem sumFinW_chain_cutWeightW {W : Type u} [OrderedWeightMonoid W] {V m : Nat}
    {Wlen : Nat → Nat}
    (wStep : (t : Nat) → Fin (Wlen t) → Nat)
    (edges : List (Fin V × Fin V × W))
    (cuts : (t : Fin m) → Fin (Wlen t.val) → Fin V → Bool) :
    sumFinW m (fun t => sumFinW (Wlen t.val) (fun i => nsmulW (wStep t.val i) (cutWeightW edges (cuts t i)))) =
      match edges with
      | [] => 0
      | (u, v, wt) :: rest =>
        nsmulW (heteroChainDist m Wlen wStep (fun t i => cuts t i u) (fun t i => cuts t i v)) wt +
        sumFinW m (fun t => sumFinW (Wlen t.val) (fun i => nsmulW (wStep t.val i) (cutWeightW rest (cuts t i)))) := by
  cases edges with
  | nil =>
    have h0 : sumFinW m (fun t => sumFinW (Wlen t.val) (fun i =>
        nsmulW (wStep t.val i) (cutWeightW ([] : List (Fin V × Fin V × W)) (cuts t i)))) =
        sumFinW m (fun _ => (0 : W)) := by
      apply sumFinW_congr; intro t
      rw [sumFinW_boolVecDist_cutWeightW]
    rw [h0, sumFinW_zero]
  | cons e rest =>
    rcases e with ⟨u, v, wt⟩
    have hsplit : sumFinW m (fun t => sumFinW (Wlen t.val) (fun i =>
        nsmulW (wStep t.val i) (cutWeightW ((u, v, wt) :: rest) (cuts t i)))) =
        sumFinW m (fun t =>
          nsmulW (boolVecDist (wStep t.val) (fun i => cuts t i u) (fun i => cuts t i v)) wt +
          sumFinW (Wlen t.val) (fun i => nsmulW (wStep t.val i) (cutWeightW rest (cuts t i)))) := by
      apply sumFinW_congr; intro t
      exact sumFinW_boolVecDist_cutWeightW (wStep t.val) ((u, v, wt) :: rest) (cuts t)
    rw [hsplit, sumFinW_add, sumFinW_nsmulW]
    rfl

/-- Direct polymorphic min-cut entropy inequality for any contractive `m`-step pseudometric state
    transducer over an `OrderedWeightMonoid W` with non-negative edge weights. -/
theorem hetero_transducer_minCutEntropy_inequality
    {W : Type u} [OrderedWeightMonoid W]
    {V P L0 R0 Lc Rc : Nat}
    (Q : Nat → Type) (M : (t : Nat) → PseudometricSpace (Q t))
    (Ls Rs : Nat → Nat)
    (wL0 : Fin L0 → Nat) (wLs : (t : Nat) → Fin (Ls t) → Nat) (wLc : Fin Lc → Nat)
    (initFn : (Fin L0 → Bool) → Q 0 × (Fin R0 → Bool))
    (stepFn : (t : Nat) → Q t → (Fin (Ls t) → Bool) → Q (t + 1) × (Fin (Rs t) → Bool))
    (capFn  : (m : Nat) → Q m → (Fin Lc → Bool) → (Fin Rc → Bool))
    (m : Nat)
    (hinit : ValidMetricInit (M 0) wL0 (fun _ => 1) initFn)
    (hstep : ∀ t : Nat, t < m → ValidMetricStep (M t) (M (t + 1)) (wLs t) (fun _ => 1) (stepFn t))
    (hcap  : ValidMetricCap (M m) wLc (fun _ => 1) (capFn m))
    (subInitL : Fin L0 → Fin P → Bool)
    (subStepL : (t : Fin m) → Fin (Ls t.val) → Fin P → Bool)
    (subCapL  : Fin Lc → Fin P → Bool)
    (subInitR : Fin R0 → Fin P → Bool)
    (subStepR : (t : Fin m) → Fin (Rs t.val) → Fin P → Bool)
    (subCapR  : Fin Rc → Fin P → Bool)
    (hbdy : ∀ p : Fin P,
      runHeteroTransducer Q Ls Rs initFn stepFn capFn m
        { xInit := fun i => subInitL i p
          xStep := fun t i => subStepL t i p
          xCap  := fun i => subCapL i p } =
        { yInit := fun j => subInitR j p
          yStep := fun t j => subStepR t j p
          yCap  := fun j => subCapR j p })
    (edges : List (Fin V × Fin V × W))
    (hw : ∀ e ∈ edges, (0 : W) ≤ e.2.2)
    (bdyRegion : Fin V → Option (Fin P)) :
    (sumFinW R0 (fun j => minCutEntropy edges bdyRegion (subInitR j)) +
     sumFinW m (fun t => sumFinW (Rs t.val) (fun j => minCutEntropy edges bdyRegion (subStepR t j)))) +
     sumFinW Rc (fun j => minCutEntropy edges bdyRegion (subCapR j)) ≤
    (sumFinW L0 (fun i => nsmulW (wL0 i) (minCutEntropy edges bdyRegion (subInitL i))) +
     sumFinW m (fun t => sumFinW (Ls t.val) (fun i => nsmulW (wLs t.val i) (minCutEntropy edges bdyRegion (subStepL t i))))) +
     sumFinW Lc (fun i => nsmulW (wLc i) (minCutEntropy edges bdyRegion (subCapL i))) := by
  let optInit : Fin L0 → Fin V → Bool := fun i => optimalHomologousCut edges bdyRegion (subInitL i)
  let optStep : (t : Fin m) → Fin (Ls t.val) → Fin V → Bool :=
    fun t i => optimalHomologousCut edges bdyRegion (subStepL t i)
  let optCap : Fin Lc → Fin V → Bool := fun i => optimalHomologousCut edges bdyRegion (subCapL i)
  let vInp (v : Fin V) : HeteroInput L0 Ls Lc m :=
    { xInit := fun i => optInit i v
      xStep := fun t i => optStep t i v
      xCap  := fun i => optCap i v }
  let vOut (v : Fin V) : HeteroOutput R0 Rs Rc m :=
    runHeteroTransducer Q Ls Rs initFn stepFn capFn m (vInp v)
  let indInitR : Fin R0 → Fin V → Bool := fun j v => (vOut v).yInit j
  let indStepR : (t : Fin m) → Fin (Rs t.val) → Fin V → Bool := fun t j v => (vOut v).yStep t j
  let indCapR : Fin Rc → Fin V → Bool := fun j v => (vOut v).yCap j
  have hcut : ∀ (es : List (Fin V × Fin V × W)),
      (∀ e ∈ es, (0 : W) ≤ e.2.2) →
      (sumFinW R0 (fun j => cutWeightW es (indInitR j)) +
       sumFinW m (fun t => sumFinW (Rs t.val) (fun j => cutWeightW es (indStepR t j)))) +
       sumFinW Rc (fun j => cutWeightW es (indCapR j)) ≤
      (sumFinW L0 (fun i => nsmulW (wL0 i) (cutWeightW es (optInit i))) +
       sumFinW m (fun t => sumFinW (Ls t.val) (fun i => nsmulW (wLs t.val i) (cutWeightW es (optStep t i))))) +
       sumFinW Lc (fun i => nsmulW (wLc i) (cutWeightW es (optCap i))) := by
    have regroup : ∀ (e1 r1 e2 r2 e3 r3 : W),
        ((e1 + r1) + (e2 + r2)) + (e3 + r3) = ((e1 + e2) + e3) + ((r1 + r2) + r3) := by
      intro e1 r1 e2 r2 e3 r3
      rw [owm_add_assoc e1 r1 (e2 + r2), ← owm_add_assoc r1 e2 r2, owm_add_comm r1 e2,
          owm_add_assoc e2 r1 r2, ← owm_add_assoc e1 e2 (r1 + r2),
          owm_add_assoc (e1 + e2) (r1 + r2) (e3 + r3),
          ← owm_add_assoc (r1 + r2) e3 r3, owm_add_comm (r1 + r2) e3,
          owm_add_assoc e3 (r1 + r2) r3, ← owm_add_assoc (e1 + e2) e3 ((r1 + r2) + r3)]
    intro es; induction es with
    | nil =>
      intro _
      have h0cut : ∀ c : Fin V → Bool, cutWeightW ([] : List (Fin V × Fin V × W)) c = 0 := fun _ => rfl
      have h0ns : ∀ (k : Nat), nsmulW k (0 : W) = 0 := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => simp [nsmulW, ih, owm_add_zero]
      simp only [h0cut, h0ns, sumFinW_zero, owm_add_zero]
      exact owm_le_refl 0
    | cons e rest ih =>
      intro hwe
      rcases e with ⟨u, v, wt⟩
      have hR1 : sumFinW R0 (fun j => cutWeightW ((u, v, wt) :: rest) (indInitR j)) =
          nsmulW (boolVecDist (fun _ => 1) (vOut u).yInit (vOut v).yInit) wt +
          sumFinW R0 (fun j => cutWeightW rest (indInitR j)) := by
        rw [sumFinW_unit_cutWeightW, sumFinW_boolVecDist_cutWeightW]
        dsimp only
        rw [← sumFinW_unit_cutWeightW]
      have hR2 : sumFinW m (fun t => sumFinW (Rs t.val) (fun j => cutWeightW ((u, v, wt) :: rest) (indStepR t j))) =
          nsmulW (heteroChainDist m Rs (fun _ _ => 1) (vOut u).yStep (vOut v).yStep) wt +
          sumFinW m (fun t => sumFinW (Rs t.val) (fun j => cutWeightW rest (indStepR t j))) := by
        have hu1 : ∀ es' : List (Fin V × Fin V × W),
            sumFinW m (fun t => sumFinW (Rs t.val) (fun j => cutWeightW es' (indStepR t j))) =
            sumFinW m (fun t => sumFinW (Rs t.val) (fun j => nsmulW ((fun _ _ => 1) t.val j) (cutWeightW es' (indStepR t j)))) :=
          fun es' => sumFinW_congr m _ _ (fun t => sumFinW_unit_cutWeightW es' (indStepR t))
        rw [hu1, sumFinW_chain_cutWeightW (fun _ _ => 1)]
        dsimp only
        rw [← hu1]
      have hR3 : sumFinW Rc (fun j => cutWeightW ((u, v, wt) :: rest) (indCapR j)) =
          nsmulW (boolVecDist (fun _ => 1) (vOut u).yCap (vOut v).yCap) wt +
          sumFinW Rc (fun j => cutWeightW rest (indCapR j)) := by
        rw [sumFinW_unit_cutWeightW, sumFinW_boolVecDist_cutWeightW]
        dsimp only
        rw [← sumFinW_unit_cutWeightW]
      rw [hR1, hR2, hR3,
          sumFinW_boolVecDist_cutWeightW wL0,
          sumFinW_chain_cutWeightW wLs,
          sumFinW_boolVecDist_cutWeightW wLc]
      dsimp only
      rw [regroup, regroup, ← nsmulW_add, ← nsmulW_add, ← nsmulW_add, ← nsmulW_add]
      have htr := transducer_contraction Q M Ls Rs wL0 (fun _ => 1) wLs (fun _ _ => 1) wLc (fun _ => 1)
        initFn stepFn capFn m hinit hstep hcap (vInp u) (vInp v)
      unfold heteroOutputDist heteroInputDist at htr
      have hedge := nsmulW_mono_left htr (hwe (u, v, wt) (.head rest))
      exact owm_add_le_add hedge (ih (fun e' he' => hwe e' (.tail _ he')))
  have hvOut_bdy : ∀ (v : Fin V) (p : Fin P), bdyRegion v = some p →
      vOut v = { yInit := fun j => subInitR j p
                 yStep := fun t j => subStepR t j p
                 yCap  := fun j => subCapR j p } := by
    intro v p hv
    have hinp : vInp v = { xInit := fun i => subInitL i p
                           xStep := fun t i => subStepL t i p
                           xCap  := fun i => subCapL i p } := by
      dsimp only [vInp]
      congr 1
      · funext i; exact optimalHomologousCut_homologous edges bdyRegion (subInitL i) v p hv
      · funext t i; exact optimalHomologousCut_homologous edges bdyRegion (subStepL t i) v p hv
      · funext i; exact optimalHomologousCut_homologous edges bdyRegion (subCapL i) v p hv
    dsimp only [vOut]; rw [hinp, hbdy p]
  have h1 : sumFinW R0 (fun j => minCutEntropy edges bdyRegion (subInitR j)) ≤
      sumFinW R0 (fun j => cutWeightW edges (indInitR j)) := by
    apply sumFinW_le; intro j; apply minCutEntropy_le_of_homologous
    intro v p hv; dsimp only [indInitR]; rw [hvOut_bdy v p hv]
  have h2 : sumFinW m (fun t => sumFinW (Rs t.val) (fun j => minCutEntropy edges bdyRegion (subStepR t j))) ≤
      sumFinW m (fun t => sumFinW (Rs t.val) (fun j => cutWeightW edges (indStepR t j))) := by
    apply sumFinW_le; intro t; apply sumFinW_le; intro j; apply minCutEntropy_le_of_homologous
    intro v p hv; dsimp only [indStepR]; rw [hvOut_bdy v p hv]
  have h3 : sumFinW Rc (fun j => minCutEntropy edges bdyRegion (subCapR j)) ≤
      sumFinW Rc (fun j => cutWeightW edges (indCapR j)) := by
    apply sumFinW_le; intro j; apply minCutEntropy_le_of_homologous
    intro v p hv; dsimp only [indCapR]; rw [hvOut_bdy v p hv]
  exact owm_le_trans (owm_add_le_add (owm_add_le_add h1 h2) h3) (hcut edges hw)

end HECK24

end

end Papers.hec_ladder_facets
