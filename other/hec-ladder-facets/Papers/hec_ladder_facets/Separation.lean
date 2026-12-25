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

public import Papers.hec_ladder_facets.Family2Ladder
public import Papers.hec_ladder_facets.Family3Ladder

/-!
# All-`N` `S_{N+1}`-Orbit Separation and Sharp Equivalence Boundary (`N = 6 + k`)

Establishes three unconditional all-`k` classification theorems in pure zero-Mathlib Lean 4:

1. **Both `K_{2,4}` Families Are `S_{N+1}`-Inequivalent to Any Primitive Facet with `K(4) > 4`
   (`k24_2ladder_inequiv_of_k4_gt_four`, `k24_3ladder_inequiv_of_k4_gt_four`)**:
   In particular, since Dayawansa's `K_{2,3}` family `F_{6+k}` is primitive and attains `K_4(1,2,3,4) = 6 > 4`,
   NEITHER `k24_2ladder_G1` NOR `k24_3ladder_G1` is `S_{N+1}`-equivalent (even up to positive scaling)
   to `F_{6+k}` for ANY `k : Nat` (`N = 6 + k ≥ 6`).
2. **Exact Agreement for `k ≤ 2` (`k24_2ladder_eq_3ladder_small`)**:
   For `k ∈ {0, 1, 2}` (`N ∈ {6, 7, 8}`), `physNetCoeff2 k` and `physNetCoeff3 k` coincide identically.
3. **All-`k` `S_{N+1}`-Inequivalence of `k24_2ladder_G1` and `k24_3ladder_G1` for `k ≥ 3`
   (`k24_2ladder_ne_3ladder`)**:
   For EVERY `k ≥ 3` (`N ≥ 9`), `physNetCoeff2 k` and `physNetCoeff3 k` are `S_{N+1}`-inequivalent
   (even up to arbitrary positive scaling): `k24_2ladder_G1` has the 2-party LHS term `S(34)` (`|X| = 2`),
   whereas EVERY LHS term `Y` of `k24_3ladder_G1` satisfies `3 ≤ |Y| ≤ (6 + k + 1) - 3`.
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

/-! ## 1. Pure Entropy Functionals and `S_{N+1}` Permutation Equivalence -/

/-- A function `S : (Fin (N + 1) → Bool) → Int` satisfies pure-state normalization and complementarity. -/
def PureEntropyFn {N : Nat} (S : (Fin (N + 1) → Bool) → Int) : Prop :=
  S (fun _ => false) = 0 ∧ ∀ X, S (fun p => !(X p)) = S X

/-- Two physical functionals `Q1, Q2` are `S_{N+1}`-equivalent (under party-plus-purifier permutation). -/
def PermEquiv {N : Nat} (Q1 Q2 : (Fin N → Bool) → Int) : Prop :=
  ∃ (π πinv : Fin (N + 1) → Fin (N + 1)),
    (∀ p, πinv (π p) = p) ∧ (∀ p, π (πinv p) = p) ∧
    ∀ S : (Fin (N + 1) → Bool) → Int, PureEntropyFn S →
      evalPhys Q1 (fun X => S (fun p => X (π p))) = evalPhys Q2 S

/-- Two physical functionals `Q1, Q2` are `S_{N+1}`-equivalent up to positive integer scaling (`c1, c2 > 0`). -/
def ScaledPermEquiv {N : Nat} (Q1 Q2 : (Fin N → Bool) → Int) : Prop :=
  ∃ (c1 c2 : Int) (π πinv : Fin (N + 1) → Fin (N + 1)),
    0 < c1 ∧ 0 < c2 ∧
    (∀ p, πinv (π p) = p) ∧ (∀ p, π (πinv p) = p) ∧
    ∀ S : (Fin (N + 1) → Bool) → Int, PureEntropyFn S →
      c1 * evalPhys Q1 (fun X => S (fun p => X (π p))) = c2 * evalPhys Q2 S

theorem PermEquiv.toScaled {N : Nat} {Q1 Q2 : (Fin N → Bool) → Int}
    (h : PermEquiv Q1 Q2) : ScaledPermEquiv Q1 Q2 := by
  rcases h with ⟨π, πinv, hL, hR, hev⟩
  exact ⟨1, 1, π, πinv, by decide, by decide, hL, hR, fun S hS => by simp [hev S hS]⟩

/-! ## 2. Bijection Invariance of `sumFin`, `cardBool`, and `starEntropy` -/

theorem sumFin_swap {A B : Nat} (g : Fin A → Fin B → Nat) :
    sumFin A (fun a => sumFin B (fun b => g a b)) =
      sumFin B (fun b => sumFin A (fun a => g a b)) := by
  induction A with
  | zero =>
    change 0 = sumFin B (fun _ => 0)
    exact (sumFin_zero B).symm
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun a b => g a.castSucc b), ← sumFin_add]

theorem sumFin_bij {P : Nat} (π πinv : Fin P → Fin P)
    (hL : ∀ p, πinv (π p) = p) (hR : ∀ p, π (πinv p) = p)
    (f : Fin P → Nat) :
    sumFin P (fun p => f (π p)) = sumFin P f := by
  have h1 : ∀ p : Fin P, f (π p) = sumFin P (fun q => if π p == q then f q else 0) := by
    intro p
    have hEq := sumFin_ite_eq (π p) f
    have hcongr : sumFin P (fun q => if q == π p then f q else 0) =
        sumFin P (fun q => if π p == q then f q else 0) := by
      apply sumFin_congr; intro q
      by_cases h : q = π p
      · subst h; simp
      · have h' : π p ≠ q := fun e => h e.symm
        simp [beq_false_of_ne h, beq_false_of_ne h']
    rw [← hcongr, hEq]
  rw [sumFin_congr P _ _ h1, sumFin_swap]
  apply sumFin_congr; intro q
  have h2 : sumFin P (fun p => if π p == q then f q else 0) =
      sumFin P (fun p => if p == πinv q then f q else 0) := by
    apply sumFin_congr; intro p
    by_cases hp : p = πinv q
    · subst hp; rw [hR q]; simp
    · have hnp : π p ≠ q := fun e => hp (by rw [← hL p, e])
      simp [beq_false_of_ne hp, beq_false_of_ne hnp]
  rw [h2, sumFin_ite_eq (πinv q) (fun _ => f q)]

theorem cardBool_comp_bij {P : Nat} (π πinv : Fin P → Fin P)
    (hL : ∀ p, πinv (π p) = p) (hR : ∀ p, π (πinv p) = p)
    (M : Fin P → Bool) :
    cardBool (fun p => M (π p)) = cardBool M :=
  sumFin_bij π πinv hL hR (fun p => if M p then 1 else 0)

theorem cardBool_not_add {P : Nat} (M : Fin P → Bool) :
    cardBool (fun p => !(M p)) + cardBool M = P := by
  unfold cardBool
  have hsum : sumFin P (fun p => (if !(M p) then 1 else 0) + (if M p then 1 else 0)) =
      sumFin P (fun _ => 1) := by
    apply sumFin_congr; intro p; cases M p <;> rfl
  have hones : ∀ n : Nat, sumFin n (fun _ => 1) = n := fun n => by
    induction n with
    | zero => rfl
    | succ m ih => simp [sumFin, ih]
  rw [← sumFin_add, hsum, hones]

theorem starEntropy_comp_bij {P : Nat} (π πinv : Fin P → Fin P)
    (hL : ∀ p, πinv (π p) = p) (hR : ∀ p, π (πinv p) = p)
    (w : Fin P → Nat) (X : Fin P → Bool) :
    starEntropy w (fun p => X (π p)) = starEntropy (fun q => w (πinv q)) X := by
  have hT : starSumTrue w (fun p => X (π p)) = starSumTrue (fun q => w (πinv q)) X := by
    unfold starSumTrue
    have := sumFin_bij π πinv hL hR (fun q => if X q then w (πinv q) else 0)
    rw [← this]
    apply sumFin_congr; intro p; rw [hL p]
  have hF : starSumFalse w (fun p => X (π p)) = starSumFalse (fun q => w (πinv q)) X := by
    unfold starSumFalse
    have := sumFin_bij π πinv hL hR (fun q => if X q then 0 else w (πinv q))
    rw [← this]
    apply sumFin_congr; intro p; rw [hL p]
  unfold starEntropy
  rw [hT, hF]

/-! ## 3. Canonical Pure Indicator Functional `indPure` and Pointwise Extraction -/

/-- Canonical physical representative of `{B0, !B0}` with purifier (`Fin.last N`) set to `false`. -/
def canonPhys {N : Nat} (B0 : Fin (N + 1) → Bool) : Fin N → Bool :=
  if B0 (Fin.last N) then fun i => !(B0 i.castSucc) else fun i => B0 i.castSucc

theorem extendPhys_canonPhys {N : Nat} (B0 : Fin (N + 1) → Bool) :
    extendPhys (canonPhys B0) = if B0 (Fin.last N) then (fun p => !(B0 p)) else B0 := by
  funext p
  unfold extendPhys canonPhys consBoolVec
  refine Fin.lastCases ?_ ?_ p
  · cases h : B0 (Fin.last N) <;> simp [h]
  · intro i; cases h : B0 (Fin.last N) <;> simp

/-- Pure indicator functional equal to `1` on `B0` and `!B0`, and `0` elsewhere. -/
def indPure {N : Nat} (B0 X : Fin (N + 1) → Bool) : Int :=
  if subsetEqBool X B0 || subsetEqBool X (fun p => !(B0 p)) then 1 else 0

theorem cardBool_all_false (P : Nat) : cardBool (fun _ : Fin P => false) = 0 := by
  unfold cardBool; exact sumFin_zero P

theorem cardBool_all_true (P : Nat) : cardBool (fun _ : Fin P => true) = P := by
  have := cardBool_not_add (fun _ : Fin P => false)
  have h1 : (fun _ : Fin P => !false) = (fun _ : Fin P => true) := rfl
  rw [h1, cardBool_all_false] at this; omega

theorem indPure_pure {N : Nat} (B0 : Fin (N + 1) → Bool)
    (hpos : 0 < cardBool B0) (hlt : cardBool B0 < N + 1) :
    PureEntropyFn (indPure B0) := by
  constructor
  · unfold indPure
    have hne1 : subsetEqBool (fun _ => false) B0 = false := by
      cases h : subsetEqBool (fun _ => false) B0 with
      | false => rfl
      | true =>
        have heq := (subsetEqBool_eq_true_iff _ _).mp h
        rw [← heq, cardBool_all_false] at hpos; omega
    have hne2 : subsetEqBool (fun _ => false) (fun p => !(B0 p)) = false := by
      cases h : subsetEqBool (fun _ => false) (fun p => !(B0 p)) with
      | false => rfl
      | true =>
        have heq := (subsetEqBool_eq_true_iff _ _).mp h
        have hnot := cardBool_not_add B0
        rw [← heq, cardBool_all_false] at hnot; omega
    simp [hne1, hne2]
  · intro X
    unfold indPure
    have h1 : subsetEqBool (fun p => !(X p)) B0 = subsetEqBool X (fun p => !(B0 p)) := by
      cases hL : subsetEqBool (fun p => !(X p)) B0 <;> cases hR : subsetEqBool X (fun p => !(B0 p))
      · rfl
      · exfalso
        have hEq := (subsetEqBool_eq_true_iff _ _).mp hR
        have hRev : (fun p => !(X p)) = B0 := by
          funext p
          simp [hEq]
        rw [(subsetEqBool_eq_true_iff _ _).mpr hRev] at hL; contradiction
      · exfalso
        have hEq := (subsetEqBool_eq_true_iff _ _).mp hL
        have hRev : X = (fun p => !(B0 p)) := by
          funext p
          simpa using congrArg Bool.not (congrFun hEq p)
        rw [(subsetEqBool_eq_true_iff _ _).mpr hRev] at hR; contradiction
      · rfl
    have h2 : subsetEqBool (fun p => !(X p)) (fun p => !(B0 p)) = subsetEqBool X B0 := by
      cases hL : subsetEqBool (fun p => !(X p)) (fun p => !(B0 p)) <;> cases hR : subsetEqBool X B0
      · rfl
      · exfalso
        have hEq := (subsetEqBool_eq_true_iff _ _).mp hR
        have hRev : (fun p => !(X p)) = (fun p => !(B0 p)) := by funext p; rw [hEq]
        rw [(subsetEqBool_eq_true_iff _ _).mpr hRev] at hL; contradiction
      · exfalso
        have hEq := (subsetEqBool_eq_true_iff _ _).mp hL
        have hRev : X = B0 := by
          funext p
          simpa using congrArg Bool.not (congrFun hEq p)
        rw [(subsetEqBool_eq_true_iff _ _).mpr hRev] at hR; contradiction
      · rfl
    rw [h1, h2, Bool.or_comm]

theorem evalPhys_indPure {N : Nat} (Q : (Fin N → Bool) → Int) (B0 : Fin (N + 1) → Bool) :
    evalPhys Q (indPure B0) = Q (canonPhys B0) := by
  unfold evalPhys
  have hcongr : ∀ A : Fin N → Bool,
      Q A * indPure B0 (extendPhys A) =
        if subsetEqBool (canonPhys B0) A then Q A else 0 := by
    intro A
    unfold indPure
    have hExtCanon := extendPhys_canonPhys B0
    have hLastA : extendPhys A (Fin.last N) = false := by unfold extendPhys consBoolVec; simp
    have hiff : (subsetEqBool (extendPhys A) B0 || subsetEqBool (extendPhys A) (fun p => !(B0 p))) =
        subsetEqBool (canonPhys B0) A := by
      by_cases hA : canonPhys B0 = A
      · subst hA
        rw [(subsetEqBool_eq_true_iff _ _).mpr rfl]
        cases hlast : B0 (Fin.last N)
        · simp only [hlast, Bool.false_eq_true, ↓reduceIte] at hExtCanon
          rw [hExtCanon, (subsetEqBool_eq_true_iff _ _).mpr rfl]; simp
        · simp only [hlast, ↓reduceIte] at hExtCanon
          rw [hExtCanon, (subsetEqBool_eq_true_iff _ _).mpr rfl]; simp
      · have hrf : subsetEqBool (canonPhys B0) A = false := by
          cases h : subsetEqBool (canonPhys B0) A with
          | false => rfl
          | true => exact False.elim (hA ((subsetEqBool_eq_true_iff _ _).mp h))
        rw [hrf]
        have h1 : subsetEqBool (extendPhys A) B0 = false := by
          cases h : subsetEqBool (extendPhys A) B0 with
          | false => rfl
          | true =>
            have hEq := (subsetEqBool_eq_true_iff _ _).mp h
            have hlast : B0 (Fin.last N) = false := by rw [← hEq]; exact hLastA
            simp only [hlast, Bool.false_eq_true, ↓reduceIte] at hExtCanon
            have hAC : canonPhys B0 = A := by
              funext i
              have := congrFun (hExtCanon.trans hEq.symm) i.castSucc
              simpa [extendPhys, consBoolVec] using this
            exact False.elim (hA hAC)
        have h2 : subsetEqBool (extendPhys A) (fun p => !(B0 p)) = false := by
          cases h : subsetEqBool (extendPhys A) (fun p => !(B0 p)) with
          | false => rfl
          | true =>
            have hEq := (subsetEqBool_eq_true_iff _ _).mp h
            have hlast : B0 (Fin.last N) = true := by
              have := congrFun hEq (Fin.last N); rw [hLastA] at this
              change false = !(B0 (Fin.last N)) at this
              cases hb : B0 (Fin.last N) <;> simp [hb] at this ⊢
            simp only [hlast, ↓reduceIte] at hExtCanon
            have hAC : canonPhys B0 = A := by
              funext i
              have := congrFun (hExtCanon.trans hEq.symm) i.castSucc
              simpa [extendPhys, consBoolVec] using this
            exact False.elim (hA hAC)
        simp [h1, h2]
    rw [hiff]
    cases subsetEqBool (canonPhys B0) A <;> simp
  rw [sumBoolVec_congr hcongr, sumBoolVec_ite_eq]

/-- Exact pulled-back pure indicator identity: `indPure (X0 ∘ π) (X ∘ π) = indPure X0 X`. -/
theorem indPure_pullback_bij {N : Nat} (π πinv : Fin (N + 1) → Fin (N + 1))
    (_hL : ∀ p, πinv (π p) = p) (hR : ∀ p, π (πinv p) = p)
    (X0 : Fin (N + 1) → Bool) :
    (fun X => indPure (fun q => X0 (π q)) (fun p => X (π p))) = indPure X0 := by
  funext X
  unfold indPure
  have heq1 : subsetEqBool (fun p => X (π p)) (fun q => X0 (π q)) = subsetEqBool X X0 := by
    cases hA : subsetEqBool (fun p => X (π p)) (fun q => X0 (π q)) <;> cases hB : subsetEqBool X X0
    · rfl
    · exfalso
      have hX := (subsetEqBool_eq_true_iff _ _).mp hB
      have hXp : (fun p => X (π p)) = (fun q => X0 (π q)) := by funext p; rw [hX]
      rw [(subsetEqBool_eq_true_iff _ _).mpr hXp] at hA; contradiction
    · exfalso
      have hXp := (subsetEqBool_eq_true_iff _ _).mp hA
      have hX : X = X0 := by funext q; have := congrFun hXp (πinv q); simpa [hR q] using this
      rw [(subsetEqBool_eq_true_iff _ _).mpr hX] at hB; contradiction
    · rfl
  have heq2 : subsetEqBool (fun p => X (π p)) (fun q => !(X0 (π q))) = subsetEqBool X (fun q => !(X0 q)) := by
    cases hA : subsetEqBool (fun p => X (π p)) (fun q => !(X0 (π q))) <;> cases hB : subsetEqBool X (fun q => !(X0 q))
    · rfl
    · exfalso
      have hX := (subsetEqBool_eq_true_iff _ _).mp hB
      have hXp : (fun p => X (π p)) = (fun q => !(X0 (π q))) := by funext p; rw [hX]
      rw [(subsetEqBool_eq_true_iff _ _).mpr hXp] at hA; contradiction
    · exfalso
      have hXp := (subsetEqBool_eq_true_iff _ _).mp hA
      have hX : X = (fun q => !(X0 q)) := by funext q; have := congrFun hXp (πinv q); simpa [hR q] using this
      rw [(subsetEqBool_eq_true_iff _ _).mpr hX] at hB; contradiction
    · rfl
  rw [heq1, heq2]

theorem scaledPermEquiv_coeff_eq {N : Nat} {Q1 Q2 : (Fin N → Bool) → Int}
    (c1 c2 : Int) (π πinv : Fin (N + 1) → Fin (N + 1))
    (hL : ∀ p, πinv (π p) = p) (hR : ∀ p, π (πinv p) = p)
    (hev : ∀ S : (Fin (N + 1) → Bool) → Int, PureEntropyFn S →
      c1 * evalPhys Q1 (fun X => S (fun p => X (π p))) = c2 * evalPhys Q2 S)
    (X0 : Fin (N + 1) → Bool) (hpos : 0 < cardBool X0) (hlt : cardBool X0 < N + 1) :
    c1 * Q1 (canonPhys X0) = c2 * Q2 (canonPhys (fun q => X0 (π q))) := by
  let B0 : Fin (N + 1) → Bool := fun q => X0 (π q)
  have hcardB : cardBool B0 = cardBool X0 := cardBool_comp_bij π πinv hL hR X0
  have hpure := indPure_pure B0 (by omega) (by omega)
  have h := hev (indPure B0) hpure
  rw [indPure_pullback_bij π πinv hL hR X0, evalPhys_indPure, evalPhys_indPure] at h
  exact h

/-- If `Q1` attains `+1` on some nonzero subsystem, `Q2` vanishes on `∅` and is primitive (`gcd = 1`),
    then any positive-scaled `S_{N+1}`-equivalence between `Q1` and `Q2` has `c1 = c2` (`PermEquiv`). -/
theorem scaledPermEquiv_to_permEquiv_of_primitive {N : Nat}
    {Q1 Q2 : (Fin N → Bool) → Int}
    (A1 : Fin N → Bool) (hA1_ne : A1 ≠ fun _ => false) (hQ1_one : Q1 A1 = 1)
    (hQ2_empty : Q2 (fun _ => false) = 0)
    (hQ2_prim : ∀ d : Int, (∀ B, d ∣ Q2 B) → d = 1 ∨ d = -1)
    (h : ScaledPermEquiv Q1 Q2) :
    PermEquiv Q1 Q2 := by
  rcases h with ⟨c1, c2, π, πinv, hc1, hc2, hL, hR, hev⟩
  have hcard_extend_lt : ∀ A : Fin N → Bool, cardBool (extendPhys A) < N + 1 := by
    intro A
    have hnot := cardBool_not_add (extendPhys A)
    have hlast : !(extendPhys A (Fin.last N)) = true := by unfold extendPhys consBoolVec; simp
    have hpos_not : 1 ≤ cardBool (fun p => !(extendPhys A p)) := by
      have hge : sumFin (N + 1) (fun p => if p == Fin.last N then 1 else 0) ≤
          sumFin (N + 1) (fun p => if !(extendPhys A p) then 1 else 0) := by
        have hle : ∀ m (f g : Fin m → Nat), (∀ i, f i ≤ g i) → sumFin m f ≤ sumFin m g := by
          intro m f g hfg; induction m with
          | zero => exact Nat.le_refl 0
          | succ n ih => simp only [sumFin]; exact Nat.add_le_add (ih _ _ (fun i => hfg i.castSucc)) (hfg (Fin.last n))
        apply hle; intro p; by_cases hp : p = Fin.last N
        · subst hp; simp [extendPhys, consBoolVec]
        · simp [beq_false_of_ne hp]
      rw [sumFin_ite_eq (Fin.last N) (fun _ => 1)] at hge
      exact hge
    omega
  have hcard_extend_pos : ∀ A : Fin N → Bool, A ≠ (fun _ => false) → 0 < cardBool (extendPhys A) := by
    intro A hAne
    apply Decidable.byContradiction; intro h0
    have hzero : cardBool (extendPhys A) = 0 := by omega
    apply hAne; funext i
    have hle : (if extendPhys A i.castSucc then 1 else 0) ≤ cardBool (extendPhys A) := by
      have hge : sumFin (N + 1) (fun p => if p == i.castSucc then (if extendPhys A p then 1 else 0) else 0) ≤
          sumFin (N + 1) (fun p => if extendPhys A p then 1 else 0) := by
        have hle' : ∀ m (f g : Fin m → Nat), (∀ j, f j ≤ g j) → sumFin m f ≤ sumFin m g := by
          intro m f g hfg; induction m with
          | zero => exact Nat.le_refl 0
          | succ n ih => simp only [sumFin]; exact Nat.add_le_add (ih _ _ (fun j => hfg j.castSucc)) (hfg (Fin.last n))
        apply hle'; intro p; by_cases hp : p = i.castSucc <;> simp [hp]
      rw [sumFin_ite_eq i.castSucc (fun p => if extendPhys A p then 1 else 0)] at hge
      exact hge
    have hAi : extendPhys A i.castSucc = A i := by unfold extendPhys consBoolVec; simp
    rw [hAi, hzero] at hle
    cases hb : A i <;> simp_all
  have hcanon_extend : ∀ A : Fin N → Bool, canonPhys (extendPhys A) = A := by
    intro A; funext i; unfold canonPhys extendPhys consBoolVec; simp
  -- Step 1: Plug `X0 = extendPhys A1` to get `c1 = c2 * m` for `m := Q2 (canonPhys (extendPhys A1 ∘ π))`!
  let m : Int := Q2 (canonPhys (fun q => extendPhys A1 (π q)))
  have hm_eq : c1 = c2 * m := by
    have h1 := scaledPermEquiv_coeff_eq c1 c2 π πinv hL hR hev (extendPhys A1)
      (hcard_extend_pos A1 hA1_ne) (hcard_extend_lt A1)
    rw [hcanon_extend, hQ1_one, Int.mul_one] at h1
    exact h1
  -- Step 2: `m` divides `Q2 B` for EVERY `B : Fin N → Bool`!
  have hm_div : ∀ B : Fin N → Bool, m ∣ Q2 B := by
    intro B
    by_cases hB0 : B = fun _ => false
    · subst hB0; rw [hQ2_empty]; exact ⟨0, by simp⟩
    · let X0 : Fin (N + 1) → Bool := fun p => extendPhys B (πinv p)
      have hcardX : cardBool X0 = cardBool (extendPhys B) :=
        cardBool_comp_bij πinv π hR hL (extendPhys B)
      have hB_eq := scaledPermEquiv_coeff_eq c1 c2 π πinv hL hR hev X0
        (by rw [hcardX]; exact hcard_extend_pos B hB0)
        (by rw [hcardX]; exact hcard_extend_lt B)
      have hback : (fun q => X0 (π q)) = extendPhys B := by
        funext q; dsimp only [X0]; rw [hL q]
      rw [hback, hcanon_extend, hm_eq] at hB_eq
      have hmul : c2 * (m * Q1 (canonPhys X0)) = c2 * Q2 B := by
        rw [← Int.mul_assoc]; exact hB_eq
      have hcancel : m * Q1 (canonPhys X0) = Q2 B := by
        have hsub : c2 * (m * Q1 (canonPhys X0) - Q2 B) = 0 := by rw [Int.mul_sub]; omega
        rcases Int.mul_eq_zero.mp hsub with hc20 | hdiff
        · omega
        · omega
      exact ⟨Q1 (canonPhys X0), hcancel.symm⟩
  -- Step 3: By primitivity of `Q2`, `m = 1 ∨ m = -1`, and `c1 > 0, c2 > 0` forces `m = 1`, hence `c1 = c2`!
  have hm1 : m = 1 := by
    rcases hQ2_prim m hm_div with h1 | hm1
    · exact h1
    · rw [hm1] at hm_eq; omega
  have hc_eq : c1 = c2 := by rw [hm_eq, hm1, Int.mul_one]
  refine ⟨π, πinv, hL, hR, fun S hS => ?_⟩
  have h := hev S hS
  rw [hc_eq] at h
  have hsub : c2 * (evalPhys Q1 (fun X => S (fun p => X (π p))) - evalPhys Q2 S) = 0 := by
    rw [Int.mul_sub]; omega
  rcases Int.mul_eq_zero.mp hsub with hc20 | hdiff
  · omega
  · omega

/-! ## 4. All-`k` Separation from Any Primitive Facet Attaining `K(4) > 4` (e.g. `F_{6+k}`) -/

private theorem tupleWeight_one_eq_mask {P r : Nat} (pts : Fin r → Fin P)
    (hinj : ∀ i j : Fin r, pts i = pts j → i = j) (p : Fin P) :
    tupleWeight pts (fun _ => 1) p = if tupleMask pts (fun _ => true) p then 1 else 0 := by
  unfold tupleWeight tupleMask
  have hle1 : ∀ (m : Nat) (pts' : Fin m → Fin P),
      (∀ i j : Fin m, pts' i = pts' j → i = j) →
      sumFin m (fun i => if pts' i == p then 1 else 0) ≤ 1 := by
    intro m; induction m with
    | zero => intro _ _; simp [sumFin]
    | succ n ih =>
      intro pts' hinj'; simp only [sumFin]
      by_cases hlast : pts' (Fin.last n) = p
      · have h0 : sumFin n (fun i : Fin n => if pts' i.castSucc == p then 1 else 0) = 0 := by
          refine Eq.trans ?_ (sumFin_zero n)
          apply sumFin_congr; intro i
          have hne : pts' i.castSucc ≠ p := fun h =>
            Nat.ne_of_lt i.isLt (congrArg Fin.val (hinj' i.castSucc (Fin.last n) (h.trans hlast.symm)))
          simp [beq_false_of_ne hne]
        rw [h0, hlast]; simp
      · simp only [beq_false_of_ne hlast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih (fun i => pts' i.castSucc)
          (fun i j h => Fin.ext (by simpa using congrArg Fin.val (hinj' i.castSucc j.castSucc h)))
  have hcongr : sumFin r (fun i => if true && (pts i == p) then 1 else 0) =
      sumFin r (fun i => if pts i == p then 1 else 0) := by
    apply sumFin_congr; intro i; simp
  rw [hcongr]
  have hb := hle1 r pts hinj
  generalize sumFin r (fun i => if pts i == p then 1 else 0) = s at hb
  have hs : s = 0 ∨ s = 1 := by omega
  rcases hs with rfl | rfl <;> rfl

/-- Exact `K_4` permutation transport lemma. -/
theorem k4_perm_transport {N : Nat} (π πinv : Fin (N + 1) → Fin (N + 1))
    (hL : ∀ p, πinv (π p) = p) (hR : ∀ p, π (πinv p) = p)
    (pts : Fin 4 → Fin (N + 1))
    (hinj : ∀ i j : Fin 4, pts i = pts j → i = j) :
    ∃ pts' : Fin 4 → Fin (N + 1),
      (∀ a b : Fin 4, a.val < b.val → (pts' a).val < (pts' b).val) ∧
      (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) (fun p => X (π p)))) =
        (fun X => Int.ofNat (starEntropy (tupleWeight pts' (fun _ => 1)) X)) := by
  let pts1 : Fin 4 → Fin (N + 1) := fun i => π (pts i)
  have hinj1 : ∀ i j : Fin 4, pts1 i = pts1 j → i = j := fun i j h =>
    hinj i j (by have := congrArg πinv h; simpa [pts1, hL] using this)
  let M : Fin (N + 1) → Bool := tupleMask pts1 (fun _ => true)
  have hcardM : cardBool M = 4 := by
    have h1 := cardBool_tupleMask_and pts1 hinj1 (fun _ => true) (fun _ => true)
    have h2 : (fun p => M p && true) = M := by funext p; simp [M]
    rw [h2] at h1; rw [h1]; decide
  let pts' : Fin 4 → Fin (N + 1) := fun i => sortedTupleOfPred M ⟨i.val, by omega⟩
  have hinc' : ∀ a b : Fin 4, a.val < b.val → (pts' a).val < (pts' b).val :=
    fun a b hab => sortedTupleOfPred_strictMono M ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
  have hinj' : ∀ i j : Fin 4, pts' i = pts' j → i = j := inj_of_strictMono hinc'
  have hmask' : tupleMask pts' (fun _ => true) = M := by
    have hts := tupleMask_sortedTupleOfPred M
    funext p; rw [← hts]; unfold tupleMask
    have hcast : ∀ (n : Nat) (hn : n = 4) (f : Fin n → Fin (N + 1)),
        sumFin n (fun i => if true && (f i == p) then 1 else 0) =
          sumFin 4 (fun i => if true && (f ⟨i.val, by omega⟩ == p) then 1 else 0) := by
      intro n hn f; subst hn; rfl
    rw [hcast (cardBool M) hcardM (sortedTupleOfPred M)]
  have hw_eq : (fun q => tupleWeight pts (fun _ => 1) (πinv q)) = tupleWeight pts' (fun _ => 1) := by
    funext q
    rw [tupleWeight_one_eq_mask pts' hinj' q, hmask']
    have h1 : tupleWeight pts (fun _ => 1) (πinv q) = tupleWeight pts1 (fun _ => 1) q := by
      unfold tupleWeight
      apply sumFin_congr; intro i
      by_cases h : pts i = πinv q
      · simp [pts1, h, hR]
      · have h' : π (pts i) ≠ q := fun e => h (by rw [← hL (pts i), e])
        simp [pts1, beq_false_of_ne h, beq_false_of_ne h']
    rw [h1, tupleWeight_one_eq_mask pts1 hinj1 q]
  exact ⟨pts', hinc', by funext X; rw [starEntropy_comp_bij π πinv hL hR, hw_eq]⟩

theorem k24_2ladder_inequiv_of_k4_gt_four (k : Nat)
    (Q : (Fin (6 + k) → Bool) → Int)
    (hQ0 : Q (fun _ => false) = 0)
    (hQprim : ∀ d : Int, (∀ B, d ∣ Q B) → d = 1 ∨ d = -1)
    (pts : Fin 4 → Fin (6 + k + 1))
    (hinj : ∀ i j : Fin 4, pts i = pts j → i = j)
    (hgt4 : 4 < evalPhys Q (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X))) :
    ¬ ScaledPermEquiv (physNetCoeff2 k) Q := by
  intro hsp
  have hA1_ne : primSub2 k ≠ fun _ => false := by
    intro h
    have h2 : primSub2 k ⟨2, by omega⟩ = true := by unfold primSub2 initBoolVec sub2BaseL; simp
    rw [h] at h2; contradiction
  have hp := scaledPermEquiv_to_permEquiv_of_primitive
    (primSub2 k) hA1_ne (physNetCoeff2_primSub2 k) hQ0 hQprim hsp
  rcases hp with ⟨π, πinv, hL, hR, hev⟩
  have hpure : PureEntropyFn (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X)) :=
    ⟨by simp [starEntropy_empty], fun X => by simp [starEntropy_compl]⟩
  have hEq := hev _ hpure
  rcases k4_perm_transport π πinv hL hR pts hinj with ⟨pts', hinc', htr⟩
  rw [htr] at hEq
  have hle := family2_k4_le_four k pts' hinc'
  omega

theorem k24_3ladder_inequiv_of_k4_gt_four (k : Nat)
    (Q : (Fin (6 + k) → Bool) → Int)
    (hQ0 : Q (fun _ => false) = 0)
    (hQprim : ∀ d : Int, (∀ B, d ∣ Q B) → d = 1 ∨ d = -1)
    (pts : Fin 4 → Fin (6 + k + 1))
    (hinj : ∀ i j : Fin 4, pts i = pts j → i = j)
    (hgt4 : 4 < evalPhys Q (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X))) :
    ¬ ScaledPermEquiv (physNetCoeff3 k) Q := by
  intro hsp
  have hA1_ne : primSub3 k ≠ fun _ => false := by
    intro h
    have h2 : primSub3 k ⟨2, by omega⟩ = true := by unfold primSub3 initBoolVec sub3BaseL isC3; simp
    rw [h] at h2; contradiction
  have hp := scaledPermEquiv_to_permEquiv_of_primitive
    (primSub3 k) hA1_ne (physNetCoeff3_primSub3 k) hQ0 hQprim hsp
  rcases hp with ⟨π, πinv, hL, hR, hev⟩
  have hpure : PureEntropyFn (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X)) :=
    ⟨by simp [starEntropy_empty], fun X => by simp [starEntropy_compl]⟩
  have hEq := hev _ hpure
  rcases k4_perm_transport π πinv hL hR pts hinj with ⟨pts', hinc', htr⟩
  rw [htr] at hEq
  have hle := family3_k4_le_four k pts' hinc'
  omega

/-! ## 5. All-`k` `S_{N+1}`-Separation of `k24_2ladder_G1` and `k24_3ladder_G1` for `k ≥ 3` -/

private theorem cardBool_ge_three_of_distinct {P : Nat} (M : Fin P → Bool)
    (a b c : Fin P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : M a = true) (hb : M b = true) (hc : M c = true) :
    3 ≤ cardBool M := by
  unfold cardBool
  have hle : ∀ m (f g : Fin m → Nat), (∀ i, f i ≤ g i) → sumFin m f ≤ sumFin m g := by
    intro m f g hfg; induction m with
    | zero => exact Nat.le_refl 0
    | succ n ih => simp only [sumFin]; exact Nat.add_le_add (ih _ _ (fun i => hfg i.castSucc)) (hfg (Fin.last n))
  have hsum : sumFin P (fun p => (if p == a then 1 else 0) + (if p == b then 1 else 0) + (if p == c then 1 else 0)) ≤
      sumFin P (fun p => if M p then 1 else 0) := by
    apply hle; intro p
    by_cases hpa : p = a
    · subst hpa; simp [ha, beq_false_of_ne hab, beq_false_of_ne hac]
    · by_cases hpb : p = b
      · subst hpb; simp [hb, beq_false_of_ne (Ne.symm hab), beq_false_of_ne hbc]
      · by_cases hpc : p = c
        · subst hpc; simp [hc, beq_false_of_ne (Ne.symm hac), beq_false_of_ne (Ne.symm hbc)]
        · simp [beq_false_of_ne hpa, beq_false_of_ne hpb, beq_false_of_ne hpc]
  rw [sumFin_add, sumFin_add,
      sumFin_ite_eq a (fun _ => 1), sumFin_ite_eq b (fun _ => 1), sumFin_ite_eq c (fun _ => 1)] at hsum
  exact hsum

private theorem cardBool_le_sub_three_of_distinct {P : Nat} (M : Fin P → Bool)
    (a b c : Fin P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : M a = false) (hb : M b = false) (hc : M c = false) :
    cardBool M + 3 ≤ P := by
  have h3 := cardBool_ge_three_of_distinct (fun p => !(M p)) a b c hab hac hbc
    (by simp [ha]) (by simp [hb]) (by simp [hc])
  have htot := cardBool_not_add M
  omega

private theorem mem_listOfFin_iff_sep {α : Type} (n : Nat) (f : Fin n → α) (x : α) :
    x ∈ listOfFin n f ↔ ∃ i : Fin n, f i = x := by
  induction n with
  | zero => simp only [listOfFin, List.not_mem_nil, false_iff]; rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    simp only [listOfFin, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi⟩ | rfl); exact ⟨i.castSucc, hi⟩; exact ⟨Fin.last m, rfl⟩
    · rintro ⟨i, rfl⟩; refine Fin.lastCases (Or.inr rfl) (fun j => Or.inl ⟨j, rfl⟩) i

/-- For EVERY `k ≥ 3`, EVERY LHS term `Y` of `k24_3ladder_G1` satisfies `3 ≤ |Y|` and `|Y| + 3 ≤ 6 + k + 1`. -/
theorem termsL3_cardBool_bounds (k : Nat) (hk : 3 ≤ k)
    (e : Nat × (Fin (6 + k + 1) → Bool)) (he : e ∈ termsL3 k) :
    3 ≤ cardBool e.2 ∧ cardBool e.2 + 3 ≤ 6 + k + 1 := by
  let p0 : Fin (6 + k + 1) := ⟨0, by omega⟩
  let p1 : Fin (6 + k + 1) := ⟨1, by omega⟩
  let p2 : Fin (6 + k + 1) := ⟨2, by omega⟩
  let p3 : Fin (6 + k + 1) := ⟨3, by omega⟩
  let p4 : Fin (6 + k + 1) := ⟨4, by omega⟩
  let p5 : Fin (6 + k + 1) := ⟨5, by omega⟩
  let p6 : Fin (6 + k + 1) := ⟨6, by omega⟩
  let p8 : Fin (6 + k + 1) := ⟨8, by omega⟩
  let pO : Fin (6 + k + 1) := Fin.last (6 + k)
  have hne : ∀ (x y : Fin (6 + k + 1)), x.val ≠ y.val → x ≠ y :=
    fun x y h e => h (congrArg Fin.val e)
  unfold termsL3 at he
  simp only [List.mem_append, mem_listOfFin_iff_sep] at he
  rcases he with ((⟨⟨iv, hiv⟩, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩
  · -- Base LHS terms `0..9`
    match iv with
    | 0 =>
      exact ⟨cardBool_ge_three_of_distinct _ p0 p4 p5 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
               (by simp [sub3BaseL, p0]) (by simp [sub3BaseL, isZRem3, p4]) (by simp [sub3BaseL, isZRem3, p5]),
             cardBool_le_sub_three_of_distinct _ p1 p2 p3 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
               (by simp [sub3BaseL, isZRem3, isALadGe3, isCLadGe3, p1])
               (by simp [sub3BaseL, isZRem3, isALadGe3, isCLadGe3, p2])
               (by simp [sub3BaseL, isZRem3, isALadGe3, isCLadGe3, p3])⟩
    | 1 =>
      exact ⟨cardBool_ge_three_of_distinct _ p1 p4 p5 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
               (by simp [sub3BaseL, p1]) (by simp [sub3BaseL, isZRem3, p4]) (by simp [sub3BaseL, isZRem3, p5]),
             cardBool_le_sub_three_of_distinct _ p0 p2 p3 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
               (by simp [sub3BaseL, isZRem3, isALadGe3, isCLadGe3, p0])
               (by simp [sub3BaseL, isZRem3, isALadGe3, isCLadGe3, p2])
               (by simp [sub3BaseL, isZRem3, isALadGe3, isCLadGe3, p3])⟩
    | 2 =>
      exact ⟨cardBool_ge_three_of_distinct _ p2 p4 p5 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
               (by simp [sub3BaseL, p2]) (by simp [sub3BaseL, isZRem3, p4]) (by simp [sub3BaseL, isZRem3, p5]),
             cardBool_le_sub_three_of_distinct _ p0 p1 p3 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
               (by simp [sub3BaseL, isZRem3, isALadGe3, isCLadGe3, p0])
               (by simp [sub3BaseL, isZRem3, isALadGe3, isCLadGe3, p1])
               (by simp [sub3BaseL, isZRem3, isALadGe3, isCLadGe3, p3])⟩
    | 3 =>
      exact ⟨cardBool_ge_three_of_distinct _ p3 p4 p5 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
               (by simp [sub3BaseL, p3]) (by simp [sub3BaseL, isZRem3, p4]) (by simp [sub3BaseL, isZRem3, p5]),
             cardBool_le_sub_three_of_distinct _ p0 p1 p2 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
               (by simp [sub3BaseL, isZRem3, isALadGe3, isCLadGe3, p0])
               (by simp [sub3BaseL, isZRem3, isALadGe3, isCLadGe3, p1])
               (by simp [sub3BaseL, isZRem3, isALadGe3, isCLadGe3, p2])⟩
    | 4 =>
      -- Key separator: `C ∪ {3}` contains `{2, 3, 8}` because `k ≥ 3`!
      exact ⟨cardBool_ge_three_of_distinct _ p2 p3 p8 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
               (by simp [sub3BaseL, isC3, p2]) (by simp [sub3BaseL, p3])
               (by simp [sub3BaseL, isC3, isCLadGe3, p8]; omega),
             cardBool_le_sub_three_of_distinct _ p0 p1 p4 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
               (by simp [sub3BaseL, isC3, isCLadGe3, p0])
               (by simp [sub3BaseL, isC3, isCLadGe3, p1])
               (by simp [sub3BaseL, isC3, isCLadGe3, p4])⟩
    | 5 =>
      exact ⟨cardBool_ge_three_of_distinct _ p0 p1 p4 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
               (by simp [sub3BaseL, isA3, p0]) (by simp [sub3BaseL, isB3, p1]) (by simp [sub3BaseL, p4]),
             cardBool_le_sub_three_of_distinct _ p2 p3 p5 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
               (by simp [sub3BaseL, isA3, isB3, isALadGe3, isBLadLt3, p2])
               (by simp [sub3BaseL, isA3, isB3, isALadGe3, isBLadLt3, p3])
               (by simp [sub3BaseL, isA3, isB3, isALadGe3, isBLadLt3, p5])⟩
    | 6 =>
      exact ⟨cardBool_ge_three_of_distinct _ p0 p1 p2 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
               (by simp [sub3BaseL, isA3, p0]) (by simp [sub3BaseL, isB3, p1]) (by simp [sub3BaseL, isC3, p2]),
             cardBool_le_sub_three_of_distinct _ p3 p4 pO (hne _ _ (by dsimp [p3, p4]; omega)) (hne _ _ (by dsimp [p3, pO]; omega)) (hne _ _ (by dsimp [p4, pO]; omega))
               (by simp [sub3BaseL, isA3, isB3, isC3, isALadGe3, isBLadLt3, isCLadGe3, p3])
               (by simp [sub3BaseL, isA3, isB3, isC3, isALadGe3, isBLadLt3, isCLadGe3, p4])
               (by simp [sub3BaseL, isA3, isB3, isC3, isALadGe3, isBLadLt3, isCLadGe3, pO]; omega)⟩
    | 7 =>
      exact ⟨cardBool_ge_three_of_distinct _ p0 p1 p3 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
               (by simp [sub3BaseL, isA3, p0]) (by simp [sub3BaseL, isB3, p1]) (by simp [sub3BaseL, p3]),
             cardBool_le_sub_three_of_distinct _ p2 p4 pO (hne _ _ (by dsimp [p2, p4]; omega)) (hne _ _ (by dsimp [p2, pO]; omega)) (hne _ _ (by dsimp [p4, pO]; omega))
               (by simp [sub3BaseL, isA3, isB3, isALadGe3, isBLadLt3, p2])
               (by simp [sub3BaseL, isA3, isB3, isALadGe3, isBLadLt3, p4])
               (by simp [sub3BaseL, isA3, isB3, isALadGe3, isBLadLt3, pO]; omega)⟩
    | 8 =>
      exact ⟨cardBool_ge_three_of_distinct _ p0 p2 p3 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
               (by simp [sub3BaseL, isA3, p0]) (by simp [sub3BaseL, isC3, p2]) (by simp [sub3BaseL, p3]),
             cardBool_le_sub_three_of_distinct _ p1 p4 pO (hne _ _ (by dsimp [p1, p4]; omega)) (hne _ _ (by dsimp [p1, pO]; omega)) (hne _ _ (by dsimp [p4, pO]; omega))
               (by simp [sub3BaseL, isA3, isC3, isALadGe3, isCLadGe3, p1])
               (by simp [sub3BaseL, isA3, isC3, isALadGe3, isCLadGe3, p4])
               (by simp [sub3BaseL, isA3, isC3, isALadGe3, isCLadGe3, pO]; omega)⟩
    | 9 =>
      exact ⟨cardBool_ge_three_of_distinct _ p1 p2 p3 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
               (by simp [sub3BaseL, isB3, p1]) (by simp [sub3BaseL, isC3, p2]) (by simp [sub3BaseL, p3]),
             cardBool_le_sub_three_of_distinct _ p0 p4 pO (hne _ _ (by dsimp [p0, p4]; omega)) (hne _ _ (by dsimp [p0, pO]; omega)) (hne _ _ (by dsimp [p4, pO]; omega))
               (by simp [sub3BaseL, isB3, isC3, isBLadLt3, isCLadGe3, p0])
               (by simp [sub3BaseL, isB3, isC3, isBLadLt3, isCLadGe3, p4])
               (by simp [sub3BaseL, isB3, isC3, isBLadLt3, isCLadGe3, pO]; omega)⟩
    | m + 10 => omega
  · -- `sub3StepAL t`: contains `{1, 2, 3}`, excludes `{0, 6, O}`
    exact ⟨cardBool_ge_three_of_distinct _ p1 p2 p3 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
             (by simp [sub3StepAL, isBPre3, p1]) (by simp [sub3StepAL, isC3, p2]) (by simp [sub3StepAL, p3]),
           cardBool_le_sub_three_of_distinct _ p0 p6 pO (hne _ _ (by dsimp [p0, p6]; omega)) (hne _ _ (by dsimp [p0, pO]; omega)) (hne _ _ (by dsimp [p6, pO]; omega))
             (by simp [sub3StepAL, isALadGe3, isBPre3, isBLadLt3, isC3, isCLadGe3, p0])
             (by simp [sub3StepAL, isALadGe3, isBPre3, isBLadLt3, isC3, isCLadGe3, p6])
             (by simp [sub3StepAL, isALadGe3, isBPre3, isBLadLt3, isC3, isCLadGe3, pO]; omega)⟩
  · -- `sub3StepBL t`: contains `{1, 4, 5}`, excludes `{0, 2, 3}`
    exact ⟨cardBool_ge_three_of_distinct _ p1 p4 p5 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
             (by simp [sub3StepBL, isBPre3, p1]) (by simp [sub3StepBL, isZRem3, p4]) (by simp [sub3StepBL, isZRem3, p5]),
           cardBool_le_sub_three_of_distinct _ p0 p2 p3 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
             (by simp [sub3StepBL, isZRem3, isALadGe3, isCLadGe3, isBPre3, isBLadLt3, p0])
             (by simp [sub3StepBL, isZRem3, isALadGe3, isCLadGe3, isBPre3, isBLadLt3, p2])
             (by simp [sub3StepBL, isZRem3, isALadGe3, isCLadGe3, isBPre3, isBLadLt3, p3])⟩
  · -- `sub3StepCL t`: contains `{0, 1, 3}`, excludes `{2, 8, O}`
    exact ⟨cardBool_ge_three_of_distinct _ p0 p1 p3 (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega)) (hne _ _ (by dsimp [p0, p1, p2, p3, p4, p5, p6, p8, pO]; omega))
             (by simp [sub3StepCL, isA3, p0]) (by simp [sub3StepCL, isBPre3, p1]) (by simp [sub3StepCL, p3]),
           cardBool_le_sub_three_of_distinct _ p2 p8 pO (hne _ _ (by dsimp [p2, p8]; omega)) (hne _ _ (by dsimp [p2, pO]; omega)) (hne _ _ (by dsimp [p8, pO]; omega))
             (by simp [sub3StepCL, isA3, isALadGe3, isBPre3, isBLadLt3, isCLadGe3, p2])
             (by simp [sub3StepCL, isA3, isALadGe3, isBPre3, isBLadLt3, isCLadGe3, p8])
             (by simp [sub3StepCL, isA3, isALadGe3, isBPre3, isBLadLt3, isCLadGe3, pO]; omega)⟩

private theorem exists_mem_of_coeffOf_pos {P : Nat}
    (L : List (Nat × (Fin P → Bool))) (Y : Fin P → Bool)
    (hpos : 0 < coeffOf subsetEqBool L Y) :
    ∃ e ∈ L, e.2 = Y := by
  induction L with
  | nil => simp [coeffOf] at hpos
  | cons hd tl ih =>
    rcases hd with ⟨c, Z⟩
    unfold coeffOf at hpos
    cases h : subsetEqBool Z Y
    · rw [h] at hpos; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
      rcases ih hpos with ⟨e, he, hY⟩
      exact ⟨e, .tail _ he, hY⟩
    · exact ⟨(c, Z), .head tl, (subsetEqBool_eq_true_iff _ _).mp h⟩

/-- **Main Separation Theorem:** For EVERY `k ≥ 3` (`N ≥ 9`), `k24_2ladder_G1` and `k24_3ladder_G1`
    are `S_{N+1}`-inequivalent (even up to arbitrary positive scaling). -/
theorem k24_2ladder_ne_3ladder (k : Nat) (hk : 3 ≤ k) :
    ¬ ScaledPermEquiv (physNetCoeff2 k) (physNetCoeff3 k) := by
  rintro ⟨c1, c2, π, πinv, hc1, hc2, hL, hR, hev⟩
  let X0 : Fin (6 + k + 1) → Bool := sub2BaseL k ⟨4, by decide⟩
  have hX0_eq : X0 = extendPhys (primSub2 k) := by
    funext p; unfold X0 primSub2 extendPhys consBoolVec initBoolVec sub2BaseL
    refine Fin.lastCases ?_ ?_ p
    · rw [Fin.lastCases_last]
      change ((6 + k == 2) || (6 + k == 3)) = false
      simp <;> omega
    · intro i; simp
  have hcardX0 : cardBool X0 = 2 := by
    unfold cardBool
    have hpt : ∀ p : Fin (6 + k + 1),
        (if X0 p then 1 else 0) =
          (if p == ⟨2, by omega⟩ then 1 else 0) + (if p == ⟨3, by omega⟩ then 1 else 0) := by
      intro ⟨pv, hpv⟩
      unfold X0 sub2BaseL
      by_cases h2 : pv = 2
      · subst h2; simp
      · by_cases h3 : pv = 3
        · subst h3; simp
        · simp [Fin.ext_iff, h2, h3]
    rw [sumFin_congr _ _ _ hpt, sumFin_add,
        sumFin_ite_eq ⟨2, by omega⟩ (fun _ => 1), sumFin_ite_eq ⟨3, by omega⟩ (fun _ => 1)]
  let B0 : Fin (6 + k + 1) → Bool := fun q => X0 (π q)
  have hcardB0 : cardBool B0 = 2 := by rw [cardBool_comp_bij π πinv hL hR X0, hcardX0]
  have hEq := scaledPermEquiv_coeff_eq c1 c2 π πinv hL hR hev X0 (by omega) (by omega)
  have hcanonX0 : canonPhys X0 = primSub2 k := by
    rw [hX0_eq]; funext i; unfold canonPhys extendPhys consBoolVec; simp
  rw [hcanonX0, physNetCoeff2_primSub2 k, Int.mul_one] at hEq
  -- Therefore `0 < physNetCoeff3 k (canonPhys B0)`!
  have hQ3_pos : 0 < physNetCoeff3 k (canonPhys B0) := by
    apply Decidable.byContradiction; intro hle
    have hle0 : physNetCoeff3 k (canonPhys B0) ≤ 0 := by omega
    have hmul := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hc2) hle0
    change c1 = c2 * physNetCoeff3 k (canonPhys B0) at hEq
    rw [← hEq] at hmul
    omega
  let Y : Fin (6 + k + 1) → Bool := extendPhys (canonPhys B0)
  have hLpos : 0 < coeffOf subsetEqBool (termsL3 k) Y := by
    change 0 < (coeffOf subsetEqBool (termsL3 k) Y : Int) -
      (coeffOf subsetEqBool (termsR3 k) Y : Int) at hQ3_pos
    omega
  rcases exists_mem_of_coeffOf_pos (termsL3 k) Y hLpos with ⟨e, he, heY⟩
  have hbounds := termsL3_cardBool_bounds k hk e he
  rw [heY] at hbounds
  have hYcard : cardBool Y = 2 ∨ cardBool Y + 2 = 6 + k + 1 := by
    have hEc := extendPhys_canonPhys B0
    dsimp only [Y]; rw [hEc]
    cases B0 (Fin.last (6 + k))
    · left; exact hcardB0
    · right
      change cardBool (fun p => !(B0 p)) + 2 = 6 + k + 1
      rw [← hcardB0]
      exact cardBool_not_add B0
  omega

/-! ## 6. Exact Agreement for `k ≤ 2` (`N ∈ {6, 7, 8}`) — Sharpness of `k ≥ 3` -/

theorem k24_2ladder_eq_3ladder_small (k : Nat) (hk : k ≤ 2) :
    ∀ A : Fin (6 + k) → Bool, physNetCoeff2 k A = physNetCoeff3 k A := by
  have hterms : termsL2 k = termsL3 k ∧ termsR2 k = termsR3 k := by
    have hna : aCount2 k = nA3 k := by unfold aCount2 nA3; omega
    have hnb : bCount2 k = nB3 k := by unfold bCount2 nB3; omega
    have hnc : nC3 k = 0 := by unfold nC3; omega
    have hC3 : isC3 k = fun p => (p.val == 2) := by
      funext p; unfold isC3 isCLadGe3
      simp
      omega
    have hA_eq : ∀ t, isALadGe2 k t = isALadGe3 k t := by
      intro t; funext p; unfold isALadGe2 isALadGe3
      by_cases h6 : 6 ≤ p.val ∧ p.val < 6 + k
      · have hpv : p.val = 6 ∨ p.val = 7 := by omega
        rcases hpv with h | h <;> simp [h]
      · by_cases hlo : 6 ≤ p.val
        · have hhi : ¬ p.val < 6 + k := fun h => h6 ⟨hlo, h⟩
          simp [hhi]
        · simp [hlo]
    have hB_eq : ∀ t, isBLadLt2 k t = isBLadLt3 k t := by
      intro t; funext p; unfold isBLadLt2 isBLadLt3
      by_cases h6 : 6 ≤ p.val ∧ p.val < 6 + k
      · have hpv : p.val = 6 ∨ p.val = 7 := by omega
        rcases hpv with h | h <;> simp [h]
      · by_cases hlo : 6 ≤ p.val
        · have hhi : ¬ p.val < 6 + k := fun h => h6 ⟨hlo, h⟩
          simp [hhi]
        · simp [hlo]
    have hCL0 : ∀ t, isCLadGe3 k t = fun _ => false := by
      intro t; funext p; unfold isCLadGe3; simp; omega
    have hZ_eq : ∀ t, isZRem2 k t = isZRem3 k t := by
      intro t; funext p; unfold isZRem2 isZRem3; rw [hA_eq t, hCL0 t]; simp
    have hBp_eq : ∀ t, isBPre2 k t = isBPre3 k t := by
      intro t; funext p; unfold isBPre2 isBPre3; rw [hB_eq t]
    have hA2_eq : isA2 k = isA3 k := by funext p; unfold isA2 isA3; rw [hA_eq 0]
    have hB2_eq : isB2 k = isB3 k := by funext p; unfold isB2 isB3; rw [hnb, hB_eq (nB3 k)]
    have hBaseL : (fun i : Fin 10 => (w2BaseL i, sub2BaseL k i)) =
        (fun i : Fin 10 => (w3BaseL i, sub3BaseL k i)) := by
      funext ⟨iv, hiv⟩
      have hw : w2BaseL ⟨iv, hiv⟩ = w3BaseL ⟨iv, hiv⟩ := rfl
      refine Prod.ext hw ?_
      funext p
      match iv with
      | 0 | 1 | 2 | 3 => simp [sub2BaseL, sub3BaseL, hZ_eq 0]
      | 4 => simp [sub2BaseL, sub3BaseL, hC3]
      | 5 => simp [sub2BaseL, sub3BaseL, hA2_eq, hB2_eq]
      | 6 => simp [sub2BaseL, sub3BaseL, hA2_eq, hB2_eq, hC3]
      | 7 => simp [sub2BaseL, sub3BaseL, hA2_eq, hB2_eq]
      | 8 => simp [sub2BaseL, sub3BaseL, hA2_eq, hC3]
      | 9 => simp [sub2BaseL, sub3BaseL, hB2_eq, hC3]
      | m + 10 => omega
    have hBaseR : (fun j : Fin 12 => (w2BaseR j, sub2BaseR k j)) =
        (fun j : Fin 12 => (w3BaseR j, sub3BaseR k j)) := by
      funext ⟨jv, hjv⟩
      have hw : w2BaseR ⟨jv, hjv⟩ = w3BaseR ⟨jv, hjv⟩ := rfl
      refine Prod.ext hw ?_
      funext p
      match jv with
      | 0 => simp [sub2BaseR, sub3BaseR, hZ_eq 0]
      | 1 => simp [sub2BaseR, sub3BaseR, hA2_eq]
      | 2 => simp [sub2BaseR, sub3BaseR, hB2_eq]
      | 3 => simp [sub2BaseR, sub3BaseR, hC3]
      | 4 => simp [sub2BaseR, sub3BaseR]
      | 5 => simp [sub2BaseR, sub3BaseR, hA2_eq]
      | 6 => simp [sub2BaseR, sub3BaseR, hB2_eq]
      | 7 => simp [sub2BaseR, sub3BaseR, hA2_eq, hB2_eq]
      | 8 => simp [sub2BaseR, sub3BaseR, hC3]
      | 9 => simp [sub2BaseR, sub3BaseR, hA2_eq, hB2_eq, hC3]
      | 10 => simp [sub2BaseR, sub3BaseR, hA2_eq, hB2_eq, hC3]
      | 11 => simp [sub2BaseR, sub3BaseR, hA2_eq, hB2_eq]
      | m + 12 => omega
    have hlist_cast : ∀ {α : Type} {m n : Nat} (hmn : m = n) (f : Fin m → α) (g : Fin n → α),
        (∀ i : Fin m, f i = g ⟨i.val, by omega⟩) → listOfFin m f = listOfFin n g := by
      intro α m n hmn f g hfg; subst hmn
      have hfun : f = g := funext hfg
      rw [hfun]
    have hSAL : listOfFin (aCount2 k) (fun t => (1, sub2StepAL k t)) =
        listOfFin (nA3 k) (fun t => (1, sub3StepAL k t)) := by
      apply hlist_cast hna; intro t; refine Prod.ext rfl ?_; funext p
      simp [sub2StepAL, sub3StepAL, isZRem2, hA_eq (t.val + 1), hBp_eq t.val, hC3]
    have hSBL : listOfFin (bCount2 k) (fun t => (1, sub2StepBL k t)) =
        listOfFin (nB3 k) (fun t => (1, sub3StepBL k t)) := by
      apply hlist_cast hnb; intro t; refine Prod.ext rfl ?_; funext p
      simp [sub2StepBL, sub3StepBL, hZ_eq (t.val + 1), hBp_eq (t.val + 1)]
    have hSAR : listOfFin (aCount2 k) (fun t => (1, sub2StepAR k t)) =
        listOfFin (nA3 k) (fun t => (1, sub3StepAR k t)) := by
      apply hlist_cast hna; intro t; refine Prod.ext rfl ?_; funext p
      simp [sub2StepAR, sub3StepAR, isZRem2, hA_eq t.val, hBp_eq t.val, hC3]
    have hSBR : listOfFin (bCount2 k) (fun t => (1, sub2StepBR k t)) =
        listOfFin (nB3 k) (fun t => (1, sub3StepBR k t)) := by
      apply hlist_cast hnb; intro t; refine Prod.ext rfl ?_; funext p
      simp [sub2StepBR, sub3StepBR, hZ_eq (t.val + 1), hBp_eq t.val]
    have hnil : ∀ {α : Type} {n : Nat}, n = 0 → ∀ f : Fin n → α, listOfFin n f = [] := by
      intro α n hn f
      subst n
      rfl
    have hSCL : listOfFin (nC3 k) (fun t => (1, sub3StepCL k t)) = [] := hnil hnc _
    have hSCR : listOfFin (nC3 k) (fun t => (1, sub3StepCR k t)) = [] := hnil hnc _
    constructor
    · unfold termsL2 termsL3; rw [hBaseL, hSAL, hSBL, hSCL, List.append_nil]
    · unfold termsR2 termsR3; rw [hBaseR, hSAR, hSBR, hSCR, List.append_nil]
  intro A
  unfold physNetCoeff2 physNetCoeff3
  rw [hterms.1, hterms.2]

end HECK24

end

end Papers.hec_ladder_facets
