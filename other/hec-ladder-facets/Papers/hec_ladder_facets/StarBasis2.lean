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

public import Papers.hec_ladder_facets.StarBasis1

/-!
# StarBasis2

Part of the Lean 4 formalization of `other/hec-ladder-facets` (Hexagon `2612.05294v1`).
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

/-! ## Section 3: Even-parity expansions of weighted stars -/

/-- Predicate on `Fin P` picking the image `{pts i | mask i = true}` of a tuple `pts : Fin r → Fin P`. -/
def tupleMask {P r : Nat} (pts : Fin r → Fin P) (mask : Fin r → Bool) (p : Fin P) : Bool :=
  (sumFin r (fun i => if mask i && (pts i == p) then 1 else 0)) != 0

/-- Local `GF(2)` parity functional on `r`-slot bit patterns `b : Fin r → Bool`. -/
def slotEvenParityNat {r : Nat} (mask b : Fin r → Bool) : Nat :=
  (sumFin r (fun i => if mask i && b i then 1 else 0)) % 2

/-- Auxiliary definition `slotEvenParityInt` in `StarBasis2`. -/
def slotEvenParityInt {r : Nat} (mask b : Fin r → Bool) : Int :=
  Int.ofNat (slotEvenParityNat mask b)

theorem cardBool_tupleMask_and {P r : Nat} (pts : Fin r → Fin P)
    (hinj : ∀ i j : Fin r, pts i = pts j → i = j)
    (mask : Fin r → Bool) (X : Fin P → Bool) :
    cardBool (fun p => tupleMask pts mask p && X p) =
      sumFin r (fun i => if mask i && X (pts i) then 1 else 0) := by
  have hle1 : ∀ (m : Nat) (pts' : Fin m → Fin P),
      (∀ i j : Fin m, pts' i = pts' j → i = j) →
      ∀ (mask' : Fin m → Bool) (p : Fin P),
      sumFin m (fun i => if mask' i && (pts' i == p) then 1 else 0) ≤ 1 := by
    intro m; induction m with
    | zero => intro _ _ _ _; simp [sumFin]
    | succ n ih =>
      intro pts' hinj' mask' p; simp only [sumFin]
      by_cases hlast : pts' (Fin.last n) = p
      · have h0 : sumFin n (fun i : Fin n => if mask' i.castSucc && (pts' i.castSucc == p) then 1 else 0) = 0 := by
          have hz : ∀ t, sumFin t (fun _ => 0) = 0 := fun t => by
            induction t with | zero => rfl | succ t' iht => simp [sumFin, iht]
          refine Eq.trans ?_ (hz n)
          apply sumFin_congr; intro i
          have hne : pts' i.castSucc ≠ p := fun h =>
            Nat.ne_of_lt i.isLt (congrArg Fin.val (hinj' i.castSucc (Fin.last n) (h.trans hlast.symm)))
          simp [beq_false_of_ne hne]
        rw [h0]; cases mask' (Fin.last n) <;> simp [hlast]
      · simp only [beq_false_of_ne hlast, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih (fun i => pts' i.castSucc)
          (fun i j h => Fin.ext (by simpa using congrArg Fin.val (hinj' i.castSucc j.castSucc h)))
          (fun i => mask' i.castSucc) p
  have hpt : ∀ p : Fin P,
      (if tupleMask pts mask p && X p then 1 else 0) =
        (if X p then sumFin r (fun i => if mask i && (pts i == p) then 1 else 0) else 0) := by
    intro p; unfold tupleMask
    have hb := hle1 r pts hinj mask p
    cases X p
    · simp
    · generalize sumFin r (fun i => if mask i && (pts i == p) then 1 else 0) = s at hb
      have hs : s = 0 ∨ s = 1 := by omega
      rcases hs with rfl | rfl <;> rfl
  unfold cardBool
  rw [sumFin_congr P _ _ hpt]
  have hsum : ∀ (m : Nat) (pts' : Fin m → Fin P) (mask' : Fin m → Bool),
      sumFin P (fun p => if X p then sumFin m (fun i => if mask' i && (pts' i == p) then 1 else 0) else 0) =
        sumFin m (fun i => if mask' i && X (pts' i) then 1 else 0) := by
    intro m; induction m with
    | zero =>
      intro _ _; simp only [sumFin]
      have hz : ∀ t, sumFin t (fun _ => 0) = 0 := fun t => by
        induction t with | zero => rfl | succ t' iht => simp [sumFin, iht]
      simpa using hz P
    | succ n ih =>
      intro pts' mask'
      have hsp : sumFin P (fun p => if X p then sumFin (n + 1) (fun i => if mask' i && (pts' i == p) then 1 else 0) else 0) =
          sumFin P (fun p =>
            (if X p then sumFin n (fun i => if mask' i.castSucc && (pts' i.castSucc == p) then 1 else 0) else 0) +
            (if p == pts' (Fin.last n) then (if mask' (Fin.last n) && X p then 1 else 0) else 0)) := by
        apply sumFin_congr; intro p; simp only [sumFin]
        by_cases hp : pts' (Fin.last n) = p
        · subst hp; cases X (pts' (Fin.last n)) <;> cases mask' (Fin.last n) <;> simp
        · have hne : p ≠ pts' (Fin.last n) := fun h => hp h.symm
          cases X p <;> simp [beq_false_of_ne hp, beq_false_of_ne hne]
      rw [hsp, sumFin_add_nat, ih (fun i => pts' i.castSucc) (fun i => mask' i.castSucc),
          sumFin_ite_eq (pts' (Fin.last n))]
      rfl
  exact hsum r pts mask

theorem inj_of_strictMono {P r : Nat} {pts : Fin r → Fin P}
    (hinc : ∀ i j : Fin r, i.val < j.val → (pts i).val < (pts j).val) :
    ∀ i j : Fin r, pts i = pts j → i = j := by
  intro i j heq
  by_cases hij : i = j
  · exact hij
  · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hv with hlt | hgt
    · have := hinc i j hlt; rw [heq] at this; omega
    · have := hinc j i hgt; rw [heq] at this; omega

/-- Weighted sum of pairwise `xor` distances `boolDist (b i) (b j)` over `0 ≤ i < j < r`. -/
def slotPairsSum (r : Nat) (wPair : Fin r → Fin r → Int) (b : Fin r → Bool) : Int :=
  sumFinW r (fun i => sumFinW r (fun j =>
    if decide (i.val < j.val) then wPair i j * Int.ofNat (boolDist (b i) (b j)) else 0))

theorem evalPhys_slotPairsSum_eq_zero {N r : Nat}
    (D : (Fin N → Bool) → Int)
    (hbell : ∀ u v : Fin (N + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (pts : Fin r → Fin (N + 1))
    (hinc : ∀ i j : Fin r, i.val < j.val → (pts i).val < (pts j).val)
    (wPair : Fin r → Fin r → Int) :
    evalPhys D (fun X => slotPairsSum r wPair (fun i => X (pts i))) = 0 := by
  have evalPhys_add {N : Nat} (D : (Fin N → Bool) → Int) (S1 S2 : (Fin (N + 1) → Bool) → Int) :
      evalPhys D (fun X => S1 X + S2 X) = evalPhys D S1 + evalPhys D S2 := by
    unfold evalPhys
    rw [sumBoolVec_congr (fun A => Int.mul_add (D A) (S1 (extendPhys A)) (S2 (extendPhys A)))]
    exact sumBoolVec_add _ _
  have evalPhys_sumFinW {N m : Nat} (D : (Fin N → Bool) → Int)
      (F : Fin m → (Fin (N + 1) → Bool) → Int) :
      evalPhys D (fun X => sumFinW m (fun i => F i X)) =
        sumFinW m (fun i => evalPhys D (F i)) := by
    have evalPhys_zero {N : Nat} (D : (Fin N → Bool) → Int) :
        evalPhys D (fun _ => 0) = 0 := by
      have sumBoolVec_zero (N : Nat) : sumBoolVec N (fun _ => 0) = 0 := by
        induction N with
        | zero => rfl
        | succ n ih => simp [sumBoolVec, ih]
      unfold evalPhys
      rw [sumBoolVec_congr (fun _ => Int.mul_zero _)]
      exact sumBoolVec_zero N
    induction m with
    | zero => exact evalPhys_zero D
    | succ n ih =>
      simp only [sumFinW]
      rw [evalPhys_add, ih (fun i => F i.castSucc)]
  have evalPhys_zero {N : Nat} (D : (Fin N → Bool) → Int) :
      evalPhys D (fun _ => 0) = 0 := by
    have sumBoolVec_zero (N : Nat) : sumBoolVec N (fun _ => 0) = 0 := by
      induction N with
      | zero => rfl
      | succ n ih => simp [sumBoolVec, ih]
    unfold evalPhys
    rw [sumBoolVec_congr (fun _ => Int.mul_zero _)]
    exact sumBoolVec_zero N
  unfold slotPairsSum
  rw [evalPhys_sumFinW]
  rw [sumFinW_congr r _ (fun _ => (0 : Int))]
  · exact sumFinW_zero r
  · intro i
    rw [evalPhys_sumFinW]
    rw [sumFinW_congr r _ (fun _ => (0 : Int))]
    · exact sumFinW_zero r
    · intro j
      by_cases hlt : i.val < j.val
      · simp only [decide_eq_true hlt, ↓reduceIte]
        have hne : pts i ≠ pts j := fun h => Nat.ne_of_lt (hinc i j hlt) (congrArg Fin.val h)
        rw [evalPhys_smul, hbell (pts i) (pts j) hne, Int.mul_zero]
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        exact evalPhys_zero D

/-- Even-parity identity for a four-arm unit star: `2 * S_{K_4}(b) = ∑_{i<j} boolDist(b_i, b_j) - W_4(b)`. -/
theorem slotK4_identity :
    ∀ b0 b1 b2 b3 : Bool,
      let b : Fin 4 → Bool := fun i =>
        if i.val == 0 then b0 else if i.val == 1 then b1 else if i.val == 2 then b2 else b3
      2 * Int.ofNat (slotStarEntropy (fun _ => 1) b) =
        slotPairsSum 4 (fun _ _ => 1) b - slotEvenParityInt (fun _ => true) b := by
  decide

/-- Even-parity identity for a `(2, 1, 1, 1, 1)` five-arm weighted star. -/
theorem slotFlower5_identity :
    ∀ (hIdx : Fin 5) (b0 b1 b2 b3 b4 : Bool),
      let b : Fin 5 → Bool := fun i =>
        if i.val == 0 then b0 else if i.val == 1 then b1 else if i.val == 2 then b2
        else if i.val == 3 then b3 else b4
      4 * Int.ofNat (slotStarEntropy (flower5SlotW hIdx) b) =
        slotPairsSum 5 (fun i j => if i == hIdx || j == hIdx then 3 else 1) b -
        sumFinW 5 (fun q => (if q == hIdx then (-1 : Int) else 1) *
                            slotEvenParityInt (fun t => t != q) b) := by
  decide

/-- Slot weights `(3, 1, 1, 1, 1, 1)` for a six-arm weighted star with heavy slot `hIdx : Fin 6`. -/
def flower6SlotW (hIdx : Fin 6) (i : Fin 6) : Nat :=
  if i == hIdx then 3 else 1

/-! ### General `2p ≥ 6` Flower Expansion via Recursive `GF(2)` Pair-Products (`prodXorTerms`) -/

/-- Recursive expansion of `∏_{q ∈ l} (1 - χ_{h, q}(X))` into signed even-cardinality subsets `S ⊆ {h} ∪ l`,
    separating the top full-product subset `( (-1)^{|l|}, fullXor h l )` from all strictly smaller subsets! -/
def fullXor {P : Nat} (h : Fin P) : List (Fin P) → (Fin P → Bool)
  | [] => fun _ => false
  | q :: qs => fun p => xor (fullXor h qs p) (p == h || p == q)

/-- Auxiliary definition `lowerXorTerms` in `StarBasis2`. -/
def lowerXorTerms {P : Nat} (h : Fin P) : List (Fin P) → List (Int × (Fin P → Bool))
  | [] => []
  | q :: qs =>
      let prev := lowerXorTerms h qs
      let topSign : Int := if qs.length % 2 == 0 then 1 else -1
      (topSign, fullXor h qs) ::
        (prev ++ prev.map (fun e => (-e.1, fun p => xor (e.2 p) (p == h || p == q))))

/-- Auxiliary definition `evalSignedChi` in `StarBasis2`. -/
def evalSignedChi {P : Nat} (X : Fin P → Bool) : List (Int × (Fin P → Bool)) → Int
  | [] => 0
  | (c, S) :: tl => c * (1 - 2 * evenParityInt S X) + evalSignedChi X tl

/-- Auxiliary definition `evalSignedEvenParity` in `StarBasis2`. -/
def evalSignedEvenParity {P : Nat} (X : Fin P → Bool) : List (Int × (Fin P → Bool)) → Int
  | [] => 0
  | (c, S) :: tl => (-c) * evenParityInt S X + evalSignedEvenParity X tl

/-- Inductive step for `|M| = 2p ≥ 6`: vanishing on `wFlower M h` and all smaller even parity functionals forces vanishing on `evenParityInt M`. -/
theorem evalPhys_evenParity_flower2p_step {N : Nat}
    (D : (Fin N → Bool) → Int)
    (hbell : ∀ u v : Fin (N + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (M : Fin (N + 1) → Bool) (h : Fin (N + 1))
    (hM : M h = true) (hcard6 : 6 ≤ cardBool M) (heven : cardBool M % 2 = 0)
    (hflower0 : evalPhys D (fun X => Int.ofNat (starEntropy (wFlower M h) X)) = 0)
    (hIH : ∀ S : Fin (N + 1) → Bool, 2 ≤ cardBool S → cardBool S < cardBool M → cardBool S % 2 = 0 →
      evalPhys D (evenParityInt S) = 0) :
    evalPhys D (evenParityInt M) = 0 := by
  have evalPhys_add {N : Nat} (D : (Fin N → Bool) → Int) (S1 S2 : (Fin (N + 1) → Bool) → Int) :
      evalPhys D (fun X => S1 X + S2 X) = evalPhys D S1 + evalPhys D S2 := by
    unfold evalPhys
    rw [sumBoolVec_congr (fun A => Int.mul_add (D A) (S1 (extendPhys A)) (S2 (extendPhys A)))]
    exact sumBoolVec_add _ _
  have lowerXorTerms_properties {P : Nat} (h : Fin P) (l : List (Fin P))
      (hnodup : List.Pairwise (fun a b => a.val < b.val) l)
      (hnot_in : ∀ q ∈ l, h ≠ q) :
      let topSign : Int := if l.length % 2 == 0 then 1 else -1
      (∀ X : Fin P → Bool,
        topSign * (1 - 2 * evenParityInt (fullXor h l) X) + evalSignedChi X (lowerXorTerms h l) =
          if l.all (fun q => X q != X h) then (2 : Int) ^ l.length else 0) ∧
      (l ≠ [] → topSign + (lowerXorTerms h l).foldr (fun e acc => e.1 + acc) 0 = 0) ∧
      (∀ p : Fin P, fullXor h l p =
        (if p == h then decide (l.length % 2 = 1) else l.any (fun q => q == p))) ∧
      (∀ e ∈ lowerXorTerms h l,
        cardBool e.2 % 2 = 0 ∧
        (∀ p : Fin P, e.2 p = true → p = h ∨ p ∈ l) ∧
        (∃ q ∈ l, e.2 q = false)) := by
    have cardBool_xor_pair_even {P : Nat} {S : Fin P → Bool}
        (hev : cardBool S % 2 = 0) {h q : Fin P} (hne : h ≠ q) :
        cardBool (fun p => xor (S p) (p == h || p == q)) % 2 = 0 := by
      unfold cardBool at hev ⊢
      have hpt : ∀ p : Fin P,
          (if xor (S p) (p == h || p == q) then 1 else 0) +
            2 * (if S p && (p == h || p == q) then 1 else 0) =
          (if S p then 1 else 0) + (if p == h then 1 else 0) + (if p == q then 1 else 0) := by
        intro p
        by_cases hp1 : p = h
        · subst hp1; simp [beq_false_of_ne hne]; cases S p <;> rfl
        · by_cases hp2 : p = q
          · subst hp2; simp [beq_false_of_ne hne.symm]; cases S p <;> rfl
          · simp [beq_false_of_ne hp1, beq_false_of_ne hp2]
      have hsum1 := sumFin_congr P _ _ hpt
      have hmul2 : ∀ (m : Nat) (f : Fin m → Nat), sumFin m (fun p => 2 * f p) = 2 * sumFin m f := by
        intro m f; induction m with
        | zero => rfl
        | succ n ih => simp [sumFin, ih (fun i => f i.castSucc)]; omega
      rw [sumFin_add_nat, hmul2, sumFin_add_nat, sumFin_add_nat,
          sumFin_ite_eq h (fun _ => 1), sumFin_ite_eq q (fun _ => 1)] at hsum1
      dsimp only at hev hsum1 ⊢
      omega
    have chi_xor_pair {P : Nat} (S : Fin P → Bool) {h q : Fin P} (hne : h ≠ q)
        (X : Fin P → Bool) :
        (1 - 2 * evenParityInt (fun p => xor (S p) (p == h || p == q)) X) =
          (1 - 2 * evenParityInt S X) * (if X h == X q then 1 else -1) := by
      have hmod : (cardBool (fun p => xor (S p) (p == h || p == q) && X p)) % 2 =
          (cardBool (fun p => S p && X p) + (if xor (X h) (X q) then 1 else 0)) % 2 := by
        unfold cardBool
        have hpt : ∀ p : Fin P,
            (if xor (S p) (p == h || p == q) && X p then 1 else 0) +
              2 * (if S p && (p == h || p == q) && X p then 1 else 0) =
            (if S p && X p then 1 else 0) +
              (if p == h then (if X p then 1 else 0) else 0) +
              (if p == q then (if X p then 1 else 0) else 0) := by
          intro p
          by_cases hp1 : p = h
          · subst hp1; simp [beq_false_of_ne hne]; cases S p <;> cases X p <;> rfl
          · by_cases hp2 : p = q
            · subst hp2; simp [beq_false_of_ne hne.symm]; cases S p <;> cases X p <;> rfl
            · simp [beq_false_of_ne hp1, beq_false_of_ne hp2]
        have hsum1 := sumFin_congr P _ _ hpt
        have hmul2 : ∀ (m : Nat) (f : Fin m → Nat), sumFin m (fun p => 2 * f p) = 2 * sumFin m f := by
          intro m f; induction m with
          | zero => rfl
          | succ n ih => simp [sumFin, ih (fun i => f i.castSucc)]; omega
        rw [sumFin_add_nat, hmul2] at hsum1
        rw [sumFin_add_nat, sumFin_add_nat, sumFin_ite_eq h, sumFin_ite_eq q] at hsum1
        dsimp only at hsum1 ⊢
        cases hxh : X h <;> cases hxq : X q <;> simp [hxh, hxq] at hsum1 ⊢ <;> omega
      unfold evenParityInt evenParityNat
      rw [hmod]
      let s := cardBool (fun p => S p && X p) % 2
      have hs : s = 0 ∨ s = 1 := by omega
      cases hxh : X h <;> cases hxq : X q <;> simp <;> omega
    induction l with
    | nil =>
      refine ⟨?_, fun hne => absurd rfl hne, ?_, fun _ hmem => nomatch hmem⟩
      · intro X
        simp [lowerXorTerms, evalSignedChi, fullXor, evenParityInt, evenParityNat, cardBool]
        have hz : ∀ t, sumFin t (fun _ => 0) = 0 := fun t => by
          induction t with | zero => rfl | succ t' iht => simp [sumFin, iht]
        simp [hz P]
      · intro p; simp [fullXor]
    | cons q qs ih =>
      rcases List.pairwise_cons.mp hnodup with ⟨hq_lt, hpw_qs⟩
      have hhq : h ≠ q := hnot_in q (.head qs)
      have hnot_qs : ∀ x ∈ qs, h ≠ x := fun x hx => hnot_in x (.tail q hx)
      have hq_not_qs : ∀ x ∈ qs, q ≠ x := fun x hx heq => Nat.ne_of_lt (hq_lt x hx) (congrArg Fin.val heq)
      rcases ih hpw_qs hnot_qs with ⟨hprod_qs, hsum_qs, hfull_qs, hlow_qs⟩
      let prevSign : Int := if qs.length % 2 == 0 then 1 else -1
      have htop_rel : (if (q :: qs).length % 2 == 0 then (1 : Int) else -1) = -prevSign := by
        dsimp only [prevSign, List.length]
        by_cases hev : qs.length % 2 = 0
        · have hodd : (qs.length + 1) % 2 = 1 := by omega
          simp [hev, hodd]
        · have hev1 : (qs.length + 1) % 2 = 0 := by omega
          simp [hev, hev1]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro X
        have heval_app : ∀ L1 L2 : List (Int × (Fin P → Bool)),
            evalSignedChi X (L1 ++ L2) = evalSignedChi X L1 + evalSignedChi X L2 := by
          intro L1 L2; induction L1 with
          | nil => simp [evalSignedChi]
          | cons a tl1 iha => simp [evalSignedChi, iha, Int.add_assoc]
        have heval_map : ∀ L : List (Int × (Fin P → Bool)),
            evalSignedChi X (L.map (fun e => (-e.1, fun p => xor (e.2 p) (p == h || p == q)))) =
              -(if X h == X q then 1 else -1) * evalSignedChi X L := by
          intro L; induction L with
          | nil => simp [evalSignedChi]
          | cons a tl1 iha =>
            rcases a with ⟨c, S⟩
            simp only [List.map, evalSignedChi, chi_xor_pair S hhq X, iha]
            cases (X h == X q) <;> simp [Int.neg_mul, Int.mul_neg] <;> omega
        rw [htop_rel]
        simp only [lowerXorTerms, evalSignedChi, heval_app, heval_map, fullXor,
                   chi_xor_pair (fullXor h qs) hhq X]
        have hfactor :
            (-prevSign) * ((1 - 2 * evenParityInt (fullXor h qs) X) * (if X h == X q then 1 else -1)) +
            (prevSign * (1 - 2 * evenParityInt (fullXor h qs) X) +
             (evalSignedChi X (lowerXorTerms h qs) +
              -(if X h == X q then 1 else -1) * evalSignedChi X (lowerXorTerms h qs))) =
            (1 - (if X h == X q then (1 : Int) else -1)) *
            (prevSign * (1 - 2 * evenParityInt (fullXor h qs) X) + evalSignedChi X (lowerXorTerms h qs)) := by
          cases (X h == X q) <;> simp [Int.neg_mul, Int.mul_neg] <;> omega
        rw [hfactor, hprod_qs X]
        simp only [List.all_cons, List.length]
        have hbool : ∀ (b1 b2 b3 : Bool) (n : Nat),
            ((1 - if b2 == b1 then (1 : Int) else -1) * if b3 then (2 : Int) ^ n else 0) =
              if (b1 != b2 && b3) then (2 : Int) ^ (n + 1) else 0 := by
          intro b1 b2 b3 n
          cases b1 <;> cases b2 <;> cases b3 <;> simp [Int.pow_succ] <;> omega
        exact hbool (X q) (X h) (qs.all fun q' => X q' != X h) qs.length
      · intro _
        have hfold_app : ∀ L1 L2 : List (Int × (Fin P → Bool)),
            (L1 ++ L2).foldr (fun e acc => e.1 + acc) 0 =
              L1.foldr (fun e acc => e.1 + acc) 0 + L2.foldr (fun e acc => e.1 + acc) 0 := by
          intro L1 L2; induction L1 with
          | nil => simp
          | cons a tl1 iha => simp [iha]; omega
        have hfold_map : ∀ L : List (Int × (Fin P → Bool)),
            (L.map (fun e => (-e.1, fun p => xor (e.2 p) (p == h || p == q)))).foldr (fun e acc => e.1 + acc) 0 =
              -(L.foldr (fun e acc => e.1 + acc) 0) := by
          intro L; induction L with
          | nil => rfl
          | cons a tl1 iha => simp [iha]; omega
        rw [htop_rel]
        simp only [lowerXorTerms, List.foldr, hfold_app, hfold_map]
        omega
      · intro p
        simp only [fullXor, hfull_qs p, List.length, List.any_cons]
        by_cases hph : p = h
        · subst hph
          simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
          by_cases hod : qs.length % 2 = 1
          · have hn1 : ¬ ((qs.length + 1) % 2 = 1) := by omega
            simp [hod, hn1]
          · have h1 : (qs.length + 1) % 2 = 1 := by omega
            simp [hod, h1]
        · have hphf : (p == h) = false := beq_false_of_ne hph
          simp only [hphf, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          by_cases hpq : p = q
          · subst hpq
            have hanyf : qs.any (fun x => x == p) = false := by
              apply Bool.eq_false_iff.mpr; intro ha
              rcases List.any_eq_true.mp ha with ⟨x, hx, hbeq⟩
              exact hq_not_qs x hx (eq_of_beq hbeq).symm
            simp [hanyf]
          · have hqpf : (q == p) = false := beq_false_of_ne (fun h => hpq h.symm)
            simp [beq_false_of_ne hpq, hqpf]
      · intro e he
        simp only [lowerXorTerms, List.mem_cons, List.mem_append, List.mem_map] at he
        have hfull_even : cardBool (fullXor h qs) % 2 = 0 := by
          have hrec : ∀ (l' : List (Fin P)), (∀ x ∈ l', h ≠ x) → cardBool (fullXor h l') % 2 = 0 := by
            intro l'; induction l' with
            | nil =>
              intro _; unfold fullXor cardBool
              have hz : ∀ t, sumFin t (fun _ => 0) = 0 := fun t => by
                induction t with | zero => rfl | succ t' iht => simp [sumFin, iht]
              simp [hz P]
            | cons x xs ihx =>
              intro hhx
              exact cardBool_xor_pair_even (ihx (fun y hy => hhx y (.tail x hy))) (hhx x (.head xs))
          exact hrec qs hnot_qs
        rcases he with he_top | he_prev | ⟨e0, he0, he_eq⟩
        · rw [he_top]; dsimp only
          refine ⟨hfull_even, ?_, ⟨q, .head qs, ?_⟩⟩
          · intro p hp
            rw [hfull_qs p] at hp
            by_cases hph : p = h
            · exact Or.inl hph
            · simp only [beq_false_of_ne hph, Bool.false_eq_true, ↓reduceIte] at hp
              rcases List.any_eq_true.mp hp with ⟨x, hx, hxp⟩
              exact Or.inr (.tail q (by rw [← eq_of_beq hxp]; exact hx))
          · rw [hfull_qs q]
            have hqh : (q == h) = false := beq_false_of_ne hhq.symm
            simp only [hqh, Bool.false_eq_true, ↓reduceIte]
            apply Bool.eq_false_iff.mpr; intro ha
            rcases List.any_eq_true.mp ha with ⟨x, hx, hxq⟩
            exact hq_not_qs x hx (eq_of_beq hxq).symm
        · rcases hlow_qs e he_prev with ⟨hev0, hsub0, ⟨q0, hq0_in, hq0_f⟩⟩
          refine ⟨hev0, fun p hp => ?_, ⟨q0, .tail q hq0_in, hq0_f⟩⟩
          rcases hsub0 p hp with rfl | hmem_qs
          · exact Or.inl rfl
          · exact Or.inr (.tail q hmem_qs)
        · rw [← he_eq]; dsimp only
          rcases hlow_qs e0 he0 with ⟨hev0, hsub0, ⟨q0, hq0_in, hq0_f⟩⟩
          refine ⟨cardBool_xor_pair_even hev0 hhq, ?_, ⟨q0, .tail q hq0_in, ?_⟩⟩
          · intro p hp
            by_cases hph : p = h
            · exact Or.inl hph
            · by_cases hpq : p = q
              · exact Or.inr (by subst hpq; exact .head qs)
              · simp only [beq_false_of_ne hph, beq_false_of_ne hpq, Bool.or_false, Bool.xor_false] at hp
                rcases hsub0 p hp with rfl | hm
                · exact Or.inl rfl
                · exact Or.inr (.tail q hm)
          · have hq0h : (q0 == h) = false := beq_false_of_ne (hnot_qs q0 hq0_in).symm
            have hq0q : (q0 == q) = false := beq_false_of_ne (hq_not_qs q0 hq0_in).symm
            simp [hq0_f, hq0h, hq0q]
  have evalPhys_sumFinW {N m : Nat} (D : (Fin N → Bool) → Int)
      (F : Fin m → (Fin (N + 1) → Bool) → Int) :
      evalPhys D (fun X => sumFinW m (fun i => F i X)) =
        sumFinW m (fun i => evalPhys D (F i)) := by
    have evalPhys_zero {N : Nat} (D : (Fin N → Bool) → Int) :
        evalPhys D (fun _ => 0) = 0 := by
      have sumBoolVec_zero (N : Nat) : sumBoolVec N (fun _ => 0) = 0 := by
        induction N with
        | zero => rfl
        | succ n ih => simp [sumBoolVec, ih]
      unfold evalPhys
      rw [sumBoolVec_congr (fun _ => Int.mul_zero _)]
      exact sumBoolVec_zero N
    induction m with
    | zero => exact evalPhys_zero D
    | succ n ih =>
      simp only [sumFinW]
      rw [evalPhys_add, ih (fun i => F i.castSucc)]
  have evalPhys_zero {N : Nat} (D : (Fin N → Bool) → Int) :
      evalPhys D (fun _ => 0) = 0 := by
    have sumBoolVec_zero (N : Nat) : sumBoolVec N (fun _ => 0) = 0 := by
      induction N with
      | zero => rfl
      | succ n ih => simp [sumBoolVec, ih]
    unfold evalPhys
    rw [sumBoolVec_congr (fun _ => Int.mul_zero _)]
    exact sumBoolVec_zero N
  let Lpred : Fin (N + 1) → Bool := fun q => M q && (q != h)
  let l : List (Fin (N + 1)) := trueElems Lpred
  have hlen : l.length = cardBool M - 1 := by
    rw [length_trueElems]
    have hsplit : cardBool M = cardBool Lpred + 1 := by
      unfold cardBool Lpred
      have hpt : ∀ p : Fin (N + 1),
          (if M p then 1 else 0) =
            (if M p && (p != h) then 1 else 0) + (if p == h then (if M p then 1 else 0) else 0) := by
        intro p
        by_cases hp : p = h
        · subst hp; simp [hM]
        · simp [beq_false_of_ne hp, bne_iff_ne.mpr hp]
      rw [sumFin_congr (N + 1) _ _ hpt, sumFin_add_nat, sumFin_ite_eq h]
      simp [hM]
    omega
  have hl_odd : l.length % 2 = 1 := by omega
  have hl_ne : l ≠ [] := by intro hnil; rw [hnil, List.length] at hlen; omega
  have hnot_in : ∀ q ∈ l, h ≠ q := by
    intro q hq heq; subst heq
    have hm := (mem_trueElems_iff Lpred h).mp hq
    simp [Lpred] at hm
  rcases lowerXorTerms_properties h l (pairwise_lt_trueElems Lpred) hnot_in with
    ⟨hprod, hcsum, hfull, hlow⟩
  have htopSign : (if l.length % 2 == 0 then (1 : Int) else -1) = -1 := by
    have hn0 : (l.length % 2 == 0) = false := by
      rw [hl_odd]; rfl
    simp [hn0]
  have hfull_eq_M : fullXor h l = M := by
    funext p; rw [hfull p]
    by_cases hph : p = h
    · subst hph; simp [hl_odd, hM]
    · simp only [beq_false_of_ne hph, Bool.false_eq_true, ↓reduceIte]
      by_cases hMp : M p = true
      · rw [hMp]; apply List.any_eq_true.mpr
        refine ⟨p, (mem_trueElems_iff Lpred p).mpr ?_, beq_self_eq_true p⟩
        simp [Lpred, hMp, bne_iff_ne.mpr hph]
      · have hMf : M p = false := Bool.eq_false_iff.mpr hMp
        rw [hMf]; apply Bool.eq_false_iff.mpr; intro ha
        rcases List.any_eq_true.mp ha with ⟨q, hq, hqp⟩
        have hqm := (mem_trueElems_iff Lpred q).mp hq
        rw [eq_of_beq hqp] at hqm
        simp [Lpred, hMf] at hqm
  have hchi_to_ep : ∀ (X : Fin (N + 1) → Bool) (T : List (Int × (Fin (N + 1) → Bool))),
      evalSignedChi X T = T.foldr (fun e acc => e.1 + acc) 0 + 2 * evalSignedEvenParity X T := by
    intro X T; induction T with
    | nil => rfl
    | cons hd tl iht =>
      rcases hd with ⟨c, S⟩
      simp only [evalSignedChi, evalSignedEvenParity, List.foldr, iht]
      rw [Int.mul_sub, Int.mul_one,
          ← Int.mul_assoc c 2 (evenParityInt S X), Int.mul_comm c 2, Int.mul_assoc 2 c (evenParityInt S X),
          Int.mul_add 2 ((-c) * evenParityInt S X), Int.neg_mul, Int.mul_neg]
      omega
  have hall_eq_sep : ∀ X : Fin (N + 1) → Bool,
      l.all (fun q => X q != X h) = isSeparating M h X := by
    intro X
    by_cases hs : isSeparating M h X = true
    · rw [hs]; apply List.all_eq_true.mpr; intro q hq
      have hqm := (mem_trueElems_iff Lpred q).mp hq
      simp only [Lpred, Bool.and_eq_true, bne_iff_ne] at hqm
      have hsep_all := allFin_eq_true_iff.mp hs q
      cases hxh : X h <;> cases hxq : X q <;> simp [hqm.1, bne_iff_ne.mpr hqm.2, hxh, hxq] at hsep_all ⊢
    · have hsf : isSeparating M h X = false := Bool.eq_false_iff.mpr hs
      rw [hsf]; apply Bool.eq_false_iff.mpr; intro hall
      apply hs; apply allFin_eq_true_iff.mpr; intro q
      by_cases hMq : M q = true
      · by_cases hqh : q = h
        · subst hqh; simp
        · have hql : q ∈ l := (mem_trueElems_iff Lpred q).mpr (by simp [Lpred, hMq, bne_iff_ne.mpr hqh])
          have hqx := List.all_eq_true.mp hall q hql
          cases hxh : X h <;> cases hxq : X q <;> simp [hxh, hxq, hMq, bne_iff_ne.mpr hqh] at hqx ⊢
      · simp [Bool.eq_false_iff.mpr hMq]
  have hsep_pw : ∀ X : Fin (N + 1) → Bool,
      (2 : Int) ^ (l.length - 1) * (if isSeparating M h X then 1 else 0) =
        evenParityInt M X + evalSignedEvenParity X (lowerXorTerms h l) := by
    intro X
    have hp := hprod X
    rw [htopSign, hfull_eq_M, hchi_to_ep, hall_eq_sep X] at hp
    have hcs := hcsum hl_ne
    rw [htopSign] at hcs
    have hpow : (2 : Int) ^ l.length = 2 * (2 : Int) ^ (l.length - 1) := by
      have hl1 : l.length = (l.length - 1) + 1 := by omega
      conv => lhs; rw [hl1]
      rw [Int.pow_succ, Int.mul_comm]
    rw [hpow] at hp
    cases hsep : isSeparating M h X <;> simp [hsep] at hp ⊢ <;> omega
  have hrhs_bell0 : evalPhys D (fun X => Int.ofNat (sumFin (N + 1)
      (fun q => if (M q && (q != h)) then boolDist (X h) (X q) else 0))) = 0 := by
    have hcast_sum : ∀ (m : Nat) (F : Fin m → (Fin (N + 1) → Bool) → Nat),
        (fun X => Int.ofNat (sumFin m (fun i => F i X))) =
          (fun X => sumFinW m (fun i => Int.ofNat (F i X))) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ n ihn =>
        intro F; funext X; simp only [sumFin, sumFinW, Int.ofNat_eq_natCast, Int.natCast_add]
        have := congrFun (ihn (fun i => F i.castSucc)) X
        simpa [Int.ofNat_eq_natCast] using congrArg (fun z => z + (F (Fin.last n) X : Int)) this
    rw [hcast_sum, evalPhys_sumFinW]
    rw [sumFinW_congr (N + 1) _ (fun _ => (0 : Int))]
    · exact sumFinW_zero (N + 1)
    · intro q
      by_cases hcond : (M q && (q != h)) = true
      · simp only [hcond, ↓reduceIte]
        have hqh : h ≠ q := fun heq => by subst heq; simp at hcond
        exact hbell h q hqh
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
        exact evalPhys_zero D
  have hfl_id : ∀ X : Fin (N + 1) → Bool,
      (2 : Int) ^ (l.length - 2) * Int.ofNat (starEntropy (wFlower M h) X) +
        (evenParityInt M X + evalSignedEvenParity X (lowerXorTerms h l)) =
      (2 : Int) ^ (l.length - 2) * Int.ofNat (sumFin (N + 1)
        (fun q => if (M q && (q != h)) then boolDist (X h) (X q) else 0)) := by
    intro X
    have hst := starEntropy_wFlower_add_two_sep M h hM (by omega) X
    unfold sepFun at hst
    have hst_int := congrArg (fun z : Nat => (2 : Int) ^ (l.length - 2) * Int.ofNat z) hst
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.mul_add] at hst_int
    have h2pow : (2 : Int) ^ (l.length - 2) * ((2 : Nat) * ((if isSeparating M h X then 1 else 0 : Nat) : Int)) =
        (2 : Int) ^ (l.length - 1) * (if isSeparating M h X then 1 else 0) := by
      have hl2 : l.length - 1 = (l.length - 2) + 1 := by omega
      rw [hl2, Int.pow_succ]
      cases isSeparating M h X <;> simp
    rw [h2pow, hsep_pw X] at hst_int
    simpa [Int.ofNat_eq_natCast] using hst_int
  have hlow0 : evalPhys D (fun X => evalSignedEvenParity X (lowerXorTerms h l)) = 0 := by
    have hrec : ∀ (T : List (Int × (Fin (N + 1) → Bool))),
        (∀ e ∈ T, cardBool e.2 % 2 = 0 ∧
                  (∀ p, e.2 p = true → p = h ∨ p ∈ l) ∧
                  (∃ q ∈ l, e.2 q = false)) →
        evalPhys D (fun X => evalSignedEvenParity X T) = 0 := by
      intro T hT; induction T with
      | nil => exact evalPhys_zero D
      | cons hd tl iht =>
        rcases hd with ⟨c, S⟩
        have hhead := hT (c, S) (.head tl)
        dsimp only at hhead
        rcases hhead with ⟨hSev, hSsub, ⟨q0, hq0_in, hq0_f⟩⟩
        have hS_lt : cardBool S < cardBool M := by
          have hMq0 : M q0 = true := by
            have hm := (mem_trueElems_iff Lpred q0).mp hq0_in
            simp [Lpred] at hm; exact hm.1
          have hle_pt : ∀ p : Fin (N + 1),
              (if S p then 1 else 0) + (if p == q0 then 1 else 0) ≤ (if M p then 1 else 0) := by
            intro p
            by_cases hpq0 : p = q0
            · subst hpq0; simp [hq0_f, hMq0]
            · simp only [beq_false_of_ne hpq0]
              by_cases hSp : S p = true
              · have hMp : M p = true := by
                  rcases hSsub p hSp with rfl | hpl
                  · exact hM
                  · have hm := (mem_trueElems_iff Lpred p).mp hpl
                    simp [Lpred] at hm; exact hm.1
                simp [hSp, hMp]
              · simp [Bool.eq_false_iff.mpr hSp]
          have hsum_le : ∀ (m : Nat) (f1 f2 : Fin m → Nat),
              (∀ i, f1 i ≤ f2 i) → sumFin m f1 ≤ sumFin m f2 := by
            intro m; induction m with
            | zero => intro _ _ _; simp [sumFin]
            | succ n ihn =>
              intro f1 f2 h12; simp only [sumFin]
              have := ihn (fun i => f1 i.castSucc) (fun i => f2 i.castSucc) (fun i => h12 i.castSucc)
              have := h12 (Fin.last n)
              omega
          have h1 := hsum_le (N + 1) _ _ hle_pt
          rw [sumFin_add_nat, sumFin_ite_eq q0 (fun _ => 1)] at h1
          change cardBool S + 1 ≤ cardBool M at h1
          omega
        have hDS0 : evalPhys D (evenParityInt S) = 0 := by
          by_cases hS0 : cardBool S = 0
          · have hSf : ∀ p, S p = false := by
              intro p
              by_cases hSp : S p = true
              · exfalso
                have hle_sum : ∀ (m : Nat) (f : Fin m → Nat) (x : Fin m), f x ≤ sumFin m f := by
                  intro m; induction m with
                  | zero => intro _ x; exact Fin.elim0 x
                  | succ m' ihm =>
                    intro f x; simp only [sumFin]; refine Fin.lastCases ?_ ?_ x
                    · omega
                    · intro j; have := ihm (fun k => f k.castSucc) j; omega
                have := hle_sum (N + 1) (fun q => if S q then 1 else 0) p
                unfold cardBool at hS0; simp [hSp] at this; omega
              · exact Bool.eq_false_iff.mpr hSp
            have hep0 : ∀ X, evenParityInt S X = 0 := by
              intro X; unfold evenParityInt evenParityNat cardBool
              have hz : ∀ t, sumFin t (fun _ => 0) = 0 := fun t => by
                induction t with | zero => rfl | succ t' iht => simp [sumFin, iht]
              simp [hSf, hz (N + 1)]
            rw [show evenParityInt S = (fun _ => 0) from funext hep0]
            exact evalPhys_zero D
          · exact hIH S (by omega) hS_lt hSev
        simp only [evalSignedEvenParity]
        rw [evalPhys_add, evalPhys_smul, hDS0, Int.mul_zero, Int.zero_add]
        exact iht (fun e he => hT e (.tail (c, S) he))
    exact hrec (lowerXorTerms h l) hlow
  have heval := congrArg (evalPhys D) (funext hfl_id)
  rw [evalPhys_add, evalPhys_add, evalPhys_smul, evalPhys_smul,
      hflower0, hrhs_bell0, hlow0] at heval
  omega

/-- Lift a 7-party base subset `M0 : Fin 7 → Bool` to `{0, 1, 2, 3, 4, 5, 6 + k} ⊆ Fin (6 + k + 1)`. -/
def liftBasePred (k : Nat) (M0 : Fin 7 → Bool) (p : Fin (6 + k + 1)) : Bool :=
  if h : p.val < 6 then M0 ⟨p.val, by omega⟩
  else if p.val = 6 + k then M0 ⟨6, Nat.le_of_ble_eq_true rfl⟩
  else false

theorem tupleMask_liftBaseParty_eq_liftBasePred (k : Nat) {r : Nat}
    (pts0 : Fin r → Fin 7) (mask : Fin r → Bool) :
    tupleMask (fun i => liftBaseParty k (pts0 i)) mask =
      liftBasePred k (tupleMask pts0 mask) := by
  have fin_beq_val {n : Nat} (a b : Fin n) : (a == b) = (a.val == b.val) := by
    by_cases h : a = b
    · subst h; simp
    · have hv : a.val ≠ b.val := fun hv => h (Fin.ext hv)
      simp [beq_false_of_ne h, beq_false_of_ne hv]
  funext ⟨pv, hpv⟩
  unfold tupleMask liftBasePred
  have hval_lift : ∀ q : Fin 7, (liftBaseParty k q).val = if q.val < 6 then q.val else 6 + k := by
    intro q; unfold liftBaseParty; by_cases hq : q.val < 6 <;> simp [hq]
  by_cases h6 : pv < 6
  · simp only [h6, ↓reduceDIte]
    have hcongr : sumFin r (fun i => if mask i && (liftBaseParty k (pts0 i) == ⟨pv, hpv⟩) then 1 else 0) =
        sumFin r (fun i => if mask i && (pts0 i == ⟨pv, Nat.lt_succ_of_lt h6⟩) then 1 else 0) := by
      apply sumFin_congr; intro i
      rw [fin_beq_val (liftBaseParty k (pts0 i)) ⟨pv, hpv⟩,
          fin_beq_val (pts0 i) ⟨pv, Nat.lt_succ_of_lt h6⟩, hval_lift (pts0 i)]
      dsimp only
      by_cases hi : (pts0 i).val < 6
      · simp [hi]
      · have hne1 : 6 + k ≠ pv := Nat.ne_of_gt (Nat.lt_of_lt_of_le h6 (Nat.le_add_right 6 k))
        have hne2 : (pts0 i).val ≠ pv := Nat.ne_of_gt (Nat.lt_of_lt_of_le h6 (Nat.le_of_not_lt hi))
        simp [hi, beq_false_of_ne hne1, beq_false_of_ne hne2]
    rw [hcongr]
  · simp only [h6, ↓reduceDIte]
    by_cases hO : pv = 6 + k
    · subst hO
      simp only [↓reduceIte]
      have hcongr : sumFin r (fun i => if mask i && (liftBaseParty k (pts0 i) == ⟨6 + k, hpv⟩) then 1 else 0) =
          sumFin r (fun i => if mask i && (pts0 i == ⟨6, Nat.le_of_ble_eq_true rfl⟩) then 1 else 0) := by
        apply sumFin_congr; intro i
        rw [fin_beq_val (liftBaseParty k (pts0 i)) ⟨6 + k, hpv⟩,
            fin_beq_val (pts0 i) ⟨6, Nat.le_of_ble_eq_true rfl⟩, hval_lift (pts0 i)]
        dsimp only
        by_cases hi : (pts0 i).val < 6
        · have hne1 : (pts0 i).val ≠ 6 + k := Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_add_right 6 k))
          have hne2 : (pts0 i).val ≠ 6 := Nat.ne_of_lt hi
          simp [hi, beq_false_of_ne hne1, beq_false_of_ne hne2]
        · have heq6 : (pts0 i).val = 6 := Nat.le_antisymm (Nat.le_of_lt_succ (pts0 i).isLt) (Nat.le_of_not_lt hi)
          simp [heq6]
      rw [hcongr]
    · simp only [hO, ↓reduceIte]
      have hz : sumFin r (fun i => if mask i && (liftBaseParty k (pts0 i) == ⟨pv, hpv⟩) then 1 else 0) = 0 := by
        have h0 : ∀ m, sumFin m (fun _ => 0) = 0 := fun m => by
          induction m with | zero => rfl | succ m' ihm => simp [sumFin, ihm]
        refine Eq.trans ?_ (h0 r)
        apply sumFin_congr; intro i
        rw [fin_beq_val (liftBaseParty k (pts0 i)) ⟨pv, hpv⟩, hval_lift (pts0 i)]
        dsimp only
        by_cases hi : (pts0 i).val < 6
        · have hne1 : (pts0 i).val ≠ pv := Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_of_not_lt h6))
          simp [hi, beq_false_of_ne hne1]
        · have hne1 : 6 + k ≠ pv := fun h => hO h.symm
          simp [hi, beq_false_of_ne hne1]
      rw [hz]; rfl


/-! ## Odd 7-Arm Flower Step for `|M| = 6`, `M h = false` (`evalPhys_evenParity_flower7_step`) -/

/-- For any 6-element subset `M` not containing `h`, vanishing of `D` on Bell pairs, on the
    7-arm weighted flower `wFlower (M ∪ {h}) h` (weights `(4, 1, 1, 1, 1, 1, 1)`), on all
    even subsets of size `2` or `4`, and on all 6-element subsets containing `h` forces
    `evalPhys D (evenParityInt M) = 0`. -/
theorem evalPhys_evenParity_flower7_step {N : Nat}
    (D : (Fin N → Bool) → Int)
    (hbell : ∀ u v : Fin (N + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (M : Fin (N + 1) → Bool) (h : Fin (N + 1))
    (hM_false : M h = false) (hcard6 : cardBool M = 6)
    (hflower0 : evalPhys D (fun X => Int.ofNat (starEntropy (wFlower (fun p => M p || (p == h)) h) X)) = 0)
    (hIH4 : ∀ S : Fin (N + 1) → Bool, 2 ≤ cardBool S → cardBool S < 6 → cardBool S % 2 = 0 →
      evalPhys D (evenParityInt S) = 0)
    (hIH6h : ∀ S : Fin (N + 1) → Bool, cardBool S = 6 → S h = true →
      evalPhys D (evenParityInt S) = 0) :
    evalPhys D (evenParityInt M) = 0 := by
  have evalPhys_add {N' : Nat} (D' : (Fin N' → Bool) → Int) (S1 S2 : (Fin (N' + 1) → Bool) → Int) :
      evalPhys D' (fun X => S1 X + S2 X) = evalPhys D' S1 + evalPhys D' S2 := by
    unfold evalPhys
    rw [sumBoolVec_congr (fun A => Int.mul_add (D' A) (S1 (extendPhys A)) (S2 (extendPhys A)))]
    exact sumBoolVec_add _ _
  have evalPhys_zero {N' : Nat} (D' : (Fin N' → Bool) → Int) :
      evalPhys D' (fun _ => 0) = 0 := by
    have sumBoolVec_zero (n : Nat) : sumBoolVec n (fun _ => 0) = 0 := by
      induction n with | zero => rfl | succ m ihm => simp [sumBoolVec, ihm]
    unfold evalPhys
    rw [sumBoolVec_congr (fun _ => Int.mul_zero _)]
    exact sumBoolVec_zero N'
  have evalPhys_sumFinW {N' m : Nat} (D' : (Fin N' → Bool) → Int)
      (F : Fin m → (Fin (N' + 1) → Bool) → Int) :
      evalPhys D' (fun X => sumFinW m (fun i => F i X)) =
        sumFinW m (fun i => evalPhys D' (F i)) := by
    induction m with
    | zero => exact evalPhys_zero D'
    | succ n ih => simp only [sumFinW]; rw [evalPhys_add, ih (fun i => F i.castSucc)]
  have lowerXorTerms_properties {P : Nat} (h' : Fin P) (l : List (Fin P))
      (hnodup : List.Pairwise (fun a b => a.val < b.val) l)
      (hnot_in : ∀ q ∈ l, h' ≠ q) :
      let topSign : Int := if l.length % 2 == 0 then 1 else -1
      (∀ X : Fin P → Bool,
        topSign * (1 - 2 * evenParityInt (fullXor h' l) X) + evalSignedChi X (lowerXorTerms h' l) =
          if l.all (fun q => X q != X h') then (2 : Int) ^ l.length else 0) ∧
      (l ≠ [] → topSign + (lowerXorTerms h' l).foldr (fun e acc => e.1 + acc) 0 = 0) ∧
      (∀ p : Fin P, fullXor h' l p =
        (if p == h' then decide (l.length % 2 = 1) else l.any (fun q => q == p))) ∧
      (∀ e ∈ lowerXorTerms h' l,
        cardBool e.2 % 2 = 0 ∧
        (∀ p : Fin P, e.2 p = true → p = h' ∨ p ∈ l) ∧
        (∃ q ∈ l, e.2 q = false)) := by
    have cardBool_xor_pair_even {P' : Nat} {S : Fin P' → Bool}
        (hev : cardBool S % 2 = 0) {h1 q1 : Fin P'} (hne : h1 ≠ q1) :
        cardBool (fun p => xor (S p) (p == h1 || p == q1)) % 2 = 0 := by
      unfold cardBool at hev ⊢
      have hpt : ∀ p : Fin P',
          (if xor (S p) (p == h1 || p == q1) then 1 else 0) +
            2 * (if S p && (p == h1 || p == q1) then 1 else 0) =
          (if S p then 1 else 0) + (if p == h1 then 1 else 0) + (if p == q1 then 1 else 0) := by
        intro p
        by_cases hp1 : p = h1
        · subst hp1; simp [beq_false_of_ne hne]; cases S p <;> rfl
        · by_cases hp2 : p = q1
          · subst hp2; simp [beq_false_of_ne hne.symm]; cases S p <;> rfl
          · simp [beq_false_of_ne hp1, beq_false_of_ne hp2]
      have hsum1 := sumFin_congr P' _ _ hpt
      have hmul2 : ∀ (m : Nat) (f : Fin m → Nat), sumFin m (fun p => 2 * f p) = 2 * sumFin m f := by
        intro m f; induction m with | zero => rfl | succ n ih => simp [sumFin, ih (fun i => f i.castSucc)]; omega
      rw [sumFin_add_nat, hmul2, sumFin_add_nat, sumFin_add_nat,
          sumFin_ite_eq h1 (fun _ => 1), sumFin_ite_eq q1 (fun _ => 1)] at hsum1
      dsimp only at hev hsum1 ⊢; omega
    have chi_xor_pair {P' : Nat} (S : Fin P' → Bool) {h1 q1 : Fin P'} (hne : h1 ≠ q1) (X : Fin P' → Bool) :
        (1 - 2 * evenParityInt (fun p => xor (S p) (p == h1 || p == q1)) X) =
          (1 - 2 * evenParityInt S X) * (if X h1 == X q1 then 1 else -1) := by
      have hmod : (cardBool (fun p => xor (S p) (p == h1 || p == q1) && X p)) % 2 =
          (cardBool (fun p => S p && X p) + (if xor (X h1) (X q1) then 1 else 0)) % 2 := by
        unfold cardBool
        have hpt : ∀ p : Fin P',
            (if xor (S p) (p == h1 || p == q1) && X p then 1 else 0) +
              2 * (if S p && (p == h1 || p == q1) && X p then 1 else 0) =
            (if S p && X p then 1 else 0) +
              (if p == h1 then (if X p then 1 else 0) else 0) +
              (if p == q1 then (if X p then 1 else 0) else 0) := by
          intro p
          by_cases hp1 : p = h1
          · subst hp1; simp [beq_false_of_ne hne]; cases S p <;> cases X p <;> rfl
          · by_cases hp2 : p = q1
            · subst hp2; simp [beq_false_of_ne hne.symm]; cases S p <;> cases X p <;> rfl
            · simp [beq_false_of_ne hp1, beq_false_of_ne hp2]
        have hsum1 := sumFin_congr P' _ _ hpt
        have hmul2 : ∀ (m : Nat) (f : Fin m → Nat), sumFin m (fun p => 2 * f p) = 2 * sumFin m f := by
          intro m f; induction m with | zero => rfl | succ n ih => simp [sumFin, ih (fun i => f i.castSucc)]; omega
        rw [sumFin_add_nat, hmul2, sumFin_add_nat, sumFin_add_nat, sumFin_ite_eq h1, sumFin_ite_eq q1] at hsum1
        dsimp only at hsum1 ⊢
        cases hxh : X h1 <;> cases hxq : X q1 <;> simp [hxh, hxq] at hsum1 ⊢ <;> omega
      unfold evenParityInt evenParityNat; rw [hmod]
      let s := cardBool (fun p => S p && X p) % 2
      have hs : s = 0 ∨ s = 1 := by omega
      cases hxh : X h1 <;> cases hxq : X q1 <;> simp <;> omega
    induction l with
    | nil =>
      refine ⟨?_, fun hne => absurd rfl hne, ?_, fun _ hmem => nomatch hmem⟩
      · intro X
        simp [lowerXorTerms, evalSignedChi, fullXor, evenParityInt, evenParityNat, cardBool]
        have hz : ∀ t, sumFin t (fun _ => 0) = 0 := fun t => by
          induction t with | zero => rfl | succ t' iht => simp [sumFin, iht]
        simp [hz P]
      · intro p; simp [fullXor]
    | cons q qs ih =>
      rcases List.pairwise_cons.mp hnodup with ⟨hq_lt, hpw_qs⟩
      have hhq : h' ≠ q := hnot_in q (.head qs)
      have hnot_qs : ∀ x ∈ qs, h' ≠ x := fun x hx => hnot_in x (.tail q hx)
      have hq_not_qs : ∀ x ∈ qs, q ≠ x := fun x hx heq => Nat.ne_of_lt (hq_lt x hx) (congrArg Fin.val heq)
      rcases ih hpw_qs hnot_qs with ⟨hprod_qs, hsum_qs, hfull_qs, hlow_qs⟩
      let prevSign : Int := if qs.length % 2 == 0 then 1 else -1
      have htop_rel : (if (q :: qs).length % 2 == 0 then (1 : Int) else -1) = -prevSign := by
        dsimp only [prevSign, List.length]
        by_cases hev : qs.length % 2 = 0
        · have hodd : (qs.length + 1) % 2 = 1 := by omega
          simp [hev, hodd]
        · have hev1 : (qs.length + 1) % 2 = 0 := by omega
          simp [hev, hev1]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro X
        have heval_app : ∀ L1 L2 : List (Int × (Fin P → Bool)),
            evalSignedChi X (L1 ++ L2) = evalSignedChi X L1 + evalSignedChi X L2 := by
          intro L1 L2; induction L1 with | nil => simp [evalSignedChi] | cons a tl1 iha => simp [evalSignedChi, iha, Int.add_assoc]
        have heval_map : ∀ L : List (Int × (Fin P → Bool)),
            evalSignedChi X (L.map (fun e => (-e.1, fun p => xor (e.2 p) (p == h' || p == q)))) =
              -(if X h' == X q then 1 else -1) * evalSignedChi X L := by
          intro L; induction L with
          | nil => simp [evalSignedChi]
          | cons a tl1 iha =>
            rcases a with ⟨c, S⟩
            simp only [List.map, evalSignedChi, chi_xor_pair S hhq X, iha]
            cases (X h' == X q) <;> simp [Int.neg_mul, Int.mul_neg] <;> omega
        rw [htop_rel]
        simp only [lowerXorTerms, evalSignedChi, heval_app, heval_map, fullXor, chi_xor_pair (fullXor h' qs) hhq X]
        have hfactor :
            (-prevSign) * ((1 - 2 * evenParityInt (fullXor h' qs) X) * (if X h' == X q then 1 else -1)) +
            (prevSign * (1 - 2 * evenParityInt (fullXor h' qs) X) +
             (evalSignedChi X (lowerXorTerms h' qs) +
              -(if X h' == X q then 1 else -1) * evalSignedChi X (lowerXorTerms h' qs))) =
            (1 - (if X h' == X q then (1 : Int) else -1)) *
            (prevSign * (1 - 2 * evenParityInt (fullXor h' qs) X) + evalSignedChi X (lowerXorTerms h' qs)) := by
          cases (X h' == X q) <;> simp [Int.neg_mul, Int.mul_neg] <;> omega
        rw [hfactor, hprod_qs X]
        simp only [List.all_cons, List.length]
        have hbool : ∀ (b1 b2 b3 : Bool) (n : Nat),
            ((1 - if b2 == b1 then (1 : Int) else -1) * if b3 then (2 : Int) ^ n else 0) =
              if (b1 != b2 && b3) then (2 : Int) ^ (n + 1) else 0 := by
          intro b1 b2 b3 n; cases b1 <;> cases b2 <;> cases b3 <;> simp [Int.pow_succ] <;> omega
        exact hbool (X q) (X h') (qs.all fun q' => X q' != X h') qs.length
      · intro _
        have hfold_app : ∀ L1 L2 : List (Int × (Fin P → Bool)),
            (L1 ++ L2).foldr (fun e acc => e.1 + acc) 0 =
              L1.foldr (fun e acc => e.1 + acc) 0 + L2.foldr (fun e acc => e.1 + acc) 0 := by
          intro L1 L2; induction L1 with | nil => simp | cons a tl1 iha => simp [iha]; omega
        have hfold_map : ∀ L : List (Int × (Fin P → Bool)),
            (L.map (fun e => (-e.1, fun p => xor (e.2 p) (p == h' || p == q)))).foldr (fun e acc => e.1 + acc) 0 =
              -(L.foldr (fun e acc => e.1 + acc) 0) := by
          intro L; induction L with | nil => rfl | cons a tl1 iha => simp [iha]; omega
        rw [htop_rel]; simp only [lowerXorTerms, List.foldr, hfold_app, hfold_map]; omega
      · intro p
        simp only [fullXor, hfull_qs p, List.length, List.any_cons]
        by_cases hph : p = h'
        · subst hph; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
          by_cases hod : qs.length % 2 = 1
          · have hn1 : ¬ ((qs.length + 1) % 2 = 1) := by omega
            simp [hod, hn1]
          · have h1 : (qs.length + 1) % 2 = 1 := by omega
            simp [hod, h1]
        · have hphf : (p == h') = false := beq_false_of_ne hph
          simp only [hphf, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          by_cases hpq : p = q
          · subst hpq
            have hanyf : qs.any (fun x => x == p) = false := by
              apply Bool.eq_false_iff.mpr; intro ha
              rcases List.any_eq_true.mp ha with ⟨x, hx, hbeq⟩
              exact hq_not_qs x hx (eq_of_beq hbeq).symm
            simp [hanyf]
          · have hqpf : (q == p) = false := beq_false_of_ne (fun h => hpq h.symm)
            simp [beq_false_of_ne hpq, hqpf]
      · intro e he
        simp only [lowerXorTerms, List.mem_cons, List.mem_append, List.mem_map] at he
        have hfull_even : cardBool (fullXor h' qs) % 2 = 0 := by
          have hrec : ∀ (l' : List (Fin P)), (∀ x ∈ l', h' ≠ x) → cardBool (fullXor h' l') % 2 = 0 := by
            intro l'; induction l' with
            | nil =>
              intro _; unfold fullXor cardBool
              have hz : ∀ t, sumFin t (fun _ => 0) = 0 := fun t => by
                induction t with | zero => rfl | succ t' iht => simp [sumFin, iht]
              simp [hz P]
            | cons x xs ihx =>
              intro hhx; exact cardBool_xor_pair_even (ihx (fun y hy => hhx y (.tail x hy))) (hhx x (.head xs))
          exact hrec qs hnot_qs
        rcases he with he_top | he_prev | ⟨e0, he0, he_eq⟩
        · rw [he_top]; dsimp only
          refine ⟨hfull_even, ?_, ⟨q, .head qs, ?_⟩⟩
          · intro p hp; rw [hfull_qs p] at hp
            by_cases hph : p = h'
            · exact Or.inl hph
            · simp only [beq_false_of_ne hph, Bool.false_eq_true, ↓reduceIte] at hp
              rcases List.any_eq_true.mp hp with ⟨x, hx, hxp⟩
              exact Or.inr (.tail q (by rw [← eq_of_beq hxp]; exact hx))
          · rw [hfull_qs q]
            have hqh : (q == h') = false := beq_false_of_ne hhq.symm
            simp only [hqh, Bool.false_eq_true, ↓reduceIte]
            apply Bool.eq_false_iff.mpr; intro ha
            rcases List.any_eq_true.mp ha with ⟨x, hx, hxq⟩
            exact hq_not_qs x hx (eq_of_beq hxq).symm
        · rcases hlow_qs e he_prev with ⟨hev0, hsub0, ⟨q0, hq0_in, hq0_f⟩⟩
          refine ⟨hev0, fun p hp => ?_, ⟨q0, .tail q hq0_in, hq0_f⟩⟩
          rcases hsub0 p hp with rfl | hmem_qs
          · exact Or.inl rfl
          · exact Or.inr (.tail q hmem_qs)
        · rw [← he_eq]; dsimp only
          rcases hlow_qs e0 he0 with ⟨hev0, hsub0, ⟨q0, hq0_in, hq0_f⟩⟩
          refine ⟨cardBool_xor_pair_even hev0 hhq, ?_, ⟨q0, .tail q hq0_in, ?_⟩⟩
          · intro p hp
            by_cases hph : p = h'
            · exact Or.inl hph
            · by_cases hpq : p = q
              · exact Or.inr (by subst hpq; exact .head qs)
              · simp only [beq_false_of_ne hph, beq_false_of_ne hpq, Bool.or_false, Bool.xor_false] at hp
                rcases hsub0 p hp with rfl | hm
                · exact Or.inl rfl
                · exact Or.inr (.tail q hm)
          · have hq0h : (q0 == h') = false := beq_false_of_ne (hnot_qs q0 hq0_in).symm
            have hq0q : (q0 == q) = false := beq_false_of_ne (hq_not_qs q0 hq0_in).symm
            simp [hq0_f, hq0h, hq0q]
  let M7 : Fin (N + 1) → Bool := fun p => M p || (p == h)
  have hM7_h : M7 h = true := by simp [M7]
  have hM7_card : cardBool M7 = 7 := by
    unfold cardBool M7
    have hpt : ∀ p : Fin (N + 1),
        (if M p || (p == h) then 1 else 0) =
          (if M p then 1 else 0) + (if p == h then 1 else 0) := by
      intro p
      by_cases hp : p = h
      · subst hp; simp [hM_false]
      · simp [beq_false_of_ne hp]
    rw [sumFin_congr (N + 1) _ _ hpt, sumFin_add_nat, sumFin_ite_eq h (fun _ => 1)]
    change cardBool M + 1 = 7; omega
  let l : List (Fin (N + 1)) := trueElems M
  have hlen : l.length = 6 := by rw [length_trueElems, hcard6]
  have hl_ne : l ≠ [] := by intro hnil; rw [hnil, List.length] at hlen; omega
  have hnot_in : ∀ q ∈ l, h ≠ q := by
    intro q hq heq; subst heq
    have hm := (mem_trueElems_iff M h).mp hq
    rw [hM_false] at hm; cases hm
  rcases lowerXorTerms_properties h l (pairwise_lt_trueElems M) hnot_in with
    ⟨hprod, hcsum, hfull, hlow⟩
  have htopSign : (if l.length % 2 == 0 then (1 : Int) else -1) = 1 := by rw [hlen]; rfl
  have hfull_eq_M : fullXor h l = M := by
    funext p; rw [hfull p, hlen]
    by_cases hph : p = h
    · subst hph; simp [hM_false]
    · simp only [beq_false_of_ne hph, Bool.false_eq_true, ↓reduceIte]
      by_cases hMp : M p = true
      · rw [hMp]; exact List.any_eq_true.mpr ⟨p, (mem_trueElems_iff M p).mpr hMp, beq_self_eq_true p⟩
      · have hMf : M p = false := Bool.eq_false_iff.mpr hMp
        rw [hMf]; apply Bool.eq_false_iff.mpr; intro ha
        rcases List.any_eq_true.mp ha with ⟨q, hq, hqp⟩
        have hqm := (mem_trueElems_iff M q).mp hq
        rw [eq_of_beq hqp, hMf] at hqm; cases hqm
  have hchi_to_ep : ∀ (X : Fin (N + 1) → Bool) (T : List (Int × (Fin (N + 1) → Bool))),
      evalSignedChi X T = T.foldr (fun e acc => e.1 + acc) 0 + 2 * evalSignedEvenParity X T := by
    intro X T; induction T with
    | nil => rfl
    | cons hd tl iht =>
      rcases hd with ⟨c, S⟩
      simp only [evalSignedChi, evalSignedEvenParity, List.foldr, iht]
      rw [Int.mul_sub, Int.mul_one,
          ← Int.mul_assoc c 2 (evenParityInt S X), Int.mul_comm c 2, Int.mul_assoc 2 c (evenParityInt S X),
          Int.mul_add 2 ((-c) * evenParityInt S X), Int.neg_mul, Int.mul_neg]
      omega
  have hM7_sub : ∀ q : Fin (N + 1), (M7 q && (q != h)) = M q := by
    intro q; dsimp only [M7]
    by_cases hqh : q = h
    · subst hqh; simp [hM_false]
    · simp [beq_false_of_ne hqh, bne_iff_ne.mpr hqh]
  have hall_eq_sep : ∀ X : Fin (N + 1) → Bool,
      l.all (fun q => X q != X h) = isSeparating M7 h X := by
    intro X
    by_cases hs : isSeparating M7 h X = true
    · rw [hs]; apply List.all_eq_true.mpr; intro q hq
      have hqm := (mem_trueElems_iff M q).mp hq
      have hsep_all := allFin_eq_true_iff.mp hs q
      rw [hM7_sub q, hqm] at hsep_all
      simpa using hsep_all
    · have hsf : isSeparating M7 h X = false := Bool.eq_false_iff.mpr hs
      rw [hsf]; apply Bool.eq_false_iff.mpr; intro hall
      apply hs; apply allFin_eq_true_iff.mpr; intro q
      rw [hM7_sub q]
      by_cases hMq : M q = true
      · simp only [hMq, ↓reduceIte]
        exact List.all_eq_true.mp hall q ((mem_trueElems_iff M q).mpr hMq)
      · simp [Bool.eq_false_iff.mpr hMq]
  have hsep_pw : ∀ X : Fin (N + 1) → Bool,
      (32 : Int) * (if isSeparating M7 h X then 1 else 0) =
        -evenParityInt M X + evalSignedEvenParity X (lowerXorTerms h l) := by
    intro X
    have hp := hprod X
    rw [htopSign, hfull_eq_M, hchi_to_ep, hall_eq_sep X, hlen] at hp
    have hcs := hcsum hl_ne
    rw [htopSign] at hcs
    cases hsep : isSeparating M7 h X <;> simp [hsep] at hp ⊢ <;> omega
  have hrhs_bell0 : evalPhys D (fun X => Int.ofNat (sumFin (N + 1)
      (fun q => if (M7 q && (q != h)) then boolDist (X h) (X q) else 0))) = 0 := by
    have hcast_sum : ∀ (m : Nat) (F : Fin m → (Fin (N + 1) → Bool) → Nat),
        (fun X => Int.ofNat (sumFin m (fun i => F i X))) =
          (fun X => sumFinW m (fun i => Int.ofNat (F i X))) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ n ihn =>
        intro F; funext X; simp only [sumFin, sumFinW, Int.ofNat_eq_natCast, Int.natCast_add]
        have := congrFun (ihn (fun i => F i.castSucc)) X
        simpa [Int.ofNat_eq_natCast] using congrArg (fun z => z + (F (Fin.last n) X : Int)) this
    rw [hcast_sum, evalPhys_sumFinW]
    rw [sumFinW_congr (N + 1) _ (fun _ => (0 : Int))]
    · exact sumFinW_zero (N + 1)
    · intro q
      by_cases hcond : (M7 q && (q != h)) = true
      · simp only [hcond, ↓reduceIte]
        have hqh : h ≠ q := fun heq => by subst heq; simp at hcond
        exact hbell h q hqh
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
        exact evalPhys_zero D
  have hfl_id : ∀ X : Fin (N + 1) → Bool,
      (16 : Int) * Int.ofNat (starEntropy (wFlower M7 h) X) +
        (-evenParityInt M X + evalSignedEvenParity X (lowerXorTerms h l)) =
      (16 : Int) * Int.ofNat (sumFin (N + 1)
        (fun q => if (M7 q && (q != h)) then boolDist (X h) (X q) else 0)) := by
    intro X
    have hst := starEntropy_wFlower_add_two_sep M7 h hM7_h (by omega) X
    unfold sepFun at hst
    have hst_int := congrArg (fun z : Nat => (16 : Int) * Int.ofNat z) hst
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.mul_add] at hst_int
    have h32 : (16 : Int) * ((2 : Nat) * ((if isSeparating M7 h X then 1 else 0 : Nat) : Int)) =
        (32 : Int) * (if isSeparating M7 h X then 1 else 0) := by
      cases isSeparating M7 h X <;> decide
    rw [h32, hsep_pw X] at hst_int
    simpa [Int.ofNat_eq_natCast] using hst_int
  have hlow0 : evalPhys D (fun X => evalSignedEvenParity X (lowerXorTerms h l)) = 0 := by
    have hsum_le : ∀ (m : Nat) (f1 f2 : Fin m → Nat),
        (∀ i, f1 i ≤ f2 i) → sumFin m f1 ≤ sumFin m f2 := by
      intro m; induction m with
      | zero => intro _ _ _; simp [sumFin]
      | succ n ihn =>
        intro f1 f2 h12; simp only [sumFin]
        have := ihn (fun i => f1 i.castSucc) (fun i => f2 i.castSucc) (fun i => h12 i.castSucc)
        have := h12 (Fin.last n); omega
    have hrec : ∀ (T : List (Int × (Fin (N + 1) → Bool))),
        (∀ e ∈ T, cardBool e.2 % 2 = 0 ∧
                  (∀ p, e.2 p = true → p = h ∨ p ∈ l) ∧
                  (∃ q ∈ l, e.2 q = false)) →
        evalPhys D (fun X => evalSignedEvenParity X T) = 0 := by
      intro T hT; induction T with
      | nil => exact evalPhys_zero D
      | cons hd tl iht =>
        rcases hd with ⟨c, S⟩
        have hhead := hT (c, S) (.head tl)
        dsimp only at hhead
        rcases hhead with ⟨hSev, hSsub, ⟨q0, hq0_in, hq0_f⟩⟩
        have hMq0 : M q0 = true := (mem_trueElems_iff M q0).mp hq0_in
        have hS_le6 : cardBool S ≤ 6 := by
          have hle_pt : ∀ p : Fin (N + 1),
              (if S p then 1 else 0) + (if p == q0 then 1 else 0) ≤ (if M7 p then 1 else 0) := by
            intro p
            by_cases hpq0 : p = q0
            · subst hpq0; simp [hq0_f, M7, hMq0]
            · simp only [beq_false_of_ne hpq0]
              by_cases hSp : S p = true
              · have hM7p : M7 p = true := by
                  rcases hSsub p hSp with rfl | hpl
                  · simp [M7]
                  · simp [M7, (mem_trueElems_iff M p).mp hpl]
                simp [hSp, hM7p]
              · simp [Bool.eq_false_iff.mpr hSp]
          have h1 := hsum_le (N + 1) _ _ hle_pt
          rw [sumFin_add_nat, sumFin_ite_eq q0 (fun _ => 1)] at h1
          change cardBool S + 1 ≤ cardBool M7 at h1
          omega
        have hDS0 : evalPhys D (evenParityInt S) = 0 := by
          by_cases hS0 : cardBool S = 0
          · have hSf : ∀ p, S p = false := by
              intro p
              by_cases hSp : S p = true
              · exfalso
                have hle_sum : ∀ (m : Nat) (f : Fin m → Nat) (x : Fin m), f x ≤ sumFin m f := by
                  intro m; induction m with
                  | zero => intro _ x; exact Fin.elim0 x
                  | succ m' ihm =>
                    intro f x; simp only [sumFin]; refine Fin.lastCases ?_ ?_ x
                    · omega
                    · intro j; have := ihm (fun k => f k.castSucc) j; omega
                have := hle_sum (N + 1) (fun q => if S q then 1 else 0) p
                unfold cardBool at hS0; simp [hSp] at this; omega
              · exact Bool.eq_false_iff.mpr hSp
            have hep0 : ∀ X, evenParityInt S X = 0 := by
              intro X; unfold evenParityInt evenParityNat cardBool
              have hz : ∀ t, sumFin t (fun _ => 0) = 0 := fun t => by
                induction t with | zero => rfl | succ t' iht => simp [sumFin, iht]
              simp [hSf, hz (N + 1)]
            rw [show evenParityInt S = (fun _ => 0) from funext hep0]
            exact evalPhys_zero D
          · by_cases hS6 : cardBool S = 6
            · -- Since `cardBool S = 6`, `S ⊆ M ∪ {h}`, and `S q0 = false` (`q0 ∈ M`), we MUST have `S h = true`!
              have hSh : S h = true := by
                by_cases hSh_t : S h = true
                · exact hSh_t
                · exfalso
                  have hSh_f : S h = false := Bool.eq_false_iff.mpr hSh_t
                  have hle_pt : ∀ p : Fin (N + 1),
                      (if S p then 1 else 0) + (if p == q0 then 1 else 0) ≤ (if M p then 1 else 0) := by
                    intro p
                    by_cases hpq0 : p = q0
                    · subst hpq0; simp [hq0_f, hMq0]
                    · simp only [beq_false_of_ne hpq0]
                      by_cases hSp : S p = true
                      · rcases hSsub p hSp with rfl | hpl
                        · rw [hSh_f] at hSp; cases hSp
                        · simp [hSp, (mem_trueElems_iff M p).mp hpl]
                      · simp [Bool.eq_false_iff.mpr hSp]
                  have h1 := hsum_le (N + 1) _ _ hle_pt
                  rw [sumFin_add_nat, sumFin_ite_eq q0 (fun _ => 1)] at h1
                  change cardBool S + 1 ≤ cardBool M at h1
                  omega
              exact hIH6h S hS6 hSh
            · exact hIH4 S (by omega) (by omega) hSev
        simp only [evalSignedEvenParity]
        rw [evalPhys_add, evalPhys_smul, hDS0, Int.mul_zero, Int.zero_add]
        exact iht (fun e he => hT e (.tail (c, S) he))
    exact hrec (lowerXorTerms h l) hlow
  have heval := congrArg (evalPhys D) (funext hfl_id)
  have hneg : evalPhys D (fun X => -evenParityInt M X) = -evalPhys D (evenParityInt M) := by
    have h1 := evalPhys_smul D (-1) (evenParityInt M)
    have h2 : (fun X => (-1 : Int) * evenParityInt M X) = (fun X => -evenParityInt M X) := by
      funext X; omega
    rw [h2] at h1; omega
  rw [evalPhys_add, evalPhys_add, evalPhys_smul, evalPhys_smul, hneg,
      hflower0, hrhs_bell0, hlow0] at heval
  omega

end HECK24

end

end Papers.hec_ladder_facets
