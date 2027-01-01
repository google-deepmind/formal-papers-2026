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

public import Papers.hec_ladder_facets.BaseG1

/-!
# Shared All-`k` Facet-Engine Plumbing for Both `K_{2,4}` Ladder Families

Provides reusable, zero-Mathlib pure-kernel theorems shared verbatim by both
`HECK24.Family2Ladder` and `HECK24.Family3Ladder`:

1. Linearity of `evalPhys` and exact evaluation of `coeffOf`-defined physical functionals on weighted term lists.
2. `sumFinW_bij_option`: exact finite-sum bijection over `Option (Fin A)` used for role-diff reductions.
3. `evalWeightedTerms_listOfFin` and congruence lemmas for `OrderedWeightMonoid W`.
4. `sortedTupleOfPred`: canonical strictly increasing enumeration of any `M : Fin P → Bool`,
   plus `insertFinSorted` and `dropSlot` for base-party Flower5 BFS insertion.
5. `evalPhys_evenParity_k4_step` and `evalPhys_evenParity_flower5_step`: clean single-step
   even-parity elimination from saturating `K_4` and `Flower5` stars.
6. `flower_zero_sep_saturates` and `monotone_middle_not_sep`: saturation of any zero-separating
   flower star on a superbalanced inequality, and the 3-line monotonicity criterion.
7. `facet_conical_indecomposable` and `facet_no_l1_split`: generic conical indecomposability and
   no-two-stage-`l1`-split theorems deduced from hyperplane uniqueness and primitivity.
-/

namespace Papers.hec_ladder_facets

@[expose] public section

namespace HECK24

universe u

/-! ## 1. Linearity of `evalPhys` and Weighted Term Lists -/

theorem evalPhys_add {N : Nat} (D : (Fin N → Bool) → Int)
    (S1 S2 : (Fin (N + 1) → Bool) → Int) :
    evalPhys D (fun X => S1 X + S2 X) = evalPhys D S1 + evalPhys D S2 := by
  unfold evalPhys
  rw [sumBoolVec_congr (fun A => Int.mul_add (D A) (S1 (extendPhys A)) (S2 (extendPhys A)))]
  exact sumBoolVec_add _ _

theorem evalPhys_zero {N : Nat} (D : (Fin N → Bool) → Int) :
    evalPhys D (fun _ => 0) = 0 := by
  have hz (n : Nat) : sumBoolVec n (fun _ => 0) = 0 := by
    induction n with
    | zero => rfl
    | succ m ih => simp [sumBoolVec, ih]
  unfold evalPhys
  rw [sumBoolVec_congr (fun _ => Int.mul_zero _)]
  exact hz N

theorem evalPhys_sumFinW {N m : Nat} (D : (Fin N → Bool) → Int)
    (F : Fin m → (Fin (N + 1) → Bool) → Int) :
    evalPhys D (fun X => sumFinW m (fun i => F i X)) =
      sumFinW m (fun i => evalPhys D (F i)) := by
  induction m with
  | zero => exact evalPhys_zero D
  | succ n ih =>
    simp only [sumFinW]
    rw [evalPhys_add, ih (fun i => F i.castSucc)]

theorem evalPhys_add_left_fn {N : Nat} (D1 D2 : (Fin N → Bool) → Int)
    (S : (Fin (N + 1) → Bool) → Int) :
    evalPhys (fun A => D1 A + D2 A) S = evalPhys D1 S + evalPhys D2 S := by
  unfold evalPhys
  rw [sumBoolVec_congr (fun A => Int.add_mul (D1 A) (D2 A) (S (extendPhys A)))]
  exact sumBoolVec_add _ _

theorem evalPhys_sub_left_fn {N : Nat} (D1 D2 : (Fin N → Bool) → Int)
    (S : (Fin (N + 1) → Bool) → Int) :
    evalPhys (fun A => D1 A - D2 A) S = evalPhys D1 S - evalPhys D2 S := by
  unfold evalPhys
  rw [sumBoolVec_congr (fun A => Int.sub_mul (D1 A) (D2 A) (S (extendPhys A)))]
  exact sumBoolVec_sub _ _

theorem evalPhys_smul_left_fn {N : Nat} (c : Int) (D : (Fin N → Bool) → Int)
    (S : (Fin (N + 1) → Bool) → Int) :
    evalPhys (fun A => c * D A) S = c * evalPhys D S := by
  have hmul : ∀ (n : Nat) (f : (Fin n → Bool) → Int),
      sumBoolVec n (fun A => c * f A) = c * sumBoolVec n f := by
    intro n; induction n with
    | zero => intro f; rfl
    | succ m ih =>
      intro f; simp only [sumBoolVec, ih, Int.mul_add]
  unfold evalPhys
  rw [sumBoolVec_congr (fun A => Int.mul_assoc c (D A) (S (extendPhys A))), hmul]

theorem nsmulW_int_eq (c : Nat) (x : Int) : nsmulW c x = Int.ofNat c * x := by
  induction c with
  | zero => simp [nsmulW]
  | succ n ih =>
    simp only [nsmulW, ih]
    have h1 : Int.ofNat (n + 1) = Int.ofNat n + 1 := by simp [Int.ofNat_eq_natCast, Int.natCast_add]
    rw [h1, Int.add_mul, Int.one_mul]

theorem evalPhys_coeffOf_eq {N : Nat}
    (L : List (Nat × (Fin (N + 1) → Bool)))
    (hpur : ∀ e ∈ L, e.2 (Fin.last N) = false)
    (S : (Fin (N + 1) → Bool) → Int) :
    evalPhys (fun A => Int.ofNat (coeffOf subsetEqBool L (extendPhys A))) S =
      evalWeightedTerms S L := by
  induction L with
  | nil =>
    unfold evalPhys evalWeightedTerms
    have hz (n : Nat) : sumBoolVec n (fun _ => 0) = 0 := by
      induction n with | zero => rfl | succ m ih => simp [sumBoolVec, ih]
    have hpt : ∀ A : Fin N → Bool,
        Int.ofNat (coeffOf subsetEqBool ([] : List (Nat × (Fin (N + 1) → Bool))) (extendPhys A)) * S (extendPhys A) = 0 := by
      intro A; simp [coeffOf]
    rw [sumBoolVec_congr hpt]
    exact hz N
  | cons hd tl ih =>
    rcases hd with ⟨c, X⟩
    have hXlast : X (Fin.last N) = false := hpur (c, X) (.head tl)
    have hExtInit : extendPhys (initBoolVec X) = X := by
      funext p; unfold extendPhys consBoolVec initBoolVec
      refine Fin.lastCases ?_ ?_ p
      · simp [hXlast]
      · intro i; simp
    have hsplit : (fun A : Fin N → Bool =>
        Int.ofNat (coeffOf subsetEqBool ((c, X) :: tl) (extendPhys A))) =
        fun A => (if subsetEqBool (initBoolVec X) A then Int.ofNat c else 0) +
                 Int.ofNat (coeffOf subsetEqBool tl (extendPhys A)) := by
      funext A
      simp only [coeffOf]
      have hiff : subsetEqBool X (extendPhys A) = subsetEqBool (initBoolVec X) A := by
        by_cases hA : initBoolVec X = A
        · have hXA : X = extendPhys A := by rw [← hA, hExtInit]
          rw [(subsetEqBool_eq_true_iff _ _).mpr hXA, (subsetEqBool_eq_true_iff _ _).mpr hA]
        · have hXA : X ≠ extendPhys A := fun h => hA (by
            funext i; have hi := congrFun h i.castSucc
            simpa [initBoolVec, extendPhys, consBoolVec] using hi)
          have hf1 : subsetEqBool X (extendPhys A) = false := by
            cases h : subsetEqBool X (extendPhys A) with
            | false => rfl
            | true => exact False.elim (hXA ((subsetEqBool_eq_true_iff _ _).mp h))
          have hf2 : subsetEqBool (initBoolVec X) A = false := by
            cases h : subsetEqBool (initBoolVec X) A with
            | false => rfl
            | true => exact False.elim (hA ((subsetEqBool_eq_true_iff _ _).mp h))
          rw [hf1, hf2]
      rw [hiff]
      cases subsetEqBool (initBoolVec X) A <;> simp [Int.ofNat_eq_natCast, Int.natCast_add]
    rw [hsplit, evalPhys_add_left_fn, ih (fun e he => hpur e (.tail _ he))]
    simp only [evalWeightedTerms]
    congr 1
    unfold evalPhys
    have hmul : (fun A : Fin N → Bool =>
        (if subsetEqBool (initBoolVec X) A then Int.ofNat c else 0) * S (extendPhys A)) =
        fun A => if subsetEqBool (initBoolVec X) A then Int.ofNat c * S (extendPhys A) else 0 := by
      funext A; split <;> simp
    rw [hmul, sumBoolVec_ite_eq, hExtInit, nsmulW_int_eq]

theorem evalWeightedTerms_listOfFin {W : Type u} [OrderedWeightMonoid W] {α : Type}
    (S : α → W) (m : Nat) (f : Fin m → Nat × α) :
    evalWeightedTerms S (listOfFin m f) =
      sumFinW m (fun i => nsmulW (f i).1 (S (f i).2)) := by
  induction m with
  | zero => rfl
  | succ n ih =>
    simp only [listOfFin, evalWeightedTerms_append, evalWeightedTerms, owm_add_zero,
               sumFinW, ih (fun i => f i.castSucc)]

theorem evalWeightedTerms_congr {W : Type u} [OrderedWeightMonoid W] {α : Type}
    (S1 S2 : α → W) (L : List (Nat × α))
    (h : ∀ e ∈ L, S1 e.2 = S2 e.2) :
    evalWeightedTerms S1 L = evalWeightedTerms S2 L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, x⟩
    simp only [evalWeightedTerms, h (c, x) (.head tl), ih (fun e he => h e (.tail _ he))]

theorem evalWeightedTerms_ofNat {α : Type} (S : α → Nat) (L : List (Nat × α)) :
    evalWeightedTerms (fun X => Int.ofNat (S X)) L = Int.ofNat (evalWeightedTerms S L) := by
  have hns : ∀ (c n : Nat), nsmulW c (Int.ofNat n) = Int.ofNat (nsmulW c n) := by
    intro c n; induction c with
    | zero => rfl
    | succ m ih =>
      simp only [nsmulW]
      rw [ih]
      simp [Int.ofNat_eq_natCast, Int.natCast_add]
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, x⟩
    simp only [evalWeightedTerms, ih, hns]
    simp [Int.ofNat_eq_natCast, Int.natCast_add]

/-! ## 2. Finite-Sum Bijection over `Option` (`sumFinW_bij_option`) -/

theorem sumFinW_swap_int (m n : Nat) (F : Fin m → Fin n → Int) :
    sumFinW m (fun i => sumFinW n (fun j => F i j)) =
      sumFinW n (fun j => sumFinW m (fun i => F i j)) := by
  induction m with
  | zero => simp only [sumFinW]; exact (sumFinW_zero n).symm
  | succ m' ih => simp only [sumFinW, ih (fun i => F i.castSucc), ← sumFinW_add]

theorem sumFinW_ite_eq_int (n : Nat) (u : Fin n) (val : Int) :
    sumFinW n (fun j => if j == u then val else 0) = val := by
  induction n with
  | zero => exact Fin.elim0 u
  | succ m ih =>
    simp only [sumFinW]
    refine Fin.lastCases ?_ ?_ u
    · have h0 : sumFinW m (fun j : Fin m => if j.castSucc == Fin.last m then val else 0) =
          sumFinW m (fun _ => (0 : Int)) := by
        apply sumFinW_congr; intro j
        have hne : j.castSucc ≠ Fin.last m := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)
        simp [beq_false_of_ne hne]
      rw [h0, sumFinW_zero]; simp
    · intro j0
      have hl : (Fin.last m == j0.castSucc) = false :=
        beq_false_of_ne (fun h => Nat.ne_of_lt j0.isLt (congrArg Fin.val h).symm)
      have hc : sumFinW m (fun j : Fin m => if j.castSucc == j0.castSucc then val else 0) =
          sumFinW m (fun j : Fin m => if j == j0 then val else 0) := by
        apply sumFinW_congr; intro j
        by_cases hjj : j = j0
        · subst hjj; simp
        · have hne : j.castSucc ≠ j0.castSucc := fun h => hjj (Fin.ext (by simpa using congrArg Fin.val h))
          simp [beq_false_of_ne hjj, beq_false_of_ne hne]
      rw [hl, hc, ih j0]; simp

/-- Reindex a sum `∑_{t : Fin A} g t` to `∑_{m : Fin r} h m` via an injective partial map
    `phi : Fin r → Option (Fin A)` capturing every nonzero term of `g`. -/
theorem sumFinW_bij_option {A r : Nat}
    (g : Fin A → Int) (h : Fin r → Int)
    (phi : Fin r → Option (Fin A))
    (hinj : ∀ m1 m2 : Fin r, ∀ t : Fin A, phi m1 = some t → phi m2 = some t → m1 = m2)
    (hmiss : ∀ t : Fin A, (∀ m : Fin r, phi m ≠ some t) → g t = 0)
    (hhit : ∀ m : Fin r, ∀ t : Fin A, phi m = some t → g t = h m)
    (hnone : ∀ m : Fin r, phi m = none → h m = 0) :
    sumFinW A g = sumFinW r h := by
  have h1 : sumFinW A g = sumFinW A (fun t => sumFinW r (fun m => if phi m == some t then g t else 0)) := by
    apply sumFinW_congr; intro t
    by_cases hex : ∃ m0 : Fin r, phi m0 = some t
    · rcases hex with ⟨m0, hm0⟩
      have hterm : ∀ m : Fin r, (if phi m == some t then g t else 0) = (if m == m0 then g t else 0) := by
        intro m
        by_cases hmm : m = m0
        · subst hmm; simp [hm0]
        · have hne : phi m ≠ some t := fun h' => hmm (hinj m m0 t h' hm0)
          simp [beq_false_of_ne hne, beq_false_of_ne hmm]
      rw [sumFinW_congr r _ _ hterm, sumFinW_ite_eq_int r m0 (g t)]
    · have hforall : ∀ m : Fin r, phi m ≠ some t := fun m hm => hex ⟨m, hm⟩
      rw [hmiss t hforall]
      have hterm : ∀ m : Fin r, (if phi m == some t then (0 : Int) else 0) = 0 := fun m => by split <;> rfl
      rw [sumFinW_congr r _ _ hterm, sumFinW_zero]
  rw [h1, sumFinW_swap_int]
  apply sumFinW_congr; intro m
  cases hm : phi m with
  | none =>
    rw [hnone m hm]
    have hterm : ∀ t : Fin A, (if (none : Option (Fin A)) == some t then g t else 0) = 0 := by
      intro t; simp
    rw [sumFinW_congr A _ _ hterm, sumFinW_zero]
  | some t0 =>
    have hterm : ∀ t : Fin A, (if (some t0 : Option (Fin A)) == some t then g t else 0) =
        (if t == t0 then g t0 else 0) := by
      intro t
      by_cases htt : t = t0
      · subst htt; simp
      · have hne : (some t0 : Option (Fin A)) ≠ some t := fun h => htt (Option.some.inj h).symm
        simp [beq_false_of_ne hne, beq_false_of_ne htt]
    rw [sumFinW_congr A _ _ hterm, sumFinW_ite_eq_int A t0 (g t0), hhit m t0 hm]

/-! ## 3. Canonical Strictly Increasing Enumeration (`sortedTupleOfPred`) and Insertion -/

/-- Canonical strictly increasing enumeration of `M : Fin P → Bool` as `Fin (cardBool M) → Fin P`. -/
def sortedTupleOfPred {P : Nat} (M : Fin P → Bool) (i : Fin (cardBool M)) : Fin P :=
  (trueElems M).get ⟨i.val, by rw [length_trueElems]; exact i.isLt⟩

private theorem pairwise_get_rel {α : Type} {R : α → α → Prop} :
    ∀ (l : List α), List.Pairwise R l →
      ∀ (i j : Fin l.length), i.val < j.val → R (l.get i) (l.get j)
  | [], _, i, _, _ => Fin.elim0 i
  | x :: xs, hpw, ⟨0, _⟩, ⟨j + 1, hj⟩, _ => by
    have hmem : (x :: xs).get ⟨j + 1, hj⟩ ∈ xs := List.get_mem xs ⟨j, by simpa using hj⟩
    exact (List.pairwise_cons.mp hpw).1 _ hmem
  | _ :: xs, hpw, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hij =>
    pairwise_get_rel xs (List.pairwise_cons.mp hpw).2 ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (Nat.lt_of_succ_lt_succ hij)
  | _ :: _, _, ⟨_, _⟩, ⟨0, _⟩, hij => absurd hij (Nat.not_lt_zero _)

theorem sortedTupleOfPred_strictMono {P : Nat} (M : Fin P → Bool) :
    ∀ i j : Fin (cardBool M), i.val < j.val →
      (sortedTupleOfPred M i).val < (sortedTupleOfPred M j).val := by
  intro i j hij
  unfold sortedTupleOfPred
  exact pairwise_get_rel (trueElems M) (pairwise_lt_trueElems M)
    ⟨i.val, by rw [length_trueElems]; exact i.isLt⟩
    ⟨j.val, by rw [length_trueElems]; exact j.isLt⟩ hij

theorem sortedTupleOfPred_mem {P : Nat} (M : Fin P → Bool) (i : Fin (cardBool M)) :
    M (sortedTupleOfPred M i) = true := by
  unfold sortedTupleOfPred
  exact (mem_trueElems_iff M _).mp (List.get_mem (trueElems M) _)

theorem mem_sortedTupleOfPred_iff {P : Nat} (M : Fin P → Bool) (p : Fin P) :
    M p = true ↔ ∃ i : Fin (cardBool M), sortedTupleOfPred M i = p := by
  constructor
  · intro hp
    have hmem : p ∈ trueElems M := (mem_trueElems_iff M p).mpr hp
    rcases List.get_of_mem hmem with ⟨idx, hget⟩
    exact ⟨⟨idx.val, by rw [← length_trueElems]; exact idx.isLt⟩, hget⟩
  · rintro ⟨i, rfl⟩
    exact sortedTupleOfPred_mem M i

theorem tupleMask_sortedTupleOfPred {P : Nat} (M : Fin P → Bool) :
    tupleMask (sortedTupleOfPred M) (fun _ => true) = M := by
  have hinj : ∀ i j : Fin (cardBool M), sortedTupleOfPred M i = sortedTupleOfPred M j → i = j :=
    inj_of_strictMono (sortedTupleOfPred_strictMono M)
  funext p
  unfold tupleMask
  by_cases hp : M p = true
  · rcases (mem_sortedTupleOfPred_iff M p).mp hp with ⟨i0, hi0⟩
    have hsum : sumFin (cardBool M) (fun i => if true && (sortedTupleOfPred M i == p) then 1 else 0) =
        sumFin (cardBool M) (fun i => if i == i0 then 1 else 0) := by
      apply sumFin_congr; intro i
      by_cases hii : i = i0
      · subst hii; simp [hi0]
      · have hne : sortedTupleOfPred M i ≠ p := fun h => hii (hinj i i0 (h.trans hi0.symm))
        simp [beq_false_of_ne hne, beq_false_of_ne hii]
    rw [hsum, sumFin_ite_eq i0 (fun _ => 1), hp]
    decide
  · have hfalse : M p = false := by cases h : M p <;> simp_all
    have hsum : sumFin (cardBool M) (fun i => if true && (sortedTupleOfPred M i == p) then 1 else 0) =
        sumFin (cardBool M) (fun _ => 0) := by
      apply sumFin_congr; intro i
      have hne : sortedTupleOfPred M i ≠ p := fun h => by
        have ht := sortedTupleOfPred_mem M i; rw [h, hfalse] at ht; contradiction
      simp [beq_false_of_ne hne]
    rw [hsum, sumFin_zero, hfalse]
    rfl

/-- Drop slot `j : Fin (r + 1)` from a tuple `f : Fin (r + 1) → α`. -/
def dropSlot {r : Nat} {α : Type} (f : Fin (r + 1) → α) (j : Fin (r + 1)) (i : Fin r) : α :=
  if h : i.val < j.val then f ⟨i.val, by omega⟩ else f ⟨i.val + 1, by omega⟩

/-- Insert element `x : α` at position `pos : Fin (r + 1)` into a tuple `f : Fin r → α`. -/
def insertSlot {r : Nat} {α : Type} (f : Fin r → α) (pos : Fin (r + 1)) (x : α) (i : Fin (r + 1)) : α :=
  if hlt : i.val < pos.val then f ⟨i.val, by omega⟩
  else if heq : i.val = pos.val then x
  else f ⟨i.val - 1, by omega⟩

theorem dropSlot_insertSlot_self {r : Nat} {α : Type}
    (f : Fin r → α) (pos : Fin (r + 1)) (x : α) :
    dropSlot (insertSlot f pos x) pos = f := by
  funext ⟨iv, hiv⟩
  unfold dropSlot insertSlot
  by_cases h : iv < pos.val
  · simp only [h, ↓reduceDIte]
  · have hnotlt : ¬ (iv + 1 < pos.val) := by omega
    have hnoteq : ¬ (iv + 1 = pos.val) := by omega
    simp only [h, ↓reduceDIte, hnotlt, hnoteq, Nat.add_sub_cancel]

theorem dropSlot_strictMono {P r : Nat} (pts : Fin (r + 1) → Fin P)
    (hinc : ∀ a b : Fin (r + 1), a.val < b.val → (pts a).val < (pts b).val)
    (j : Fin (r + 1)) :
    ∀ a b : Fin r, a.val < b.val → (dropSlot pts j a).val < (dropSlot pts j b).val := by
  intro a b hab
  unfold dropSlot
  by_cases ha : a.val < j.val
  · by_cases hb : b.val < j.val
    · simp only [ha, hb, ↓reduceDIte]; exact hinc _ _ hab
    · simp only [ha, hb, ↓reduceDIte]; exact hinc _ _ (by dsimp; omega)
  · have hb : ¬ (b.val < j.val) := by omega
    simp only [ha, hb, ↓reduceDIte]; exact hinc _ _ (by dsimp; omega)

theorem tupleMask_dropSlot {P r : Nat} (pts : Fin (r + 1) → Fin P)
    (hinc : ∀ a b : Fin (r + 1), a.val < b.val → (pts a).val < (pts b).val)
    (j : Fin (r + 1)) :
    tupleMask (dropSlot pts j) (fun _ => true) = tupleMask pts (fun t => t != j) := by
  have hinj : ∀ a b : Fin (r + 1), pts a = pts b → a = b := inj_of_strictMono hinc
  have hinjd : ∀ a b : Fin r, dropSlot pts j a = dropSlot pts j b → a = b :=
    inj_of_strictMono (dropSlot_strictMono pts hinc j)
  funext p
  unfold tupleMask
  by_cases hex : ∃ i : Fin r, dropSlot pts j i = p
  · rcases hex with ⟨i0, hi0⟩
    have hsumL : sumFin r (fun i => if true && (dropSlot pts j i == p) then 1 else 0) = 1 := by
      have hc : sumFin r (fun i => if true && (dropSlot pts j i == p) then 1 else 0) =
          sumFin r (fun i => if i == i0 then 1 else 0) := by
        apply sumFin_congr; intro i
        by_cases hii : i = i0
        · subst hii; simp [hi0]
        · have hne : dropSlot pts j i ≠ p := fun h => hii (hinjd i i0 (h.trans hi0.symm))
          simp [beq_false_of_ne hne, beq_false_of_ne hii]
      rw [hc, sumFin_ite_eq i0 (fun _ => 1)]
    let t0 : Fin (r + 1) := if h : i0.val < j.val then ⟨i0.val, by omega⟩ else ⟨i0.val + 1, by omega⟩
    have ht0_ne : t0 ≠ j := by
      dsimp only [t0]; split
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
    have ht0_eq : pts t0 = p := by
      rw [← hi0]; unfold dropSlot; dsimp only [t0]; split <;> rfl
    have hsumR : sumFin (r + 1) (fun t => if (t != j) && (pts t == p) then 1 else 0) = 1 := by
      have hc : sumFin (r + 1) (fun t => if (t != j) && (pts t == p) then 1 else 0) =
          sumFin (r + 1) (fun t => if t == t0 then 1 else 0) := by
        apply sumFin_congr; intro t
        by_cases htt : t = t0
        · subst htt; simp [ht0_eq, bne_iff_ne.mpr ht0_ne]
        · have hne : pts t ≠ p := fun h => htt (hinj t t0 (h.trans ht0_eq.symm))
          simp [beq_false_of_ne hne, beq_false_of_ne htt]
      rw [hc, sumFin_ite_eq t0 (fun _ => 1)]
    rw [hsumL, hsumR]
  · have hsumL : sumFin r (fun i => if true && (dropSlot pts j i == p) then 1 else 0) = 0 := by
      have hc : sumFin r (fun i => if true && (dropSlot pts j i == p) then 1 else 0) =
          sumFin r (fun _ => 0) := by
        apply sumFin_congr; intro i
        have hne : dropSlot pts j i ≠ p := fun h => hex ⟨i, h⟩
        simp [beq_false_of_ne hne]
      rw [hc, sumFin_zero]
    have hsumR : sumFin (r + 1) (fun t => if (t != j) && (pts t == p) then 1 else 0) = 0 := by
      have hc : sumFin (r + 1) (fun t => if (t != j) && (pts t == p) then 1 else 0) =
          sumFin (r + 1) (fun _ => 0) := by
        apply sumFin_congr; intro t
        by_cases htj : t = j
        · subst htj; simp
        · have hne : pts t ≠ p := by
            intro hp
            by_cases hlt : t.val < j.val
            · exact hex ⟨⟨t.val, by omega⟩, by unfold dropSlot; simp [hlt, hp]⟩
            · have hgt : j.val < t.val := by
                have hne_v : t.val ≠ j.val := fun hv => htj (Fin.ext hv)
                omega
              have hnotlt : ¬ (t.val - 1 < j.val) := by omega
              have hidx : (⟨t.val - 1 + 1, by omega⟩ : Fin (r + 1)) = t := Fin.ext (by dsimp; omega)
              exact hex ⟨⟨t.val - 1, by omega⟩, by unfold dropSlot; simp [hnotlt, hidx, hp]⟩
          simp [beq_false_of_ne hne]
      rw [hc, sumFin_zero]
    rw [hsumL, hsumR]

/-- Compute insertion index of `q` into a sorted tuple `pts` (number of elements strictly less than `q`). -/
def insertPosOf {P r : Nat} (pts : Fin r → Fin P) (q : Fin P) : Fin (r + 1) :=
  ⟨sumFin r (fun i => if (pts i).val < q.val then 1 else 0), by
    have hle : ∀ (m : Nat) (f : Fin m → Bool), sumFin m (fun i => if f i then 1 else 0) ≤ m := by
      intro m; induction m with
      | zero => intro _; exact Nat.le_refl 0
      | succ n ih =>
        intro f; simp only [sumFin]
        have := ih (fun i => f i.castSucc)
        cases f (Fin.last n) <;> simp <;> omega
    have := hle r (fun i => decide ((pts i).val < q.val))
    have heq : sumFin r (fun i => if (pts i).val < q.val then 1 else 0) =
        sumFin r (fun i => if decide ((pts i).val < q.val) then 1 else 0) := by
      apply sumFin_congr; intro i; by_cases h : (pts i).val < q.val <;> simp [h]
    omega⟩

theorem insertSlot_strictMono {P r : Nat}
    (pts : Fin r → Fin P)
    (hinc : ∀ a b : Fin r, a.val < b.val → (pts a).val < (pts b).val)
    (q : Fin P) (pos : Fin (r + 1))
    (hleft : ∀ i : Fin r, i.val < pos.val → (pts i).val < q.val)
    (hright : ∀ i : Fin r, pos.val ≤ i.val → q.val < (pts i).val) :
    ∀ a b : Fin (r + 1), a.val < b.val →
      (insertSlot pts pos q a).val < (insertSlot pts pos q b).val := by
  intro a b hab
  unfold insertSlot
  by_cases ha1 : a.val < pos.val
  · simp only [ha1, ↓reduceDIte]
    by_cases hb1 : b.val < pos.val
    · simp only [hb1, ↓reduceDIte]; exact hinc _ _ hab
    · by_cases hb2 : b.val = pos.val
      · simp only [hb2, Nat.lt_irrefl, ↓reduceDIte]; exact hleft ⟨a.val, by omega⟩ ha1
      · simp only [hb1, hb2, ↓reduceDIte]; exact hinc _ _ (by dsimp; omega)
  · have hb1 : ¬ (b.val < pos.val) := by omega
    have hb2 : ¬ (b.val = pos.val) := by omega
    by_cases ha2 : a.val = pos.val
    · simp only [ha2, hb1, hb2, Nat.lt_irrefl, ↓reduceDIte]; exact hright ⟨b.val - 1, by omega⟩ (by dsimp; omega)
    · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]; exact hinc _ _ (by dsimp; omega)

/-! ## 4. Clean `K_4` and `Flower5` Even-Parity Elimination Steps -/

theorem evalPhys_evenParity_k4_step {N : Nat}
    (D : (Fin N → Bool) → Int)
    (hbell : ∀ u v : Fin (N + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (pts : Fin 4 → Fin (N + 1))
    (hinc : ∀ a b : Fin 4, a.val < b.val → (pts a).val < (pts b).val)
    (hsat : evalPhys D (fun X => Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X)) = 0) :
    evalPhys D (evenParityInt (tupleMask pts (fun _ => true))) = 0 := by
  have hinj : ∀ a b : Fin 4, pts a = pts b → a = b := inj_of_strictMono hinc
  have hpw : ∀ X : Fin (N + 1) → Bool,
      2 * Int.ofNat (starEntropy (tupleWeight pts (fun _ => 1)) X) =
        slotPairsSum 4 (fun _ _ => 1) (fun i => X (pts i)) -
        evenParityInt (tupleMask pts (fun _ => true)) X := by
    intro X
    rw [starEntropy_tupleWeight]
    let b : Fin 4 → Bool := fun i => X (pts i)
    have hbeq : (fun i : Fin 4 =>
        if i.val == 0 then b ⟨0, by decide⟩ else if i.val == 1 then b ⟨1, by decide⟩
        else if i.val == 2 then b ⟨2, by decide⟩ else b ⟨3, by decide⟩) = b := by
      funext ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 => rfl | m + 4 => omega
    have hid := slotK4_identity (b ⟨0, by decide⟩) (b ⟨1, by decide⟩) (b ⟨2, by decide⟩) (b ⟨3, by decide⟩)
    dsimp only at hid; rw [hbeq] at hid
    rw [hid]
    congr 1
    unfold slotEvenParityInt slotEvenParityNat evenParityInt evenParityNat
    rw [cardBool_tupleMask_and pts hinj (fun _ => true) X]
  have hev := congrArg (evalPhys D) (funext hpw)
  rw [evalPhys_smul, hsat, Int.mul_zero, evalPhys_sub,
      evalPhys_slotPairsSum_eq_zero D hbell pts hinc (fun _ _ => 1)] at hev
  omega

theorem evalPhys_evenParity_flower5_step {N : Nat}
    (D : (Fin N → Bool) → Int)
    (hbell : ∀ u v : Fin (N + 1), u ≠ v →
      evalPhys D (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (pts5 : Fin 5 → Fin (N + 1))
    (hinc5 : ∀ a b : Fin 5, a.val < b.val → (pts5 a).val < (pts5 b).val)
    (hIdx : Fin 5) (targetSlot : Fin 5)
    (hsat : evalPhys D (fun X => Int.ofNat (starEntropy (tupleWeight pts5 (flower5SlotW hIdx)) X)) = 0)
    (hothers : ∀ q : Fin 5, q ≠ targetSlot →
      evalPhys D (evenParityInt (tupleMask (dropSlot pts5 q) (fun _ => true))) = 0) :
    evalPhys D (evenParityInt (tupleMask (dropSlot pts5 targetSlot) (fun _ => true))) = 0 := by
  have hinj5 : ∀ a b : Fin 5, pts5 a = pts5 b → a = b := inj_of_strictMono hinc5
  have hpw : ∀ X : Fin (N + 1) → Bool,
      4 * Int.ofNat (starEntropy (tupleWeight pts5 (flower5SlotW hIdx)) X) =
        slotPairsSum 5 (fun i j => if i == hIdx || j == hIdx then 3 else 1) (fun i => X (pts5 i)) -
        sumFinW 5 (fun q => (if q == hIdx then (-1 : Int) else 1) *
          evenParityInt (tupleMask (dropSlot pts5 q) (fun _ => true)) X) := by
    intro X
    rw [starEntropy_tupleWeight]
    let b : Fin 5 → Bool := fun i => X (pts5 i)
    have hbeq : (fun i : Fin 5 =>
        if i.val == 0 then b ⟨0, by decide⟩ else if i.val == 1 then b ⟨1, by decide⟩
        else if i.val == 2 then b ⟨2, by decide⟩ else if i.val == 3 then b ⟨3, by decide⟩
        else b ⟨4, by decide⟩) = b := by
      funext ⟨iv, hiv⟩; match iv with | 0 | 1 | 2 | 3 | 4 => rfl | m + 5 => omega
    have hid := slotFlower5_identity hIdx (b ⟨0, by decide⟩) (b ⟨1, by decide⟩)
      (b ⟨2, by decide⟩) (b ⟨3, by decide⟩) (b ⟨4, by decide⟩)
    dsimp only at hid; rw [hbeq] at hid
    rw [hid]
    congr 1
    apply sumFinW_congr; intro q; congr 1
    rw [tupleMask_dropSlot pts5 hinc5 q]
    unfold slotEvenParityInt slotEvenParityNat evenParityInt evenParityNat
    rw [cardBool_tupleMask_and pts5 hinj5 (fun t => t != q) X]
  have hev := congrArg (evalPhys D) (funext hpw)
  rw [evalPhys_smul, hsat, Int.mul_zero, evalPhys_sub,
      evalPhys_slotPairsSum_eq_zero D hbell pts5 hinc5 _,
      evalPhys_sumFinW] at hev
  have hsum : sumFinW 5 (fun q =>
      evalPhys D (fun X => (if q == hIdx then (-1 : Int) else 1) *
        evenParityInt (tupleMask (dropSlot pts5 q) (fun _ => true)) X)) =
      (if targetSlot == hIdx then (-1 : Int) else 1) *
        evalPhys D (evenParityInt (tupleMask (dropSlot pts5 targetSlot) (fun _ => true))) := by
    have hterm : ∀ q : Fin 5,
        evalPhys D (fun X => (if q == hIdx then (-1 : Int) else 1) *
          evenParityInt (tupleMask (dropSlot pts5 q) (fun _ => true)) X) =
        if q == targetSlot then
          (if targetSlot == hIdx then (-1 : Int) else 1) *
            evalPhys D (evenParityInt (tupleMask (dropSlot pts5 targetSlot) (fun _ => true)))
        else 0 := by
      intro q
      rw [evalPhys_smul]
      by_cases hqt : q = targetSlot
      · subst hqt; simp
      · rw [hothers q hqt, Int.mul_zero, beq_false_of_ne hqt]; rfl
    rw [sumFinW_congr 5 _ _ hterm, sumFinW_ite_eq_int 5 targetSlot]
  rw [hsum] at hev
  cases hth : (targetSlot == hIdx) <;> rw [hth] at hev <;> simp at hev <;> omega

/-! ## 5. Zero-Separating Flower Saturation & 3-Line Monotonicity Criterion -/

/-- Any superbalanced inequality is saturated by every flower star `wFlower M h` (`|M| ≥ 4`)
    having zero separating terms in `L ++ R`. -/
theorem flower_zero_sep_saturates {N : Nat}
    (L R : List (Nat × (Fin (N + 1) → Bool)))
    (_hpurL : ∀ e ∈ L, e.2 (Fin.last N) = false)
    (_hpurR : ∀ e ∈ R, e.2 (Fin.last N) = false)
    (Q : (Fin N → Bool) → Int)
    (hQ : ∀ S : (Fin (N + 1) → Bool) → Int, evalPhys Q S = evalWeightedTerms S L - evalWeightedTerms S R)
    (hsuper : ∀ u v : Fin (N + 1), u ≠ v →
      evalPhys Q (fun X => Int.ofNat (boolDist (X u) (X v))) = 0)
    (M : Fin (N + 1) → Bool) (h : Fin (N + 1))
    (hM : M h = true) (hcard : 4 ≤ cardBool M)
    (hzeroL : ∀ e ∈ L, isSeparating M h e.2 = false)
    (hzeroR : ∀ e ∈ R, isSeparating M h e.2 = false) :
    evalPhys Q (fun X => Int.ofNat (starEntropy (wFlower M h) X)) = 0 := by
  let Sbell : (Fin (N + 1) → Bool) → Int :=
    fun X => sumFinW (N + 1) (fun q => if M q && (q != h) then Int.ofNat (boolDist (X h) (X q)) else 0)
  have hS_eq : ∀ X : Fin (N + 1) → Bool, isSeparating M h X = false →
      Int.ofNat (starEntropy (wFlower M h) X) = Sbell X := by
    intro X hns
    have hfl := starEntropy_wFlower_add_two_sep M h hM hcard X
    unfold sepFun at hfl
    rw [hns] at hfl
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hfl
    rw [hfl]
    -- Convert `Int.ofNat (sumFin ...)` to `sumFinW ...`
    have hconv : ∀ (m : Nat) (f : Fin m → Nat),
        Int.ofNat (sumFin m f) = sumFinW m (fun i => Int.ofNat (f i)) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ n ih =>
        intro f; simp only [sumFin, sumFinW, ← ih (fun i => f i.castSucc)]
        simp [Int.ofNat_eq_natCast, Int.natCast_add]
    rw [hconv]
    apply sumFinW_congr; intro q; split <;> rfl
  have hEvBell : evalPhys Q Sbell = 0 := by
    dsimp only [Sbell]
    rw [evalPhys_sumFinW]
    have hz : ∀ q : Fin (N + 1),
        evalPhys Q (fun X => if M q && (q != h) then Int.ofNat (boolDist (X h) (X q)) else 0) = 0 := by
      intro q
      by_cases hcond : (M q && (q != h)) = true
      · simp only [hcond, ↓reduceIte]
        have hne : h ≠ q := by
          have hb : (q != h) = true := (Bool.and_eq_true _ _).mp hcond |>.2
          exact (bne_iff_ne.mp hb).symm
        exact hsuper h q hne
      · have hcf : (M q && (q != h)) = false := by
          cases hc : (M q && (q != h)) <;> simp_all
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        exact evalPhys_zero Q
    rw [sumFinW_congr (N + 1) _ (fun _ => (0 : Int)) hz, sumFinW_zero]
  rw [hQ, evalWeightedTerms_congr _ Sbell L (fun e he => hS_eq e.2 (hzeroL e he)),
      evalWeightedTerms_congr _ Sbell R (fun e he => hS_eq e.2 (hzeroR e he)),
      ← hQ Sbell]
  exact hEvBell

/-- 3-line monotonicity criterion: if `h0, h1, h2 ∈ M` are distinct and `X` is monotone
    (either non-decreasing or non-increasing) along `(h0, h1, h2)`, then `X` cannot separate `h1` from `M`. -/
theorem monotone_middle_not_sep {P : Nat}
    (M X : Fin P → Bool) (h0 h1 h2 : Fin P)
    (hm0 : M h0 = true) (hm2 : M h2 = true)
    (hne01 : h0 ≠ h1) (hne21 : h2 ≠ h1)
    (hmono : ((X h0 = true → X h1 = true) ∧ (X h1 = true → X h2 = true)) ∨
             ((X h2 = true → X h1 = true) ∧ (X h1 = true → X h0 = true))) :
    isSeparating M h1 X = false := by
  cases hs : isSeparating M h1 X with
  | false => rfl
  | true =>
    exfalso
    unfold isSeparating at hs
    have hall := allFin_eq_true_iff.mp hs
    have h0diff : X h0 ≠ X h1 := by
      have := hall h0; simp [hm0, bne_iff_ne.mpr hne01] at this; exact this
    have h2diff : X h2 ≠ X h1 := by
      have := hall h2; simp [hm2, bne_iff_ne.mpr hne21] at this; exact this
    rcases hmono with ⟨h01, h12⟩ | ⟨h21, h10⟩ <;>
      cases hx0 : X h0 <;> cases hx1 : X h1 <;> cases hx2 : X h2 <;> simp_all

/-! ## 6. Generic Conical Indecomposability & No Two-Stage `l1` Split from Hyperplane Uniqueness -/

/-- Any primitive valid facet whose saturating positive-weight star graphs span its hyperplane
    is conically indecomposable over integer star-valid functionals. -/
theorem facet_conical_indecomposable {N : Nat}
    (Q : (Fin N → Bool) → Int)
    (A_prim : Fin N → Bool) (hQ_prim : Q A_prim = 1)
    (hspan : ∀ D : (Fin N → Bool) → Int, D (fun _ => false) = 0 →
      (∀ w : Fin (N + 1) → Nat,
        evalPhys Q (fun X => Int.ofNat (starEntropy w X)) = 0 →
        evalPhys D (fun X => Int.ofNat (starEntropy w X)) = 0) →
      ∃ c : Int, ∀ A, D A = c * Q A)
    (Q1 Q2 : (Fin N → Bool) → Int)
    (hsum : ∀ A, Q A = Q1 A + Q2 A)
    (h01 : Q1 (fun _ => false) = 0)
    (h02 : Q2 (fun _ => false) = 0)
    (hnn1 : ∀ w : Fin (N + 1) → Nat, 0 ≤ evalPhys Q1 (fun X => Int.ofNat (starEntropy w X)))
    (hnn2 : ∀ w : Fin (N + 1) → Nat, 0 ≤ evalPhys Q2 (fun X => Int.ofNat (starEntropy w X))) :
    ∃ c1 c2 : Int, c1 + c2 = 1 ∧ (∀ A, Q1 A = c1 * Q A) ∧ (∀ A, Q2 A = c2 * Q A) := by
  have hQ_eq : Q = fun A => Q1 A + Q2 A := funext hsum
  have hsat1 : ∀ w : Fin (N + 1) → Nat,
      evalPhys Q (fun X => Int.ofNat (starEntropy w X)) = 0 →
      evalPhys Q1 (fun X => Int.ofNat (starEntropy w X)) = 0 := by
    intro w hQ0
    rw [hQ_eq, evalPhys_add_left_fn] at hQ0
    have h1 := hnn1 w; have h2 := hnn2 w; omega
  have hsat2 : ∀ w : Fin (N + 1) → Nat,
      evalPhys Q (fun X => Int.ofNat (starEntropy w X)) = 0 →
      evalPhys Q2 (fun X => Int.ofNat (starEntropy w X)) = 0 := by
    intro w hQ0
    rw [hQ_eq, evalPhys_add_left_fn] at hQ0
    have h1 := hnn1 w; have h2 := hnn2 w; omega
  rcases hspan Q1 h01 hsat1 with ⟨c1, hc1⟩
  rcases hspan Q2 h02 hsat2 with ⟨c2, hc2⟩
  refine ⟨c1, c2, ?_, hc1, hc2⟩
  have hp := hsum A_prim
  rw [hQ_prim, hc1 A_prim, hc2 A_prim, hQ_prim] at hp
  omega

/-- No primitive facet with hyperplane-spanning saturating stars and a strictly positive star witness
    admits a nontrivial two-stage weighted-Hamming (`l1`) feed-forward split `Q = Q1 + Q2`. -/
theorem facet_no_l1_split {N L1 K R1 L2 R2 : Nat}
    (Q : (Fin N → Bool) → Int)
    (A_prim : Fin N → Bool) (hQ_prim : Q A_prim = 1)
    (wPos : Fin (N + 1) → Nat) (hQ_pos : 0 < evalPhys Q (fun X => Int.ofNat (starEntropy wPos X)))
    (hspan : ∀ D : (Fin N → Bool) → Int, D (fun _ => false) = 0 →
      (∀ w : Fin (N + 1) → Nat,
        evalPhys Q (fun X => Int.ofNat (starEntropy w X)) = 0 →
        evalPhys D (fun X => Int.ofNat (starEntropy w X)) = 0) →
      ∃ c : Int, ∀ A, D A = c * Q A)
    (wL1 : Fin L1 → Nat) (wC : Fin K → Nat) (wR1 : Fin R1 → Nat)
    (wL2 : Fin L2 → Nat) (wR2 : Fin R2 → Nat)
    (f1 : (Fin L1 → Bool) → (Fin K → Bool) × (Fin R1 → Bool))
    (f2 : (Fin K → Bool) → (Fin L2 → Bool) → (Fin R2 → Bool))
    (subL1 : Fin L1 → (Fin (N + 1) → Bool))
    (subL2 : Fin L2 → (Fin (N + 1) → Bool))
    (hsplit : FeedForwardSplit wL1 wC wR1 wL2 wR2 f1 f2 subL1 subL2)
    (hQ_eq : ∀ A, Q A = ffQTot wL1 wR1 wL2 wR2 f1 f2 subL1 subL2 A) :
    (∀ A, ffQ1 wL1 wC wR1 f1 subL1 A = 0) ∨
    (∀ A, ffQ2 wC wL2 wR2 f1 f2 subL1 subL2 A = 0) := by
  rcases hsplit with ⟨hsum, ⟨h01, h02, _⟩, hval1, hval2, _, _, _⟩
  have hstar1 : ∀ w : Fin (N + 1) → Nat,
      0 ≤ evalPhys (ffQ1 wL1 wC wR1 f1 subL1) (fun X => Int.ofNat (starEntropy w X)) := by
    intro w
    have heq : (fun X => Int.ofNat (starEntropy w X)) =
        (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (N + 1)) X)) := by
      funext X; rw [minCutEntropy_starFlowerEdges_eq]
    rw [heq]; exact hval1 (starFlowerEdges w) (starFlowerBdyRegion (N + 1))
  have hstar2 : ∀ w : Fin (N + 1) → Nat,
      0 ≤ evalPhys (ffQ2 wC wL2 wR2 f1 f2 subL1 subL2) (fun X => Int.ofNat (starEntropy w X)) := by
    intro w
    have heq : (fun X => Int.ofNat (starEntropy w X)) =
        (fun X => Int.ofNat (minCutEntropy (starFlowerEdges w) (starFlowerBdyRegion (N + 1)) X)) := by
      funext X; rw [minCutEntropy_starFlowerEdges_eq]
    rw [heq]; exact hval2 (starFlowerEdges w) (starFlowerBdyRegion (N + 1))
  rcases facet_conical_indecomposable Q A_prim hQ_prim hspan
      (ffQ1 wL1 wC wR1 f1 subL1) (ffQ2 wC wL2 wR2 f1 f2 subL1 subL2)
      (fun A => (hQ_eq A).trans (hsum A)) h01 h02 hstar1 hstar2 with ⟨c1, c2, h12, hc1, hc2⟩
  have h1pos : 0 ≤ c1 * evalPhys Q (fun X => Int.ofNat (starEntropy wPos X)) := by
    rw [← evalPhys_smul_left_fn, ← funext hc1]; exact hstar1 wPos
  have h2pos : 0 ≤ c2 * evalPhys Q (fun X => Int.ofNat (starEntropy wPos X)) := by
    rw [← evalPhys_smul_left_fn, ← funext hc2]; exact hstar2 wPos
  have hc1_nn : 0 ≤ c1 := by
    by_cases hge : 0 ≤ c1
    · exact hge
    · have hneg : c1 ≤ -1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hneg (Int.le_of_lt hQ_pos)
      omega
  have hc2_nn : 0 ≤ c2 := by
    by_cases hge : 0 ≤ c2
    · exact hge
    · have hneg : c2 ≤ -1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_right hneg (Int.le_of_lt hQ_pos)
      omega
  have hcases : c1 = 0 ∨ c2 = 0 := by omega
  rcases hcases with rfl | rfl
  · left; intro A; rw [hc1 A, Int.zero_mul]
  · right; intro A; rw [hc2 A, Int.zero_mul]

end HECK24

end

end Papers.hec_ladder_facets
