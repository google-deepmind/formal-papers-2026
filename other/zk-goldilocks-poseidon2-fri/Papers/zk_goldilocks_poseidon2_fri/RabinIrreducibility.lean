/-
Copyright (c) 2026 Haris Mekic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haris Mekic
-/
module

public import Papers.zk_goldilocks_poseidon2_fri.GoldilocksField

/-!
# Choice-Free Certificate-Verified Rabin Irreducibility over `F_{pGl}`

Formalizes univariate polynomial arithmetic over `F_{pGl}`, Euclidean division,
extended GCD, finite-field Fermat's Little Theorem in `F_{pGl}[X]/(g0)`,
characteristic-`pGl` Frobenius linearity, and certificate-verified Rabin
irreducibility over `F_{pGl}` (`<= {propext, Quot.sound}`).
-/

public section

namespace Papers.zk_goldilocks_poseidon2_fri

-- ============================================================================
-- Section 1: Polynomial Arithmetic over `F_{pGl}` (`List Nat` mod `pGl`)
-- ============================================================================

/-- Canonicalize a polynomial over `F_{pGl}` by reducing coefficients mod `pGl`
    and stripping trailing zeros. -/
@[expose] def pTrim : List Nat → List Nat
  | [] => []
  | c :: cs =>
    let t := pTrim cs
    if t.isEmpty && (c % pGl == 0) then [] else (c % pGl) :: t

/-- Extract the `i`-th coefficient of a polynomial (zero beyond length). -/
@[expose] def pCoeff : List Nat → Nat → Nat
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, i + 1 => pCoeff cs i

/-- Raw coefficient-wise polynomial addition. -/
@[expose] def pAddRaw : List Nat → List Nat → List Nat
  | [], ys => ys.map (· % pGl)
  | xs, [] => xs.map (· % pGl)
  | x :: xs, y :: ys => ((x + y) % pGl) :: pAddRaw xs ys

/-- Canonical polynomial addition over `F_{pGl}`. -/
@[expose] def pAdd (a b : List Nat) : List Nat := pTrim (pAddRaw a b)

/-- Raw polynomial scalar multiplication. -/
@[expose] def pScaleRaw (c : Nat) (a : List Nat) : List Nat :=
  a.map (fun x => (c * x) % pGl)

/-- Canonical polynomial scalar multiplication over `F_{pGl}`. -/
@[expose] def pScale (c : Nat) (a : List Nat) : List Nat := pTrim (pScaleRaw c a)

/-- Canonical polynomial negation over `F_{pGl}`. -/
@[expose] def pNeg (a : List Nat) : List Nat := pScale (pGl - 1) a

/-- Canonical polynomial subtraction over `F_{pGl}`. -/
@[expose] def pSub (a b : List Nat) : List Nat := pAdd a (pNeg b)

/-- Raw schoolbook polynomial multiplication. -/
@[expose] def pMulRaw : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, b => pAddRaw (pScaleRaw a b) (0 :: pMulRaw as b)

/-- Canonical polynomial multiplication over `F_{pGl}`. -/
@[expose] def pMul (a b : List Nat) : List Nat := pTrim (pMulRaw a b)

/-- Shift polynomial by `X^k` (prepend `k` zeros). -/
@[expose] def pShift : Nat → List Nat → List Nat
  | 0, a => a
  | k + 1, a => 0 :: pShift k a

/-- Polynomial equality modulo `pGl`. -/
@[expose] def pEqMod (a b : List Nat) : Bool := pTrim a == pTrim b

/-- Polynomial degree (`0` for constants and zero polynomial). -/
@[expose] def pDeg (a : List Nat) : Nat := (pTrim a).length - 1

/-- Leading coefficient of a trimmed polynomial (`0` if zero polynomial). -/
@[expose] def pLead (a : List Nat) : Nat :=
  match pTrim a with
  | [] => 0
  | x :: xs => (x :: xs).getLast (by intro h; cases h)

/-- Monic predicate (`pLead a = 1`). -/
@[expose] def pIsMonic (a : List Nat) : Bool := pLead a == 1

/-- Polynomial exponentiation over `F_{pGl}`. -/
@[expose] def pPow (a : List Nat) : Nat → List Nat
  | 0 => [1]
  | n + 1 => pMul a (pPow a n)

/-- Polynomial composition `g(h)` via Horner's rule over `F_{pGl}`. -/
@[expose] def pEvalPoly : List Nat → List Nat → List Nat
  | [], _ => []
  | c :: cs, h => pAdd [c] (pMul h (pEvalPoly cs h))

/-- Polynomial divisibility over `F_{pGl}`. -/
@[expose] def pDvd (g f : List Nat) : Prop :=
  ∃ q : List Nat, pTrim f = pTrim (pMul q g)

/-- Irreducibility over `F_{pGl}`: monic of degree `≥ 1` with no proper factorization. -/
@[expose] def IsIrreducibleOverGl (f : List Nat) : Prop :=
  2 ≤ (pTrim f).length ∧ pLead f = 1 ∧
  ∀ g h : List Nat, pTrim f = pTrim (pMul g h) →
    (pTrim g).length ≤ 1 ∨ (pTrim h).length ≤ 1

-- ============================================================================
-- Section 2: `pTrim` & Ring Laws over `F_{pGl}[X]`
-- ============================================================================

private theorem pCoeff_nil (i : Nat) : pCoeff [] i = 0 := by
  cases i <;> rfl

private theorem pCoeff_ge_len (l : List Nat) (i : Nat) (hi : l.length ≤ i) :
    pCoeff l i = 0 := by
  induction l generalizing i with
  | nil => exact pCoeff_nil i
  | cons _ _ ih =>
    cases i with
    | zero => simp at hi
    | succ k => exact ih k (by simp at hi; omega)

private theorem pCoeff_pTrim (a : List Nat) (i : Nat) :
    pCoeff (pTrim a) i = pCoeff a i % pGl := by
  induction a generalizing i with
  | nil => simp [pTrim, pCoeff_nil]
  | cons c cs ih =>
    unfold pTrim; dsimp only
    by_cases hEmpty : (pTrim cs).isEmpty = true ∧ c % pGl = 0
    · have hb : ((pTrim cs).isEmpty && (c % pGl == 0)) = true := by
        rw [Bool.and_eq_true, beq_iff_eq]; exact hEmpty
      rw [hb]
      have hnil : pTrim cs = [] := by
        cases htr : pTrim cs with
        | nil => rfl
        | cons _ _ => rw [htr] at hEmpty; simp at hEmpty
      cases i with
      | zero => simp [pCoeff, hEmpty.2]
      | succ k =>
        have hk := ih k
        rw [hnil, pCoeff_nil] at hk
        simp [pCoeff, ← hk]
    · have hb : ((pTrim cs).isEmpty && (c % pGl == 0)) = false := by
        by_cases he : (pTrim cs).isEmpty = true
        · have hc : c % pGl ≠ 0 := fun h => hEmpty ⟨he, h⟩
          simp [he, beq_false_of_ne hc]
        · have he' : (pTrim cs).isEmpty = false := by
            cases hb' : (pTrim cs).isEmpty <;> simp_all
          simp [he']
      rw [hb]
      cases i with
      | zero => rfl
      | succ k => exact ih k

theorem pTrim_lt (a : List Nat) : ∀ x ∈ pTrim a, x < pGl := by
  induction a with
  | nil => intro x hx; cases hx
  | cons c cs ih =>
    intro x hx
    unfold pTrim at hx; dsimp only at hx
    cases h : ((pTrim cs).isEmpty && (c % pGl == 0))
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hx
      cases hx with
      | head => exact Nat.mod_lt _ pGl_pos
      | tail _ hmem => exact ih x hmem
    · simp only [h, ↓reduceIte] at hx
      cases hx

theorem pTrim_last_ne_zero (a : List Nat) (h : pTrim a ≠ []) :
    (pTrim a).getLast h ≠ 0 := by
  induction a with
  | nil => exact absurd rfl h
  | cons c cs ih =>
    by_cases hb : ((pTrim cs).isEmpty && (c % pGl == 0)) = true
    · exfalso
      apply h
      unfold pTrim; dsimp only
      simp only [hb, ↓reduceIte]
    · have hb' : ((pTrim cs).isEmpty && (c % pGl == 0)) = false := by
        cases h0 : ((pTrim cs).isEmpty && (c % pGl == 0)) <;> simp_all
      have hsub : pTrim (c :: cs) = (c % pGl) :: pTrim cs := by
        conv => lhs; unfold pTrim
        dsimp only
        rw [hb']
        rfl
      cases hcs : pTrim cs with
      | nil =>
        have hc : c % pGl ≠ 0 := by
          intro hc0
          have he : (pTrim cs).isEmpty = true := by rw [hcs]; rfl
          have hbe : ((pTrim cs).isEmpty && (c % pGl == 0)) = true := by rw [he, hc0]; rfl
          exact hb hbe
        have hget : (pTrim (c :: cs)).getLast h = c % pGl := by
          simp only [hsub, hcs, List.getLast_singleton]
        rw [hget]; exact hc
      | cons y ys =>
        have hne : pTrim cs ≠ [] := by rw [hcs]; intro he; cases he
        have ih1 := ih hne
        have hget : (pTrim (c :: cs)).getLast h = (pTrim cs).getLast hne := by
          simp only [hsub, hcs]
          exact List.getLast_cons (by intro he; cases he)
        rw [hget]; exact ih1

private theorem pTrim_eq_of_coeff_eq :
    ∀ a b : List Nat,
      (∀ i : Nat, pCoeff a i % pGl = pCoeff b i % pGl) →
      pTrim a = pTrim b := by
  intro a
  induction a with
  | nil =>
    intro b hcoeff
    induction b with
    | nil => rfl
    | cons y ys ihb =>
      have hy : y % pGl = 0 := (hcoeff 0).symm
      have hys : ∀ i, pCoeff ([] : List Nat) i % pGl = pCoeff ys i % pGl := fun i => hcoeff (i + 1)
      have htr : pTrim ys = [] := (ihb hys).symm
      unfold pTrim; dsimp only
      have he : (pTrim ys).isEmpty = true := by rw [htr]; rfl
      have hbe : ((pTrim ys).isEmpty && (y % pGl == 0)) = true := by
        rw [he, hy]; rfl
      rw [hbe]
      rfl
  | cons x xs iha =>
    intro b hcoeff
    cases b with
    | nil =>
      have hx0 : x % pGl = 0 := hcoeff 0
      have hxs : ∀ i, pCoeff xs i % pGl = pCoeff ([] : List Nat) i % pGl := fun i => hcoeff (i + 1)
      have htr : pTrim xs = [] := iha [] hxs
      unfold pTrim; dsimp only
      have he : (pTrim xs).isEmpty = true := by rw [htr]; rfl
      have hbe : ((pTrim xs).isEmpty && (x % pGl == 0)) = true := by
        rw [he, hx0]; rfl
      rw [hbe]
      rfl
    | cons y ys =>
      have hx0 : x % pGl = y % pGl := hcoeff 0
      have htail : pTrim xs = pTrim ys := iha ys (fun i => hcoeff (i + 1))
      unfold pTrim
      rw [hx0, htail]

theorem pTrim_eq_iff_coeff (a b : List Nat) :
    pTrim a = pTrim b ↔ ∀ i : Nat, pCoeff a i % pGl = pCoeff b i % pGl := by
  constructor
  · intro heq i
    have h1 := congrArg (fun xs => pCoeff xs i) heq
    rw [pCoeff_pTrim, pCoeff_pTrim] at h1
    exact h1
  · exact pTrim_eq_of_coeff_eq a b

theorem pTrim_pTrim (a : List Nat) : pTrim (pTrim a) = pTrim a := by
  rw [pTrim_eq_iff_coeff]
  intro i
  rw [pCoeff_pTrim, Nat.mod_mod]

theorem pEqMod_iff_pTrim (a b : List Nat) : pEqMod a b = true ↔ pTrim a = pTrim b := by
  unfold pEqMod
  exact beq_iff_eq

private theorem pCoeff_map_mod (l : List Nat) (i : Nat) :
    pCoeff (l.map (· % pGl)) i = pCoeff l i % pGl := by
  induction l generalizing i with
  | nil => simp [pCoeff_nil]
  | cons h t ih =>
    cases i with
    | zero => rfl
    | succ k => simp only [List.map, pCoeff]; exact ih k

private theorem pCoeff_pAddRaw (a b : List Nat) (i : Nat) :
    pCoeff (pAddRaw a b) i % pGl = (pCoeff a i + pCoeff b i) % pGl := by
  induction a generalizing b i with
  | nil =>
    cases b with
    | nil => simp [pAddRaw, pCoeff_nil]
    | cons y ys =>
      unfold pAddRaw
      rw [pCoeff_map_mod, Nat.mod_mod, pCoeff_nil, Nat.zero_add]
  | cons x xs iha =>
    cases b with
    | nil =>
      unfold pAddRaw
      rw [pCoeff_map_mod, Nat.mod_mod, pCoeff_nil, Nat.add_zero]
    | cons y ys =>
      cases i with
      | zero => simp [pAddRaw, pCoeff]
      | succ k => simp only [pAddRaw, pCoeff]; exact iha ys k

private theorem pCoeff_pScaleRaw (c : Nat) (a : List Nat) (i : Nat) :
    pCoeff (pScaleRaw c a) i % pGl = (c * pCoeff a i) % pGl := by
  induction a generalizing i with
  | nil => simp [pScaleRaw, pCoeff_nil]
  | cons x xs ih =>
    cases i with
    | zero => simp [pScaleRaw, pCoeff]
    | succ k => simp only [pScaleRaw, List.map, pCoeff]; exact ih k

theorem pCoeff_pAdd (a b : List Nat) (i : Nat) :
    pCoeff (pAdd a b) i = (pCoeff a i + pCoeff b i) % pGl := by
  unfold pAdd
  rw [pCoeff_pTrim, pCoeff_pAddRaw]

theorem pCoeff_pScale (c : Nat) (a : List Nat) (i : Nat) :
    pCoeff (pScale c a) i = (c * pCoeff a i) % pGl := by
  unfold pScale
  rw [pCoeff_pTrim, pCoeff_pScaleRaw]

theorem pCoeff_pNeg (a : List Nat) (i : Nat) :
    pCoeff (pNeg a) i = ((pGl - 1) * pCoeff a i) % pGl :=
  pCoeff_pScale (pGl - 1) a i

theorem pCoeff_pSub (a b : List Nat) (i : Nat) :
    pCoeff (pSub a b) i = glSub (pCoeff a i) (pCoeff b i) := by
  unfold pSub
  rw [pCoeff_pAdd, pCoeff_pNeg]
  have h : (pGl - 1) * pCoeff b i % pGl = (pGl - pCoeff b i % pGl) % pGl := by
    have hsum : (pCoeff b i % pGl + (pGl - 1) * (pCoeff b i % pGl)) % pGl = 0 := by
      have h1 : pCoeff b i % pGl + (pGl - 1) * (pCoeff b i % pGl) = pGl * (pCoeff b i % pGl) := by
        unfold pGl; omega
      rw [h1, Nat.mul_mod_right]
    have h2 : glAdd (pCoeff b i) ((pGl - 1) * pCoeff b i % pGl) = 0 := by
      have hm : (pGl - 1) * pCoeff b i % pGl = (pGl - 1) * (pCoeff b i % pGl) % pGl := by
        rw [Nat.mul_mod (pGl - 1) (pCoeff b i), ← Nat.mod_mod (pCoeff b i) pGl,
            ← Nat.mul_mod (pGl - 1) (pCoeff b i % pGl), Nat.mod_mod]
      have ha := Nat.add_mod (pCoeff b i % pGl) ((pGl - 1) * (pCoeff b i % pGl)) pGl
      rw [Nat.mod_mod] at ha
      unfold glAdd
      rw [hm, Nat.add_mod (pCoeff b i), Nat.mod_mod, ← ha, hsum]
    have hc := congrArg (glAdd (glNeg (pCoeff b i))) h2
    rw [← glAdd_assoc, glAdd_glNeg_left, glAdd_zero_left, glAdd_zero_right] at hc
    unfold glNorm glNeg at hc
    rw [Nat.mod_eq_of_lt (Nat.mod_lt _ pGl_pos), Nat.mod_eq_of_lt (Nat.mod_lt _ pGl_pos)] at hc
    exact hc
  unfold glSub
  rw [Nat.add_mod (pCoeff a i), h]
  simp only [Nat.add_mod, Nat.mod_mod]

private theorem ite_true' (p : Prop) [Decidable p] {α : Type _} (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

private theorem ite_false' (p : Prop) [Decidable p] {α : Type _} (h : ¬p) (a b : α) :
    (if p then a else b) = b := by simp [h]

private theorem mod_add_congr {a1 a2 b1 b2 : Nat}
    (ha : a1 % pGl = a2 % pGl) (hb : b1 % pGl = b2 % pGl) :
    (a1 + b1) % pGl = (a2 + b2) % pGl := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

private theorem mod_mul_congr {a1 a2 b1 b2 : Nat}
    (ha : a1 % pGl = a2 % pGl) (hb : b1 % pGl = b2 % pGl) :
    (a1 * b1) % pGl = (a2 * b2) % pGl := by
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

private theorem mod_add_left (x y : Nat) : (x % pGl + y) % pGl = (x + y) % pGl := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_add_right (x y : Nat) : (x + y % pGl) % pGl = (x + y) % pGl := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_mul_left (x y : Nat) : (x % pGl * y) % pGl = (x * y) % pGl := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mod_mul_right (x y : Nat) : (x * (y % pGl)) % pGl = (x * y) % pGl := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mod_mul_zero_left {x : Nat} (y : Nat) (hx : x % pGl = 0) :
    (x * y) % pGl = 0 := by
  rw [Nat.mul_mod, hx, Nat.zero_mul, Nat.zero_mod]

private theorem mod_mul_zero_right (x : Nat) {y : Nat} (hy : y % pGl = 0) :
    (x * y) % pGl = 0 := by
  rw [Nat.mul_mod, hy, Nat.mul_zero, Nat.zero_mod]

private theorem pCoeff_pAdd_mod (a b : List Nat) (i : Nat) :
    pCoeff (pAdd a b) i % pGl = (pCoeff a i + pCoeff b i) % pGl := by
  rw [pCoeff_pAdd, Nat.mod_mod]

private theorem pCoeff_pScale_mod (c : Nat) (a : List Nat) (i : Nat) :
    pCoeff (pScale c a) i % pGl = (c * pCoeff a i) % pGl := by
  rw [pCoeff_pScale, Nat.mod_mod]

private theorem pTrim_nil_eq : pTrim [] = [] := rfl
private theorem pTrim_pAdd (a b : List Nat) : pTrim (pAdd a b) = pAdd a b := pTrim_pTrim _
private theorem pTrim_pScale (c : Nat) (a : List Nat) : pTrim (pScale c a) = pScale c a :=
    pTrim_pTrim _
private theorem pTrim_pSub (a b : List Nat) : pTrim (pSub a b) = pSub a b := pTrim_pTrim _
private theorem pTrim_pMul (a b : List Nat) : pTrim (pMul a b) = pMul a b := pTrim_pTrim _

theorem pAdd_pTrim_left (a b : List Nat) : pAdd (pTrim a) b = pAdd a b := by
  rw [← pTrim_pAdd (pTrim a) b, ← pTrim_pAdd a b, pTrim_eq_iff_coeff]
  intro i
  rw [pCoeff_pAdd_mod, pCoeff_pAdd_mod, pCoeff_pTrim, mod_add_left]

theorem pAdd_pTrim_right (a b : List Nat) : pAdd a (pTrim b) = pAdd a b := by
  rw [← pTrim_pAdd a (pTrim b), ← pTrim_pAdd a b, pTrim_eq_iff_coeff]
  intro i
  rw [pCoeff_pAdd_mod, pCoeff_pAdd_mod, pCoeff_pTrim, mod_add_right]

theorem pAdd_comm (a b : List Nat) : pAdd a b = pAdd b a := by
  rw [← pTrim_pAdd a b, ← pTrim_pAdd b a, pTrim_eq_iff_coeff]
  intro i
  rw [pCoeff_pAdd, pCoeff_pAdd, Nat.add_comm]

theorem pAdd_assoc (a b c : List Nat) : pAdd (pAdd a b) c = pAdd a (pAdd b c) := by
  rw [← pTrim_pAdd (pAdd a b) c, ← pTrim_pAdd a (pAdd b c), pTrim_eq_iff_coeff]
  intro i
  rw [pCoeff_pAdd_mod, pCoeff_pAdd_mod, pCoeff_pAdd, pCoeff_pAdd, mod_add_left, mod_add_right,
    Nat.add_assoc]

theorem pAdd_zero_left (a : List Nat) : pAdd [] a = pTrim a := by
  rw [← pTrim_pAdd [] a, ← pTrim_pTrim a, pTrim_eq_iff_coeff]
  intro i
  rw [pCoeff_pAdd, pCoeff_pTrim, pCoeff_nil, Nat.zero_add, Nat.mod_mod]

theorem pAdd_zero_right (a : List Nat) : pAdd a [] = pTrim a := by
  rw [pAdd_comm, pAdd_zero_left]

theorem pAdd_neg_right (a : List Nat) : pAdd a (pNeg a) = [] := by
  rw [← pTrim_pAdd a (pNeg a), ← pTrim_nil_eq, pTrim_eq_iff_coeff]
  intro i
  rw [pCoeff_pAdd_mod, pCoeff_pNeg, pCoeff_nil, Nat.zero_mod, mod_add_right]
  have h : pCoeff a i + (pGl - 1) * pCoeff a i = pGl * pCoeff a i := by unfold pGl; omega
  rw [h, Nat.mul_mod_right]

theorem pAdd_neg_left (a : List Nat) : pAdd (pNeg a) a = [] := by
  rw [pAdd_comm, pAdd_neg_right]

theorem pSub_eq_add_neg (a b : List Nat) : pSub a b = pAdd a (pNeg b) := rfl

theorem pSub_self (a : List Nat) : pSub a a = [] := pAdd_neg_right a

theorem pAdd_sub_cancel (a b : List Nat) : pSub (pAdd a b) b = pTrim a := by
  rw [pSub_eq_add_neg, pAdd_assoc, pAdd_neg_right, pAdd_zero_right]

theorem pSub_pTrim_left (a b : List Nat) : pSub (pTrim a) b = pSub a b :=
  pAdd_pTrim_left a (pNeg b)

theorem pSub_pTrim_right (a b : List Nat) : pSub a (pTrim b) = pSub a b := by
  rw [pSub_eq_add_neg, pSub_eq_add_neg]
  have hneg : pNeg (pTrim b) = pNeg b := by
    unfold pNeg
    rw [← pTrim_pScale (pGl - 1) (pTrim b), ← pTrim_pScale (pGl - 1) b, pTrim_eq_iff_coeff]
    intro i
    rw [pCoeff_pScale_mod, pCoeff_pScale_mod, pCoeff_pTrim, mod_mul_right]
  rw [hneg]

private theorem pCoeff_pMulRaw_zero (x : Nat) (xs b : List Nat) :
    pCoeff (pMulRaw (x :: xs) b) 0 % pGl = (x * pCoeff b 0) % pGl := by
  unfold pMulRaw
  rw [pCoeff_pAddRaw, Nat.add_mod, pCoeff_pScaleRaw, ← Nat.add_mod]
  simp [pCoeff]

private theorem pCoeff_pMulRaw_succ (x : Nat) (xs b : List Nat) (k : Nat) :
    pCoeff (pMulRaw (x :: xs) b) (k + 1) % pGl =
      (x * pCoeff b (k + 1) + pCoeff (pMulRaw xs b) k) % pGl := by
  conv => lhs; arg 1; arg 1; unfold pMulRaw
  rw [pCoeff_pAddRaw, Nat.add_mod, pCoeff_pScaleRaw, ← Nat.add_mod]
  rfl

private theorem pCoeff_pMul_zero (x : Nat) (xs b : List Nat) :
    pCoeff (pMul (x :: xs) b) 0 = (x * pCoeff b 0) % pGl := by
  unfold pMul; rw [pCoeff_pTrim, pCoeff_pMulRaw_zero]

private theorem pCoeff_pMul_zero_mod (x : Nat) (xs b : List Nat) :
    pCoeff (pMul (x :: xs) b) 0 % pGl = (x * pCoeff b 0) % pGl := by
  rw [pCoeff_pMul_zero, Nat.mod_mod]

private theorem pCoeff_pMul_succ (x : Nat) (xs b : List Nat) (k : Nat) :
    pCoeff (pMul (x :: xs) b) (k + 1) =
      (x * pCoeff b (k + 1) + pCoeff (pMul xs b) k) % pGl := by
  unfold pMul
  rw [pCoeff_pTrim, pCoeff_pMulRaw_succ]
  rw [← mod_add_right (x * pCoeff b (k + 1)) (pCoeff (pMulRaw xs b) k)]
  rw [← pCoeff_pTrim (pMulRaw xs b) k]

private theorem pCoeff_pMul_succ_mod (x : Nat) (xs b : List Nat) (k : Nat) :
    pCoeff (pMul (x :: xs) b) (k + 1) % pGl =
      (x * pCoeff b (k + 1) + pCoeff (pMul xs b) k) % pGl := by
  rw [pCoeff_pMul_succ, Nat.mod_mod]

theorem pMul_zero_left (b : List Nat) : pMul [] b = [] := rfl

theorem pMul_pTrim_left (a b : List Nat) : pMul (pTrim a) b = pMul a b := by
  have hstep : ∀ u v : List Nat,
      (∀ i, pCoeff u i % pGl = pCoeff v i % pGl) →
      pMul u b = pMul v b := by
    intro u
    induction u with
    | nil =>
      intro v hv
      induction v with
      | nil => rfl
      | cons y ys ihv =>
        have hy0 : y % pGl = 0 := (hv 0).symm
        have hys : ∀ i, pCoeff ([] : List Nat) i % pGl = pCoeff ys i % pGl := fun i => hv (i + 1)
        have htr := ihv hys
        rw [← pTrim_pMul [] b, ← pTrim_pMul (y :: ys) b, pTrim_eq_iff_coeff]
        intro i
        cases i with
        | zero =>
          rw [pCoeff_pMul_zero_mod, pMul_zero_left, pCoeff_nil, Nat.zero_mod]
          exact (mod_mul_zero_left (pCoeff b 0) hy0).symm
        | succ k =>
          rw [pCoeff_pMul_succ_mod, ← htr, pMul_zero_left, pCoeff_nil, Nat.zero_mod, Nat.add_zero]
          exact (mod_mul_zero_left (pCoeff b (k + 1)) hy0).symm
    | cons x xs ihu =>
      intro v hv
      cases v with
      | nil =>
        have hx0 : x % pGl = 0 := hv 0
        have hxs : ∀ i, pCoeff xs i % pGl = pCoeff ([] : List Nat) i % pGl := fun i => hv (i + 1)
        have htr := ihu [] hxs
        rw [← pTrim_pMul (x :: xs) b, ← pTrim_pMul [] b, pTrim_eq_iff_coeff]
        intro i
        cases i with
        | zero =>
          rw [pCoeff_pMul_zero_mod, pMul_zero_left, pCoeff_nil, Nat.zero_mod]
          exact mod_mul_zero_left (pCoeff b 0) hx0
        | succ k =>
          rw [pCoeff_pMul_succ_mod, htr, pMul_zero_left, pCoeff_nil, Nat.add_zero]
          exact mod_mul_zero_left (pCoeff b (k + 1)) hx0
      | cons y ys =>
        have hxy : x % pGl = y % pGl := hv 0
        have htl := ihu ys (fun i => hv (i + 1))
        rw [← pTrim_pMul (x :: xs) b, ← pTrim_pMul (y :: ys) b, pTrim_eq_iff_coeff]
        intro i
        cases i with
        | zero =>
          rw [pCoeff_pMul_zero_mod, pCoeff_pMul_zero_mod]
          exact mod_mul_congr hxy rfl
        | succ k =>
          rw [pCoeff_pMul_succ_mod, pCoeff_pMul_succ_mod, htl]
          exact mod_add_congr (mod_mul_congr hxy rfl) rfl
  exact hstep (pTrim a) a (fun i => by rw [pCoeff_pTrim, Nat.mod_mod])

theorem pMul_congr_left (a b c : List Nat)
    (h : ∀ i, pCoeff a i % pGl = pCoeff b i % pGl) :
    pMul a c = pMul b c := by
  rw [← pMul_pTrim_left a c, ← pMul_pTrim_left b c, pTrim_eq_of_coeff_eq a b h]

theorem pMul_pTrim_right (a b : List Nat) : pMul a (pTrim b) = pMul a b := by
  rw [← pTrim_pMul a (pTrim b), ← pTrim_pMul a b, pTrim_eq_iff_coeff]
  induction a with
  | nil => intro i; rw [pMul_zero_left, pMul_zero_left]
  | cons x xs ih =>
    intro i
    cases i with
    | zero =>
      rw [pCoeff_pMul_zero_mod, pCoeff_pMul_zero_mod, pCoeff_pTrim, mod_mul_right]
    | succ k =>
      rw [pCoeff_pMul_succ_mod, pCoeff_pMul_succ_mod, pCoeff_pTrim]
      exact mod_add_congr (mod_mul_right x (pCoeff b (k + 1))) (ih k)

theorem pMul_zero_right (a : List Nat) : pMul a [] = [] := by
  rw [← pTrim_pMul a [], ← pTrim_nil_eq, pTrim_eq_iff_coeff]
  induction a with
  | nil => intro i; rw [pMul_zero_left]
  | cons x xs ih =>
    intro i
    cases i with
    | zero => rw [pCoeff_pMul_zero_mod, pTrim_nil_eq, pCoeff_nil, Nat.mul_zero, Nat.zero_mod]
    | succ k =>
      rw [pCoeff_pMul_succ_mod, pTrim_nil_eq, pCoeff_nil, Nat.mul_zero, Nat.zero_add]
      have hxs := ih k
      rw [pTrim_nil_eq, pCoeff_nil, Nat.zero_mod] at hxs
      rw [hxs, Nat.zero_mod]

theorem pScale_pTrim (c : Nat) (a : List Nat) : pScale c (pTrim a) = pScale c a := by
  rw [← pTrim_pScale c (pTrim a), ← pTrim_pScale c a, pTrim_eq_iff_coeff]
  intro i
  rw [pCoeff_pScale_mod, pCoeff_pScale_mod, pCoeff_pTrim, mod_mul_right]

theorem pScale_zero_poly (c : Nat) : pScale c [] = [] := rfl

theorem pScale_zero_coeff (a : List Nat) : pScale 0 a = [] := by
  rw [← pTrim_pScale 0 a, ← pTrim_nil_eq, pTrim_eq_iff_coeff]
  intro i
  rw [pCoeff_pScale_mod, pCoeff_nil, Nat.zero_mul, Nat.zero_mod]

theorem pScale_one (a : List Nat) : pScale 1 a = pTrim a := by
  rw [← pTrim_pScale 1 a, ← pTrim_pTrim a, pTrim_eq_iff_coeff]
  intro i
  rw [pCoeff_pScale_mod, pCoeff_pTrim, Nat.one_mul, Nat.mod_mod]

theorem pScale_pAdd (c : Nat) (a b : List Nat) :
    pScale c (pAdd a b) = pAdd (pScale c a) (pScale c b) := by
  rw [← pTrim_pScale c (pAdd a b), ← pTrim_pAdd (pScale c a) (pScale c b), pTrim_eq_iff_coeff]
  intro i
  rw [pCoeff_pScale_mod, pCoeff_pAdd_mod, pCoeff_pAdd, pCoeff_pScale, pCoeff_pScale]
  rw [mod_mul_right, mod_add_left, mod_add_right, Nat.mul_add]

theorem pScale_pScale (c1 c2 : Nat) (a : List Nat) :
    pScale c1 (pScale c2 a) = pScale ((c1 * c2) % pGl) a := by
  rw [← pTrim_pScale c1 (pScale c2 a), ← pTrim_pScale ((c1 * c2) % pGl) a, pTrim_eq_iff_coeff]
  intro i
  rw [pCoeff_pScale_mod, pCoeff_pScale_mod, pCoeff_pScale, mod_mul_right, mod_mul_left,
    Nat.mul_assoc]

theorem pScale_pMul_left (c : Nat) (a b : List Nat) :
    pMul (pScale c a) b = pScale c (pMul a b) := by
  have h0 : pMul (pScale c a) b = pMul (a.map (fun x => (c * x) % pGl)) b := by
    apply pMul_congr_left
    intro i
    rw [pCoeff_pScale_mod, pCoeff_map_mod_mul, Nat.mod_mod]
  rw [h0]
  clear h0
  rw [← pTrim_pMul (a.map (fun x => (c * x) % pGl)) b, ← pTrim_pScale c (pMul a b),
    pTrim_eq_iff_coeff]
  induction a with
  | nil => intro i; simp [pMul_zero_left, pScale_zero_poly]
  | cons x xs ih =>
    intro i
    cases i with
    | zero =>
      simp only [List.map]
      rw [pCoeff_pMul_zero_mod, pCoeff_pScale_mod, pCoeff_pMul_zero, mod_mul_left, mod_mul_right,
        Nat.mul_assoc]
    | succ k =>
      simp only [List.map]
      rw [pCoeff_pMul_succ_mod, pCoeff_pScale_mod, pCoeff_pMul_succ, mod_mul_right, Nat.mul_add]
      rw [Nat.add_mod ((c * x) % pGl * pCoeff b (k +
        1)), mod_mul_left, Nat.mul_assoc, ← Nat.add_mod]
      have hk := ih k
      rw [pCoeff_pScale_mod] at hk
      rw [← mod_add_right (c * (x * pCoeff b (k + 1))), hk, mod_add_right]
where
  pCoeff_map_mod_mul (c : Nat) (l : List Nat) (i : Nat) :
      pCoeff (l.map (fun x => (c * x) % pGl)) i = (c * pCoeff l i) % pGl := by
    induction l generalizing i with
    | nil => simp [pCoeff_nil]
    | cons h t ih =>
      cases i with
      | zero => rfl
      | succ k => simp only [List.map, pCoeff]; exact ih k

theorem pMul_add_right (a b c : List Nat) : pMul a (pAdd b c) = pAdd (pMul a b) (pMul a c) := by
  rw [← pTrim_pMul a (pAdd b c), ← pTrim_pAdd (pMul a b) (pMul a c), pTrim_eq_iff_coeff]
  induction a with
  | nil => intro i; simp [pMul_zero_left, pAdd_zero_left, pTrim_nil_eq]
  | cons x xs ih =>
    intro i
    cases i with
    | zero =>
      rw [pCoeff_pMul_zero_mod, pCoeff_pAdd_mod, pCoeff_pAdd, pCoeff_pMul_zero, pCoeff_pMul_zero]
      rw [mod_mul_right, mod_add_left, mod_add_right, Nat.mul_add]
    | succ k =>
      rw [pCoeff_pMul_succ_mod, pCoeff_pAdd_mod]
      rw [mod_add_congr rfl (ih k)]
      rw [pCoeff_pAdd, pCoeff_pAdd, pCoeff_pMul_succ, pCoeff_pMul_succ]
      rw [← mod_add_left (x * ((pCoeff b (k + 1) + pCoeff c (k + 1)) % pGl)),
          mod_mul_right, mod_add_left, mod_add_right]
      rw [mod_add_left (x * pCoeff b (k + 1) + pCoeff (pMul xs b) k),
          mod_add_right (x * pCoeff b (k + 1) + pCoeff (pMul xs b) k)]
      rw [Nat.mul_add]
      apply congrArg (· % pGl)
      omega

theorem pMul_singleton_left (x : Nat) (b : List Nat) : pMul [x] b = pScale x b := by
  rw [← pTrim_pMul [x] b, ← pTrim_pScale x b, pTrim_eq_iff_coeff]
  intro i
  cases i with
  | zero => rw [pCoeff_pMul_zero_mod, pCoeff_pScale_mod]
  | succ k => rw [pCoeff_pMul_succ_mod, pMul_zero_left, pCoeff_nil, Nat.add_zero, pCoeff_pScale_mod]

theorem pMul_shift_left (xs b : List Nat) : pMul (0 :: xs) b = pTrim (0 :: pMul xs b) := by
  rw [← pTrim_pMul (0 :: xs) b, ← pTrim_pTrim (0 :: pMul xs b), pTrim_eq_iff_coeff]
  intro i
  cases i with
  | zero => rw [pCoeff_pMul_zero_mod, pCoeff_pTrim, pCoeff, Nat.zero_mul]; rfl
  | succ k => rw [pCoeff_pMul_succ_mod, pCoeff_pTrim, pCoeff, Nat.zero_mul, Nat.zero_add,
    Nat.mod_mod]

theorem pMul_singleton_right (a : List Nat) (y : Nat) : pMul a [y] = pScale y a := by
  rw [← pTrim_pMul a [y], ← pTrim_pScale y a, pTrim_eq_iff_coeff]
  induction a with
  | nil => intro i; simp [pMul_zero_left, pScale_zero_poly]
  | cons x xs ih =>
    intro i
    cases i with
    | zero => rw [pCoeff_pMul_zero_mod, pCoeff_pScale_mod]; simp [pCoeff, Nat.mul_comm]
    | succ k =>
      rw [pCoeff_pMul_succ_mod, pCoeff_pScale_mod]
      have h1 : pCoeff [y] (k + 1) = 0 := rfl
      rw [h1, Nat.mul_zero, Nat.zero_add]
      have hxs := ih k
      rw [pCoeff_pScale_mod] at hxs
      rw [hxs, pCoeff]

theorem pMul_shift_right (a ys : List Nat) : pMul a (0 :: ys) = pTrim (0 :: pMul a ys) := by
  rw [← pTrim_pMul a (0 :: ys), ← pTrim_pTrim (0 :: pMul a ys), pTrim_eq_iff_coeff]
  induction a with
  | nil =>
    intro i
    rw [pMul_zero_left, pCoeff_pTrim, pMul_zero_left]
    cases i with
    | zero => simp [pCoeff]
    | succ k => simp [pCoeff]
  | cons x xs ih =>
    intro i
    cases i with
    | zero => rw [pCoeff_pMul_zero_mod, pCoeff_pTrim, pCoeff, pCoeff, Nat.mul_zero]; rfl
    | succ k =>
      rw [pCoeff_pMul_succ_mod, pCoeff_pTrim, pCoeff, Nat.mod_mod]
      cases k with
      | zero =>
        rw [pCoeff, pCoeff_pMul_zero_mod, pMul_cons_zero_right xs, Nat.add_zero]
      | succ j =>
        have hxs := ih (j + 1)
        rw [pCoeff_pTrim, pCoeff, Nat.mod_mod] at hxs
        rw [pCoeff, pCoeff_pMul_succ, ← mod_add_right (x * pCoeff ys (j +
          1)) _, hxs, mod_add_right, Nat.mod_mod]
where
  pMul_cons_zero_right (xs : List Nat) : pCoeff (pMul xs (0 :: ys)) 0 = 0 := by
    cases xs with
    | nil => rfl
    | cons _ _ => rw [pCoeff_pMul_zero, pCoeff, Nat.mul_zero, Nat.zero_mod]

private theorem cons_eq_add_singleton_shift (x : Nat) (xs : List Nat) :
    pTrim (x :: xs) = pAdd [x] (0 :: xs) := by
  rw [← pTrim_pAdd [x] (0 :: xs), pTrim_eq_iff_coeff]
  intro i
  cases i with
  | zero => rw [pCoeff_pAdd_mod, pCoeff, pCoeff, pCoeff, Nat.add_zero]
  | succ k =>
    rw [pCoeff_pAdd_mod]
    have h0 : pCoeff [x] (k + 1) = 0 := rfl
    have h1 : pCoeff (0 :: xs) (k + 1) = pCoeff xs k := rfl
    have h2 : pCoeff (x :: xs) (k + 1) = pCoeff xs k := rfl
    rw [h0, h1, h2, Nat.zero_add]

theorem pMul_add_left (a b c : List Nat) : pMul (pAdd a b) c = pAdd (pMul a c) (pMul b c) := by
  induction a generalizing b with
  | nil =>
    rw [pAdd_zero_left, pMul_pTrim_left, pMul_zero_left, pAdd_zero_left, pTrim_pMul]
  | cons x xs iha =>
    cases b with
    | nil =>
      rw [pAdd_zero_right, pMul_pTrim_left, pMul_zero_left, pAdd_zero_right, pTrim_pMul]
    | cons y ys =>
      have hcong : ∀ i, pCoeff (pAdd (x :: xs) (y :: ys)) i % pGl =
          pCoeff ((x + y) :: pAdd xs ys) i % pGl := by
        intro i
        cases i with
        | zero => simp [pCoeff_pAdd, pCoeff]
        | succ k => simp [pCoeff_pAdd, pCoeff]
      rw [pMul_congr_left (pAdd (x :: xs) (y :: ys)) ((x + y) :: pAdd xs ys) c hcong]
      rw [← pTrim_pMul ((x + y) :: pAdd xs ys) c,
          ← pTrim_pAdd (pMul (x :: xs) c) (pMul (y :: ys) c), pTrim_eq_iff_coeff]
      intro i
      cases i with
      | zero =>
        rw [pCoeff_pMul_zero_mod, pCoeff_pAdd_mod, pCoeff_pMul_zero, pCoeff_pMul_zero]
        rw [mod_add_left, mod_add_right, Nat.add_mul]
      | succ k =>
        rw [pCoeff_pMul_succ_mod, pCoeff_pAdd_mod, iha ys, pCoeff_pAdd]
        rw [mod_add_right ((x + y) * pCoeff c (k + 1))]
        rw [pCoeff_pMul_succ, pCoeff_pMul_succ, mod_add_left, mod_add_right, Nat.add_mul]
        apply congrArg (· % pGl)
        omega

theorem pMul_comm (a b : List Nat) : pMul a b = pMul b a := by
  induction a with
  | nil => rw [pMul_zero_left, pMul_zero_right]
  | cons x xs ih =>
    rw [← pMul_pTrim_left (x :: xs) b, cons_eq_add_singleton_shift x xs,
        pMul_add_left, pMul_singleton_left, pMul_shift_left,
        ← pMul_pTrim_right b (x :: xs), cons_eq_add_singleton_shift x xs,
        pMul_add_right, pMul_singleton_right, pMul_shift_right, ih]

theorem pScale_pMul_right (c : Nat) (a b : List Nat) :
    pMul a (pScale c b) = pScale c (pMul a b) := by
  rw [pMul_comm, pScale_pMul_left, pMul_comm]

theorem pMul_assoc (a b c : List Nat) : pMul (pMul a b) c = pMul a (pMul b c) := by
  induction a with
  | nil => rw [pMul_zero_left, pMul_zero_left, pMul_zero_left]
  | cons x xs ih =>
    rw [← pMul_pTrim_left (x :: xs) b, cons_eq_add_singleton_shift x xs,
        pMul_add_left, pMul_singleton_left, pMul_shift_left,
        pMul_add_left, pScale_pMul_left, pMul_pTrim_left, pMul_shift_left, ih]
    rw [← pMul_pTrim_left (x :: xs) (pMul b c), cons_eq_add_singleton_shift x xs,
        pMul_add_left, pMul_singleton_left, pMul_shift_left]

theorem pMul_one_left (a : List Nat) : pMul [1] a = pTrim a := by
  rw [pMul_singleton_left, pScale_one]

theorem pMul_one_right (a : List Nat) : pMul a [1] = pTrim a := by
  rw [pMul_comm, pMul_one_left]

theorem pMul_pSub_right (a b c : List Nat) : pMul a (pSub b c) = pSub (pMul a b) (pMul a c) := by
  rw [pSub_eq_add_neg, pMul_add_right, pSub_eq_add_neg]
  have hneg : pMul a (pNeg c) = pNeg (pMul a c) := pScale_pMul_right (pGl - 1) a c
  rw [hneg]

theorem pMul_pSub_left (a b c : List Nat) : pMul (pSub a b) c = pSub (pMul a c) (pMul b c) := by
  rw [pMul_comm, pMul_pSub_right, pMul_comm c a, pMul_comm c b]

/-! ## Polynomial Degree, Leading Coefficient, Monic, and Nonzero Product Length -/

private theorem length_pos_ne_nil {α : Type _} (l : List α) (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

private theorem ne_nil_of_len_pos {α : Type _} (l : List α) (h : 0 < l.length) : l ≠ [] := by
  cases l with
  | nil => simp at h
  | cons _ _ => exact List.cons_ne_nil _ _

private theorem pTrim_cons_ne (x : Nat) (xs : List Nat) (h : pTrim xs ≠ []) :
    pTrim (x :: xs) = (x % pGl) :: pTrim xs := by
  have hem : (pTrim xs).isEmpty = false := by
    cases htr : pTrim xs with
    | nil => exact absurd htr h
    | cons _ _ => rfl
  conv => lhs; unfold pTrim
  simp only [hem, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem pTrim_cons_tail (x : Nat) (xs : List Nat) (htrim : pTrim (x :: xs) = x :: xs) :
    pTrim xs = xs := by
  cases htr : pTrim xs with
  | nil =>
    cases hxs : xs with
    | nil => exact rfl
    | cons y ys =>
      exfalso
      have h1 : pTrim (x :: xs) = if x % pGl == 0 then [] else [x % pGl] := by
        conv => lhs; unfold pTrim
        rw [htr]; rfl
      rw [htrim, hxs] at h1
      cases hcond : (x % pGl == 0) <;> simp [hcond] at h1
  | cons z zs =>
    have hne : pTrim xs ≠ [] := by rw [htr]; exact List.cons_ne_nil _ _
    have h1 := pTrim_cons_ne x xs hne
    rw [htrim] at h1
    injection h1 with _ htail
    exact (htail.trans htr).symm

/-- Last coefficient reduced modulo `pGl` (`0` if empty). -/
@[expose] def pLeadCoeff : List Nat → Nat
  | [] => 0
  | [x] => x % pGl
  | _ :: xs => pLeadCoeff xs

theorem pCoeff_length_sub_one (a : List Nat) (ha : a ≠ []) :
    pCoeff a (a.length - 1) % pGl = pLeadCoeff a % pGl := by
  induction a with
  | nil => exact absurd rfl ha
  | cons x xs ih =>
    cases xs with
    | nil => simp [pCoeff, pLeadCoeff]
    | cons y ys =>
      simp only [List.length_cons, Nat.add_sub_cancel]
      exact ih (List.cons_ne_nil y ys)

theorem pCoeff_ge_length (a : List Nat) (i : Nat) (hi : a.length ≤ i) :
    pCoeff a i = 0 := by
  induction a generalizing i with
  | nil => exact pCoeff_nil i
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ k =>
      simp only [pCoeff]
      exact ih k (Nat.le_of_succ_le_succ hi)

theorem pLeadCoeff_trimmed_ne_zero (a : List Nat) (htrim : pTrim a = a) (hne : a ≠ []) :
    pLeadCoeff a ≠ 0 := by
  induction a with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro hz
      have h0 : x % pGl = 0 := hz
      have htr : pTrim [x] = [] := by
        conv => lhs; unfold pTrim
        have hnil : pTrim [] = [] := rfl
        simp [hnil, h0]
      rw [htrim] at htr
      exact List.cons_ne_nil _ _ htr
    | cons y ys =>
      exact ih (pTrim_cons_tail x (y :: ys) htrim) (List.cons_ne_nil _ _)

theorem pLeadCoeff_lt (a : List Nat) (htrim : pTrim a = a) (hne : a ≠ []) :
    pLeadCoeff a < pGl := by
  induction a with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => exact Nat.mod_lt _ pGl_pos
    | cons y ys =>
      exact ih (pTrim_cons_tail x (y :: ys) htrim) (List.cons_ne_nil _ _)

private theorem pCoeff_pMul_add_lengths (a b : List Nat) (i j : Nat)
    (hai : ∀ k, i < k → pCoeff a k % pGl = 0)
    (hbj : ∀ k, j < k → pCoeff b k % pGl = 0) :
    pCoeff (pMul a b) (i + j) = (pCoeff a i * pCoeff b j) % pGl := by
  induction a generalizing i with
  | nil =>
    rw [pMul_zero_left, pCoeff_nil, pCoeff_nil, Nat.zero_mul, Nat.zero_mod]
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact pCoeff_pMul_zero x xs b
      | succ j' =>
        rw [Nat.zero_add, pCoeff_pMul_succ]
        have hxs : ∀ k, pCoeff xs k % pGl = 0 := fun k => hai (k + 1) (Nat.zero_lt_succ k)
        have hmul0 : ∀ k, pCoeff (pMul xs b) k = 0 := by
          have hnil : pTrim xs = [] := by
            rw [← pTrim_nil_eq, pTrim_eq_iff_coeff]
            intro k; rw [pCoeff_nil, Nat.zero_mod]; exact hxs k
          rw [← pMul_pTrim_left xs b, hnil, pMul_zero_left]
          intro k; exact pCoeff_nil k
        rw [hmul0 j', Nat.add_zero, pCoeff]
    | succ i' =>
      rw [Nat.succ_add, pCoeff_pMul_succ]
      have hj1 : pCoeff b (i' + j + 1) % pGl = 0 := hbj (i' + j + 1) (by omega)
      have hxs : ∀ k, i' < k → pCoeff xs k % pGl = 0 :=
        fun k hk => hai (k + 1) (Nat.succ_lt_succ hk)
      have hih := ih i' hxs
      have h1 : (x * pCoeff b (i' + j + 1)) % pGl = 0 := mod_mul_zero_right x hj1
      rw [Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod, hih, Nat.mod_mod]
      rfl

private theorem pCoeff_pMul_gt_sum (a b : List Nat) (i j k : Nat)
    (hai : ∀ m, i < m → pCoeff a m % pGl = 0)
    (hbj : ∀ m, j < m → pCoeff b m % pGl = 0)
    (hk : i + j < k) :
    pCoeff (pMul a b) k = 0 := by
  induction a generalizing i k with
  | nil => rw [pMul_zero_left, pCoeff_nil]
  | cons x xs ih =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [pCoeff_pMul_succ]
      have hbj' : pCoeff b (k' + 1) % pGl = 0 := hbj (k' + 1) (by omega)
      have hxs : pCoeff (pMul xs b) k' = 0 := by
        cases i with
        | zero =>
          have hnil : pTrim xs = [] := by
            rw [← pTrim_nil_eq, pTrim_eq_iff_coeff]
            intro m; rw [pCoeff_nil, Nat.zero_mod]; exact hai (m + 1) (Nat.zero_lt_succ m)
          rw [← pMul_pTrim_left xs b, hnil, pMul_zero_left, pCoeff_nil]
        | succ i' =>
          exact ih i' k' (fun m hm => hai (m + 1) (Nat.succ_lt_succ hm)) (by omega)
      have h1 : (x * pCoeff b (k' + 1)) % pGl = 0 := mod_mul_zero_right x hbj'
      rw [Nat.add_mod, h1, hxs]; rfl

theorem pTrim_ne_nil_of_coeff_ne_zero (a : List Nat) (i : Nat) (hc : pCoeff a i % pGl ≠ 0) :
    pTrim a ≠ [] := by
  intro hnil
  have h1 := congrArg (fun l => pCoeff l i) hnil
  rw [pCoeff_pTrim, pCoeff_nil] at h1
  exact hc h1

theorem pTrim_length_le_of_coeff_zero (a : List Nat) (n : Nat)
    (h : ∀ k, n ≤ k → pCoeff a k % pGl = 0) :
    (pTrim a).length ≤ n := by
  induction a generalizing n with
  | nil => simp [pTrim]
  | cons x xs ih =>
    cases n with
    | zero =>
      have hx : x % pGl = 0 := h 0 (Nat.zero_le 0)
      have hxs : (pTrim xs).length ≤ 0 := ih 0 (fun k _ => h (k + 1) (Nat.zero_le _))
      have hnil : pTrim xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hxs)
      have htr : pTrim (x :: xs) = [] := by
        conv => lhs; unfold pTrim
        simp [hnil, hx]
      rw [htr]; simp
    | succ n' =>
      have hxs : (pTrim xs).length ≤ n' := ih n' (fun k hk => h (k + 1) (Nat.succ_le_succ hk))
      cases htr : pTrim xs with
      | nil =>
        have h1 : pTrim (x :: xs) = if x % pGl == 0 then [] else [x % pGl] := by
          conv => lhs; unfold pTrim
          rw [htr]; rfl
        rw [h1]
        cases hcond : (x % pGl == 0) <;> simp
      | cons z zs =>
        have h1 : pTrim (x :: xs) = (x % pGl) :: (z :: zs) := by
          rw [pTrim_cons_ne x xs (by rw [htr]; exact List.cons_ne_nil _ _), htr]
        rw [h1]
        rw [htr] at hxs
        simp only [List.length_cons] at hxs ⊢
        exact Nat.succ_le_succ hxs

theorem pTrim_length_gt_of_coeff_ne_zero (a : List Nat) (i : Nat) (hc : pCoeff a i % pGl ≠ 0) :
    i < (pTrim a).length := by
  by_cases h : i < (pTrim a).length
  · exact h
  · have hle : (pTrim a).length ≤ i := Nat.le_of_not_lt h
    have h0 := pCoeff_ge_length (pTrim a) i hle
    rw [pCoeff_pTrim] at h0
    exact absurd h0 hc

theorem pMul_nonzero_length (a b : List Nat) (ha : pTrim a ≠ []) (hb : pTrim b ≠ []) :
    pMul a b ≠ [] ∧ (pMul a b).length = (pTrim a).length + (pTrim b).length - 1 := by
  rw [← pMul_pTrim_left a b, ← pMul_pTrim_right (pTrim a) b]
  let ta := pTrim a
  let tb := pTrim b
  have hta_trim : pTrim ta = ta := pTrim_pTrim a
  have htb_trim : pTrim tb = tb := pTrim_pTrim b
  have hla : 0 < ta.length := length_pos_ne_nil ta ha
  have hlb : 0 < tb.length := length_pos_ne_nil tb hb
  let i := ta.length - 1
  let j := tb.length - 1
  have hai : ∀ k, i < k → pCoeff ta k % pGl = 0 := fun k hk => by
    have hle : ta.length ≤ k := by omega
    rw [pCoeff_ge_length ta k hle, Nat.zero_mod]
  have hbj : ∀ k, j < k → pCoeff tb k % pGl = 0 := fun k hk => by
    have hle : tb.length ≤ k := by omega
    rw [pCoeff_ge_length tb k hle, Nat.zero_mod]
  have htop := pCoeff_pMul_add_lengths ta tb i j hai hbj
  have hca : pCoeff ta i % pGl ≠ 0 := by
    rw [pCoeff_length_sub_one ta ha]
    rw [Nat.mod_eq_of_lt (pLeadCoeff_lt ta hta_trim ha)]
    exact pLeadCoeff_trimmed_ne_zero ta hta_trim ha
  have hcb : pCoeff tb j % pGl ≠ 0 := by
    rw [pCoeff_length_sub_one tb hb]
    rw [Nat.mod_eq_of_lt (pLeadCoeff_lt tb htb_trim hb)]
    exact pLeadCoeff_trimmed_ne_zero tb htb_trim hb
  have hprod_ne : glMul (pCoeff ta i % pGl) (pCoeff tb j % pGl) ≠ 0 := by
    intro hz
    rcases (glMul_eq_zero_iff (pCoeff ta i % pGl) (pCoeff tb j % pGl)).mp hz with h0 | h0
    · exact hca (by rwa [Nat.mod_mod] at h0)
    · exact hcb (by rwa [Nat.mod_mod] at h0)
  have htop_ne : pCoeff (pMul ta tb) (i + j) % pGl ≠ 0 := by
    rw [htop, Nat.mod_mod]
    have h1 : (pCoeff ta i * pCoeff tb j) % pGl =
      glMul (pCoeff ta i % pGl) (pCoeff tb j % pGl) := by
      unfold glMul; rw [mod_mul_congr (Nat.mod_mod _ _) (Nat.mod_mod _ _)]
    rw [h1]
    exact hprod_ne
  have hne : pMul ta tb ≠ [] :=
    pTrim_pMul ta tb ▸ pTrim_ne_nil_of_coeff_ne_zero (pMul ta tb) (i + j) htop_ne
  have hgt : i + j < (pMul ta tb).length := by
    have h1 := pTrim_length_gt_of_coeff_ne_zero (pMul ta tb) (i + j) htop_ne
    rwa [pTrim_pMul] at h1
  have hle : (pMul ta tb).length ≤ i + j + 1 := by
    have h1 := pTrim_length_le_of_coeff_zero (pMul ta tb) (i + j + 1) (fun k hk => by
      have hz := pCoeff_pMul_gt_sum ta tb i j k hai hbj (by omega)
      rw [hz, Nat.zero_mod])
    rwa [pTrim_pMul] at h1
  have hlen_eq : (pMul ta tb).length = (pTrim a).length + (pTrim b).length - 1 := by
    change (pMul ta tb).length = ta.length + tb.length - 1
    omega
  exact ⟨hne, hlen_eq⟩

theorem pMul_eq_nil_iff (a b : List Nat) : pMul a b = [] ↔ pTrim a = [] ∨ pTrim b = [] := by
  constructor
  · intro h
    by_cases ha : pTrim a = []
    · exact Or.inl ha
    · by_cases hb : pTrim b = []
      · exact Or.inr hb
      · exact absurd h (pMul_nonzero_length a b ha hb).1
  · intro h
    rcases h with ha | hb
    · rw [← pMul_pTrim_left a b, ha, pMul_zero_left]
    · rw [← pMul_pTrim_right a b, hb, pMul_zero_right]

/-! ## Polynomial Division with Remainder and Extended GCD (Bezout) -/

/-- Trimmed shift of `a` by `X^k`. -/
@[expose] def shiftPoly (k : Nat) (a : List Nat) : List Nat := pTrim (pShift k a)
private theorem pTrim_shiftPoly (k : Nat) (a : List Nat) : pTrim (shiftPoly k a) = shiftPoly k a :=
    pTrim_pTrim _

private theorem pCoeff_pShift (k : Nat) (a : List Nat) (i : Nat) :
    pCoeff (pShift k a) i = if i < k then 0 else pCoeff a (i - k) := by
  induction k generalizing i with
  | zero => simp [pShift]
  | succ k' ih =>
    unfold pShift
    cases i with
    | zero => simp [pCoeff]
    | succ i' =>
      simp only [pCoeff]
      rw [ih i']
      by_cases hi : i' < k'
      · have hi1 : i' + 1 < k' + 1 := Nat.succ_lt_succ hi
        rw [ite_true' (i' < k') hi, ite_true' (i' + 1 < k' + 1) hi1]
      · have hi1 : ¬(i' + 1 < k' + 1) := by omega
        have hsub : i' - k' = i' + 1 - (k' + 1) := by omega
        rw [ite_false' (i' < k') hi, ite_false' (i' + 1 < k' + 1) hi1, hsub]

theorem pCoeff_shiftPoly (k : Nat) (a : List Nat) (i : Nat) :
    pCoeff (shiftPoly k a) i = if i < k then 0 else pCoeff a (i - k) % pGl := by
  unfold shiftPoly
  rw [pCoeff_pTrim, pCoeff_pShift]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte, Nat.zero_mod]
  · simp only [hi, ↓reduceIte]

private theorem pCoeff_shiftPoly_mod (k : Nat) (a : List Nat) (i : Nat) :
    pCoeff (shiftPoly k a) i % pGl = if i < k then 0 else pCoeff a (i - k) % pGl := by
  rw [pCoeff_shiftPoly]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte, Nat.zero_mod]
  · simp only [hi, ↓reduceIte, Nat.mod_mod]

theorem shiftPoly_eq_mul_monomial (k c : Nat) :
    shiftPoly k [c] = pMul (shiftPoly k [1]) [c] := by
  rw [pMul_singleton_right]
  rw [← pTrim_shiftPoly k [c], ← pTrim_pScale c (shiftPoly k [1]), pTrim_eq_iff_coeff]
  intro i
  rw [pCoeff_shiftPoly_mod, pCoeff_pScale_mod, pCoeff_shiftPoly]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte, Nat.mul_zero, Nat.zero_mod]
  · simp only [hi, ↓reduceIte, mod_mul_right]
    cases (i - k) <;> simp [pCoeff]

theorem pMul_shiftPoly_one (k : Nat) (b : List Nat) :
    pMul (shiftPoly k [1]) b = shiftPoly k b := by
  induction k with
  | zero =>
    unfold shiftPoly pShift
    rw [pMul_pTrim_left, pMul_one_left]
  | succ k' ih =>
    have hsh : shiftPoly (k' + 1) [1] = pTrim (0 :: shiftPoly k' [1]) := by
      unfold shiftPoly
      rw [← pTrim_pTrim (0 :: pTrim (pShift k' [1])), pTrim_eq_iff_coeff]
      intro i
      cases i <;> simp [pShift, pCoeff, pCoeff_pTrim]
    rw [hsh, pMul_pTrim_left, pMul_shift_left, ih]
    unfold shiftPoly
    rw [← pTrim_pTrim (0 :: pTrim (pShift k' b)), ← pTrim_pTrim (pShift (k' +
      1) b), pTrim_eq_iff_coeff]
    intro i
    cases i <;> simp [pShift, pCoeff, pCoeff_pTrim]

theorem pScale_shiftPoly (c k : Nat) (b : List Nat) :
    pScale c (shiftPoly k b) = pMul (shiftPoly k [c]) b := by
  have h : pScale c (shiftPoly k b) = shiftPoly k (pScale c b) := by
    rw [← pTrim_pScale c (shiftPoly k b), ← pTrim_shiftPoly k (pScale c b), pTrim_eq_iff_coeff]
    intro i
    rw [pCoeff_pScale_mod, pCoeff_shiftPoly_mod, pCoeff_shiftPoly, pCoeff_pScale_mod]
    by_cases hi : i < k
    · simp only [hi, ↓reduceIte, Nat.mul_zero, Nat.zero_mod]
    · simp only [hi, ↓reduceIte, mod_mul_right]
  rw [h, shiftPoly_eq_mul_monomial, pMul_assoc, pMul_shiftPoly_one, pMul_singleton_left]

/-- Fuel-bounded polynomial long division helper returning `(quotient, remainder)`. -/
@[expose] def pDivModAux (fuel : Nat) (b : List Nat) (invLead : Nat) (q r : List Nat) :
    List Nat × List Nat :=
  match fuel with
  | 0 => (pTrim q, r)
  | fuel' + 1 =>
    if r.length < b.length then (pTrim q, r)
    else
      let shift := r.length - b.length
      let c := glMul (pLeadCoeff r) invLead
      let sub := pScale c (shiftPoly shift b)
      let r' := pSub r sub
      let q' := pAdd q (shiftPoly shift [c])
      pDivModAux fuel' b invLead q' r'

/-- Euclidean polynomial division with remainder over `F_{pGl}`. -/
@[expose] def pDivMod (a b : List Nat) : List Nat × List Nat :=
  let ta := pTrim a
  let tb := pTrim b
  if tb.isEmpty then ([], ta)
  else
    let lc := pLeadCoeff tb
    let invLead := if lc = 1 then 1 else glInv lc
    pDivModAux (ta.length + 1) tb invLead [] ta

/-- Polynomial quotient over `F_{pGl}`. -/
@[expose] def pDiv (a b : List Nat) : List Nat := (pDivMod a b).1
/-- Polynomial remainder over `F_{pGl}`. -/
@[expose] def pMod (a b : List Nat) : List Nat := (pDivMod a b).2

private theorem pSub_shiftPoly_step_length (b r : List Nat)
    (hb_trim : pTrim b = b) (hb_ne : b ≠ [])
    (hr_trim : pTrim r = r) (hlen : b.length ≤ r.length)
    (invLead : Nat) (hinv : glMul (pLeadCoeff b) invLead = 1) :
    let shift := r.length - b.length
    let c := glMul (pLeadCoeff r) invLead
    (pSub r (pScale c (shiftPoly shift b))).length < r.length := by
  intro shift c
  have hb_pos : 0 < b.length := length_pos_ne_nil b hb_ne
  have hbr_pos : 0 < r.length := Nat.lt_of_lt_of_le hb_pos hlen
  have hsub_zero : ∀ k, r.length - 1 ≤ k →
      pCoeff (pSub r (pScale c (shiftPoly shift b))) k % pGl = 0 := by
    intro k hk
    rw [pCoeff_pSub, pCoeff_pScale, pCoeff_shiftPoly]
    by_cases heq : k = r.length - 1
    · subst heq
      have hlt : ¬(r.length - 1 < shift) := by
        dsimp only [shift]; omega
      rw [ite_false' (r.length - 1 < shift) hlt]
      have hne_r : r ≠ [] := ne_nil_of_len_pos r hbr_pos
      have idx_eq : r.length - 1 - shift = b.length - 1 := by
        dsimp only [shift]; omega
      rw [idx_eq]
      have hcr := pCoeff_length_sub_one r hne_r
      have hcb := pCoeff_length_sub_one b hb_ne
      rw [Nat.mod_eq_of_lt (pLeadCoeff_lt r hr_trim hne_r)] at hcr
      rw [Nat.mod_eq_of_lt (pLeadCoeff_lt b hb_trim hb_ne)] at hcb
      have hr_lt_coeff : pCoeff r (r.length - 1) < pGl := by
        have hmod : pCoeff r (r.length - 1) % pGl = pCoeff r (r.length - 1) := by
          have h1 := congrArg (fun l => pCoeff l (r.length - 1)) hr_trim
          rw [pCoeff_pTrim] at h1
          exact h1
        rw [← hmod]; exact Nat.mod_lt _ pGl_pos
      have hcr' : pCoeff r (r.length - 1) = pLeadCoeff r := by
        rw [← hcr, Nat.mod_eq_of_lt hr_lt_coeff]
      have hprod : (c * (pCoeff b (b.length - 1) % pGl)) % pGl = pLeadCoeff r := by
        rw [hcb]
        change glMul c (pLeadCoeff b) = pLeadCoeff r
        change glMul (glMul (pLeadCoeff r) invLead) (pLeadCoeff b) = pLeadCoeff r
        rw [glMul_assoc, glMul_comm invLead (pLeadCoeff b), hinv, glMul_one_right]
        exact Nat.mod_eq_of_lt (pLeadCoeff_lt r hr_trim hne_r)
      unfold glSub
      rw [hcr']
      have hp := pLeadCoeff_lt r hr_trim hne_r
      have hm2 : (pGl - (c * (pCoeff b (b.length - 1) % pGl)) % pGl % pGl) % pGl =
          (pGl - pLeadCoeff r) % pGl := by
        rw [Nat.mod_mod, hprod]
      rw [Nat.mod_mod, Nat.mod_eq_of_lt hp, Nat.add_mod (pLeadCoeff r), hm2, ← Nat.add_mod]
      have : pLeadCoeff r + (pGl - pLeadCoeff r) = pGl := by omega
      rw [this, Nat.mod_self]
    · have hgt : r.length ≤ k := by omega
      have hnot : ¬(k < shift) := by dsimp only [shift]; omega
      have hgb : b.length ≤ k - shift := by dsimp only [shift]; omega
      rw [ite_false' (k < shift) hnot]
      rw [pCoeff_ge_length r k hgt, pCoeff_ge_length b (k - shift) hgb]
      simp [glSub]
  have hle := pTrim_length_le_of_coeff_zero (pSub r (pScale c (shiftPoly shift b))) (r.length -
    1) hsub_zero
  have htr : pTrim (pSub r (pScale c (shiftPoly shift b))) =
    pSub r (pScale c (shiftPoly shift b)) :=
    pTrim_pSub _ _
  rw [htr] at hle
  omega

private theorem pDivModAux_spec (fuel : Nat) (b : List Nat) (invLead : Nat) (q r : List Nat)
    (hb_trim : pTrim b = b) (hb_ne : b ≠ [])
    (hr_trim : pTrim r = r)
    (hfuel : r.length < fuel)
    (hinv : glMul (pLeadCoeff b) invLead = 1) :
    let res := pDivModAux fuel b invLead q r
    pTrim res.1 = res.1 ∧ pTrim res.2 = res.2 ∧
    res.2.length < b.length ∧
    pAdd (pMul res.1 b) res.2 = pAdd (pMul q b) r := by
  induction fuel generalizing q r with
  | zero => omega
  | succ fuel' ih =>
    unfold pDivModAux
    by_cases hlt : r.length < b.length
    · rw [ite_true' (r.length < b.length) hlt]
      exact ⟨pTrim_pTrim q, hr_trim, hlt, by rw [pMul_pTrim_left]⟩
    · rw [ite_false' (r.length < b.length) hlt]
      have hle : b.length ≤ r.length := Nat.le_of_not_lt hlt
      let shift := r.length - b.length
      let c := glMul (pLeadCoeff r) invLead
      let sub := pScale c (shiftPoly shift b)
      let r' := pSub r sub
      let q' := pAdd q (shiftPoly shift [c])
      have hr'_len : r'.length < r.length :=
        pSub_shiftPoly_step_length b r hb_trim hb_ne hr_trim hle invLead hinv
      have hr'_fuel : r'.length < fuel' := Nat.lt_of_lt_of_le hr'_len (Nat.le_of_lt_succ hfuel)
      have hr'_trim : pTrim r' = r' := pTrim_pSub _ _
      rcases ih q' r' hr'_trim hr'_fuel with ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, ?_⟩
      rw [h4]
      have hq'b : pMul q' b = pAdd (pMul q b) sub := by
        change pMul (pAdd q (shiftPoly shift [c])) b = pAdd (pMul q b) sub
        rw [pMul_add_left, ← pScale_shiftPoly]
      rw [hq'b, pAdd_assoc, pAdd_comm sub r']
      have hsub_add : pAdd r' sub = r := by
        change pAdd (pSub r sub) sub = r
        rw [pSub_eq_add_neg, pAdd_assoc, pAdd_neg_left, pAdd_zero_right, hr_trim]
      rw [hsub_add]

theorem pDivMod_spec (a b : List Nat) (hb : pTrim b ≠ []) :
    let q := (pDivMod a b).1
    let r := (pDivMod a b).2
    pTrim q = q ∧ pTrim r = r ∧
    r.length < (pTrim b).length ∧
    pAdd (pMul q (pTrim b)) r = pTrim a := by
  unfold pDivMod
  have htb_empty : (pTrim b).isEmpty = false := by
    cases h : pTrim b with
    | nil => exact absurd h hb
    | cons _ _ => rfl
  simp only [htb_empty, Bool.false_eq_true, ↓reduceIte]
  have hlead_ne : pLeadCoeff (pTrim b) ≠ 0 :=
    pLeadCoeff_trimmed_ne_zero (pTrim b) (pTrim_pTrim b) hb
  have hlead_lt : pLeadCoeff (pTrim b) < pGl :=
    pLeadCoeff_lt (pTrim b) (pTrim_pTrim b) hb
  have hlead_mod_ne : pLeadCoeff (pTrim b) % pGl ≠ 0 := by
    rw [Nat.mod_eq_of_lt hlead_lt]; exact hlead_ne
  let invLead := if pLeadCoeff (pTrim b) = 1 then 1 else glInv (pLeadCoeff (pTrim b))
  have hinv : glMul (pLeadCoeff (pTrim b)) invLead = 1 := by
    by_cases h1 : pLeadCoeff (pTrim b) = 1
    · dsimp only [invLead]
      rw [ite_true' (pLeadCoeff (pTrim b) = 1) h1, h1]; rfl
    · dsimp only [invLead]
      rw [ite_false' (pLeadCoeff (pTrim b) = 1) h1]
      exact glMul_glInv_right (pLeadCoeff (pTrim b)) hlead_mod_ne
  have hspec := pDivModAux_spec ((pTrim a).length + 1) (pTrim b) invLead
    [] (pTrim a) (pTrim_pTrim b) hb (pTrim_pTrim a) (Nat.lt_succ_self _) hinv
  simpa [invLead, pMul_zero_left, pAdd_zero_left, pTrim_pTrim] using hspec

theorem pDvd_iff_mul_eq (g f : List Nat) : pDvd g f ↔ ∃ q : List Nat, pMul g q = pTrim f := by
  constructor
  · intro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [pMul_comm, ← pTrim_pMul q g]
    exact hq.symm
  · intro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [pTrim_pMul, pMul_comm]
    exact hq.symm

theorem pDvd_refl (a : List Nat) : pDvd a a :=
  ⟨[1], by rw [pMul_one_left, pTrim_pTrim]⟩

theorem pDvd_trans {a b c : List Nat} (hab : pDvd a b) (hbc : pDvd b c) : pDvd a c := by
  rcases hab with ⟨q1, hq1⟩
  rcases hbc with ⟨q2, hq2⟩
  refine ⟨pMul q2 q1, ?_⟩
  rw [pTrim_pMul] at hq1 hq2 ⊢
  rw [pMul_assoc, ← hq1, pMul_pTrim_right, hq2]

theorem pDvd_zero (a : List Nat) : pDvd a [] :=
  ⟨[], by rw [pMul_zero_left, pTrim_nil_eq]⟩

theorem pDvd_add {d a b : List Nat} (ha : pDvd d a) (hb : pDvd d b) : pDvd d (pAdd a b) := by
  rcases ha with ⟨q1, hq1⟩
  rcases hb with ⟨q2, hq2⟩
  refine ⟨pAdd q1 q2, ?_⟩
  rw [pTrim_pMul] at hq1 hq2
  rw [pTrim_pAdd, pTrim_pMul, pMul_add_left, ← hq1, ← hq2, pAdd_pTrim_left, pAdd_pTrim_right]

theorem pDvd_sub {d a b : List Nat} (ha : pDvd d a) (hb : pDvd d b) : pDvd d (pSub a b) := by
  rw [pSub_eq_add_neg]
  rcases hb with ⟨q2, hq2⟩
  refine pDvd_add ha ⟨pNeg q2, ?_⟩
  have htr : pTrim (pNeg b) = pNeg b := pTrim_pScale (pGl - 1) b
  rw [htr, pTrim_pMul]
  rw [pTrim_pMul] at hq2
  change pScale (pGl - 1) b = pMul (pScale (pGl - 1) q2) d
  rw [← pScale_pTrim (pGl - 1) b, hq2]
  exact (pScale_pMul_left (pGl - 1) q2 d).symm

theorem pDvd_mul_left {d a : List Nat} (b : List Nat) (h : pDvd d a) : pDvd d (pMul b a) := by
  rcases h with ⟨q, hq⟩
  refine ⟨pMul b q, ?_⟩
  rw [pTrim_pMul (pMul b q) d, pTrim_pMul b a]
  rw [pTrim_pMul] at hq
  rw [pMul_assoc, ← hq, pMul_pTrim_right]

theorem pDvd_mul_right {d a : List Nat} (b : List Nat) (h : pDvd d a) : pDvd d (pMul a b) := by
  rw [pMul_comm]; exact pDvd_mul_left b h

theorem pDvd_pTrim_right {a b : List Nat} : pDvd a (pTrim b) ↔ pDvd a b := by
  simp [pDvd, pTrim_pTrim]

theorem pDvd_pTrim_left {a b : List Nat} : pDvd (pTrim a) b ↔ pDvd a b := by
  simp [pDvd, pMul_pTrim_right]

theorem pDvd_iff_pMod_eq_nil (a b : List Nat) (ha : pTrim a ≠ []) :
    pDvd a b ↔ pMod b a = [] := by
  have hspec := pDivMod_spec b a ha
  let q := (pDivMod b a).1
  let r := (pDivMod b a).2
  rcases hspec with ⟨_, hr_trim, hr_lt, heq⟩
  constructor
  · intro hd
    rcases (pDvd_iff_mul_eq a b).mp hd with ⟨q0, hq0⟩
    have hmul : pMul a (pSub q0 q) = r := by
      rw [pMul_pSub_right, hq0, pMul_comm a q, ← pMul_pTrim_right q a]
      have h1 := congrArg (fun x => pSub x (pMul q (pTrim a))) heq
      rw [pAdd_comm, pAdd_sub_cancel, hr_trim] at h1
      change pSub (pTrim b) (pMul q (pTrim a)) = (pDivMod b a).2
      exact h1.symm
    by_cases hr_nil : r = []
    · exact hr_nil
    · have hsub_ne : pTrim (pSub q0 q) ≠ [] := by
        intro hz
        rw [← pMul_pTrim_right a (pSub q0 q), hz, pMul_zero_right] at hmul
        exact hr_nil hmul.symm
      have hlen := (pMul_nonzero_length a (pSub q0 q) ha hsub_ne).2
      rw [hmul] at hlen
      have ha_pos : 0 < (pTrim a).length := length_pos_ne_nil (pTrim a) ha
      have hpos : 0 < (pTrim (pSub q0 q)).length := length_pos_ne_nil _ hsub_ne
      have hcontra : (pTrim a).length ≤ (pTrim a).length + (pTrim (pSub q0 q)).length - 1 := by
        omega
      change (pDivMod b a).2.length = _ at hlen
      exact absurd (hlen ▸ hr_lt) (Nat.not_lt_of_le hcontra)
  · intro hr_nil
    have hr_nil' : (pDivMod b a).2 = [] := hr_nil
    rw [hr_nil', pAdd_zero_right, pMul_pTrim_right] at heq
    exact ⟨q, heq.symm⟩

/-- Fuel-bounded extended Euclidean algorithm helper over `F_{pGl}[X]`. -/
def pXgcdAux (fuel : Nat) (r0 r1 s0 s1 t0 t1 : List Nat) :
    List Nat × List Nat × List Nat :=
  match fuel with
  | 0 => (r0, s0, t0)
  | fuel' + 1 =>
    if pTrim r1 = [] then (pTrim r0, pTrim s0, pTrim t0)
    else
      let qr := pDivMod r0 r1
      let q := qr.1
      let r2 := qr.2
      pXgcdAux fuel' r1 r2 s1 (pSub s0 (pMul q s1)) t1 (pSub t0 (pMul q t1))

/-- Extended Euclidean GCD `(g, s, t)` with `s * a + t * b = g` over `F_{pGl}[X]`. -/
def pXgcd (a b : List Nat) : List Nat × List Nat × List Nat :=
  let ta := pTrim a
  let tb := pTrim b
  pXgcdAux (tb.length + 1) ta tb [1] [] [] [1]

private theorem pXgcdAux_spec (fuel : Nat) (a b r0 r1 s0 s1 t0 t1 : List Nat)
    (hr0_trim : pTrim r0 = r0) (hr1_trim : pTrim r1 = r1)
    (hfuel : r1.length < fuel)
    (hs0 : pAdd (pMul s0 a) (pMul t0 b) = r0)
    (hs1 : pAdd (pMul s1 a) (pMul t1 b) = r1)
    (hc0 : ∀ d, pDvd d a → pDvd d b → pDvd d r0 ∧ pDvd d r1)
    (hc1 : ∀ d, pDvd d r0 → pDvd d r1 → pDvd d a ∧ pDvd d b) :
    let res := pXgcdAux fuel r0 r1 s0 s1 t0 t1
    pTrim res.1 = res.1 ∧
    pAdd (pMul res.2.1 a) (pMul res.2.2 b) = res.1 ∧
    pDvd res.1 a ∧ pDvd res.1 b ∧
    (∀ d, pDvd d a → pDvd d b → pDvd d res.1) := by
  induction fuel generalizing r0 r1 s0 s1 t0 t1 with
  | zero => exact absurd hfuel (Nat.not_lt_zero _)
  | succ fuel' ih =>
    unfold pXgcdAux
    by_cases hr1 : pTrim r1 = []
    · rw [ite_true' (pTrim r1 = []) hr1]
      have hr1_nil : r1 = [] := hr1_trim ▸ hr1
      have hsub := hc1 r0 (pDvd_refl r0) (by rw [hr1_nil]; exact pDvd_zero r0)
      refine ⟨pTrim_pTrim r0, ?_, ?_, ?_, ?_⟩
      · rw [pMul_pTrim_left, pMul_pTrim_left, hs0, hr0_trim]
      · exact pDvd_pTrim_left.mpr hsub.1
      · exact pDvd_pTrim_left.mpr hsub.2
      · intro d hda hdb
        exact pDvd_pTrim_right.mpr (hc0 d hda hdb).1
    · rw [ite_false' (pTrim r1 = []) hr1]
      have hspec := pDivMod_spec r0 r1 hr1
      let q := (pDivMod r0 r1).1
      let r2 := (pDivMod r0 r1).2
      rcases hspec with ⟨_, hr2_trim, hr2_lt, heq⟩
      rw [hr1_trim, hr0_trim] at heq
      rw [hr1_trim] at hr2_lt
      have hr2_eq : r2 = pSub r0 (pMul q r1) := by
        have h1 := congrArg (fun x => pSub x (pMul q r1)) heq
        rw [pAdd_comm, pAdd_sub_cancel, hr2_trim] at h1
        exact h1
      let s2 := pSub s0 (pMul q s1)
      let t2 := pSub t0 (pMul q t1)
      have hs2 : pAdd (pMul s2 a) (pMul t2 b) = r2 := by
        change pAdd (pMul (pSub s0 (pMul q s1)) a) (pMul (pSub t0 (pMul q t1)) b) = r2
        rw [pMul_pSub_left, pMul_pSub_left, pMul_assoc, pMul_assoc]
        rw [pSub_eq_add_neg, pSub_eq_add_neg]
        have hre : pAdd (pAdd (pMul s0 a) (pNeg (pMul q (pMul s1 a))))
            (pAdd (pMul t0 b) (pNeg (pMul q (pMul t1 b)))) =
            pAdd (pAdd (pMul s0 a) (pMul t0 b))
              (pNeg (pMul q (pAdd (pMul s1 a) (pMul t1 b)))) := by
          rw [pAdd_assoc (pMul s0 a), ← pAdd_assoc (pNeg _),
              pAdd_comm (pNeg (pMul q (pMul s1 a))) (pMul t0 b),
              pAdd_assoc (pMul t0 b), ← pAdd_assoc (pMul s0 a)]
          have hneg : pAdd (pNeg (pMul q (pMul s1 a))) (pNeg (pMul q (pMul t1 b))) =
              pNeg (pMul q (pAdd (pMul s1 a) (pMul t1 b))) := by
            rw [pMul_add_right]
            change pAdd (pScale (pGl - 1) _) (pScale (pGl - 1) _) = pScale (pGl - 1) _
            rw [← pScale_pAdd]
          rw [hneg]
        rw [hre, hs0, hs1, ← pSub_eq_add_neg, hr2_eq]
      have hdiv0 : ∀ d, pDvd d a → pDvd d b → pDvd d r1 ∧ pDvd d r2 := by
        intro d hda hdb
        rcases hc0 d hda hdb with ⟨hdr0, hdr1⟩
        refine ⟨hdr1, ?_⟩
        rw [hr2_eq]
        exact pDvd_sub hdr0 (pDvd_mul_left q hdr1)
      have hdiv1 : ∀ d, pDvd d r1 → pDvd d r2 → pDvd d a ∧ pDvd d b := by
        intro d hdr1 hdr2
        have hdr0 : pDvd d r0 := by
          rw [← heq]
          exact pDvd_add (pDvd_mul_left q hdr1) hdr2
        exact hc1 d hdr0 hdr1
      exact ih r1 r2 s1 s2 t1 t2 hr1_trim hr2_trim
        (Nat.lt_of_lt_of_le hr2_lt (Nat.le_of_lt_succ hfuel)) hs1 hs2 hdiv0 hdiv1

theorem pXgcd_spec (a b : List Nat) :
    let res := pXgcd a b
    let g := res.1
    let s := res.2.1
    let t := res.2.2
    pTrim g = g ∧
    pAdd (pMul s a) (pMul t b) = g ∧
    pDvd g a ∧ pDvd g b ∧
    (∀ d, pDvd d a → pDvd d b → pDvd d g) := by
  unfold pXgcd
  have hs0_init : pAdd (pMul [1] (pTrim a)) (pMul [] (pTrim b)) = pTrim a := by
    rw [pMul_one_left, pMul_zero_left, pAdd_zero_right, pTrim_pTrim, pTrim_pTrim]
  have hs1_init : pAdd (pMul [] (pTrim a)) (pMul [1] (pTrim b)) = pTrim b := by
    rw [pMul_zero_left, pMul_one_left, pAdd_zero_left, pTrim_pTrim, pTrim_pTrim]
  have h1 := pXgcdAux_spec ((pTrim b).length +
    1) (pTrim a) (pTrim b) (pTrim a) (pTrim b) [1] [] [] [1]
    (pTrim_pTrim a) (pTrim_pTrim b) (Nat.lt_succ_self _) hs0_init hs1_init
    (fun d ha hb => ⟨ha, hb⟩) (fun d ha hb => ⟨ha, hb⟩)
  dsimp only at h1 ⊢
  rcases h1 with ⟨htr, hbez, hda, hdb, hmax⟩
  refine ⟨htr, ?_, ?_, ?_, ?_⟩
  · simpa [pMul_pTrim_right] using hbez
  · exact pDvd_pTrim_right.mp hda
  · exact pDvd_pTrim_right.mp hdb
  · intro d ha hb
    exact hmax d (pDvd_pTrim_right.mpr ha) (pDvd_pTrim_right.mpr hb)

private theorem pLead_trimmed (l : List Nat) (hl : l ≠ []) (hbound : ∀ x ∈ l, x < pGl) :
    (match l with | [] => 0 | x :: xs => (x :: xs).getLast (by intro h; cases h)) =
      pLeadCoeff l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hx : x < pGl := hbound x (by simp)
      simp [pLeadCoeff, Nat.mod_eq_of_lt hx]
    | cons y ys =>
      have hne : (y :: ys) ≠ [] := List.cons_ne_nil y ys
      have hb' : ∀ c ∈ (y :: ys), c < pGl := fun c hc => hbound c (by simp [hc])
      simp only [List.getLast_cons hne, pLeadCoeff]
      exact ih hne hb'

theorem pLead_eq_pLeadCoeff (a : List Nat) (h : pTrim a ≠ []) :
    pLead a = pLeadCoeff (pTrim a) := by
  unfold pLead
  cases htr : pTrim a with
  | nil => exact absurd htr h
  | cons x xs =>
    exact pLead_trimmed (x :: xs) (List.cons_ne_nil x xs) (by rw [← htr]; exact pTrim_lt a)

theorem irred_dvd_mul (f a b : List Nat) (hf : IsIrreducibleOverGl f) (hdvd : pDvd f (pMul a b)) :
    pDvd f a ∨ pDvd f b := by
  have hspec := pXgcd_spec f a
  let g := (pXgcd f a).1
  let s := (pXgcd f a).2.1
  let t := (pXgcd f a).2.2
  rcases hspec with ⟨hg_trim, hbez, hgf, hga, _⟩
  rcases hgf with ⟨q, hq⟩
  have hf_ne : pTrim f ≠ [] := by
    intro h0; have := hf.1; rw [h0] at this; exact absurd this (by decide)
  have hlen := hf.2.2 q g hq
  rcases hlen with hq1 | hg1
  · have hq_ne : pTrim q ≠ [] := by
      intro h0
      rw [← pMul_pTrim_left q g, h0, pMul_zero_left, pTrim_nil_eq] at hq
      exact hf_ne hq
    have hq_pos : 0 < (pTrim q).length := length_pos_ne_nil (pTrim q) hq_ne
    have hq_eq1 : (pTrim q).length = 1 := Nat.le_antisymm hq1 hq_pos
    cases hq_list : pTrim q with
    | nil => exact absurd hq_list hq_ne
    | cons c cs =>
      cases cs with
      | nil =>
        have hc_ne : c ≠ 0 := by
          intro hcz; subst hcz
          have h0 : pTrim [0] = [] := by decide
          have htr := pTrim_pTrim q
          rw [hq_list, h0] at htr; exact hq_ne (hq_list ▸ htr.symm)
        have hc_lt : c < pGl := pTrim_lt q c (by rw [hq_list]; exact List.mem_singleton.mpr rfl)
        have hc_mod : c % pGl ≠ 0 := by rw [Nat.mod_eq_of_lt hc_lt]; exact hc_ne
        let ci := glInv c
        have hci : glMul c ci = 1 := glMul_glInv_right c hc_mod
        have hcci : pMul [c] [ci] = [1] := by
          have h1_trim : pTrim [1] = [1] := by decide
          rw [pMul_singleton_right, ← pTrim_pScale ci [c], ← h1_trim, pTrim_eq_iff_coeff]
          intro i
          cases i with
          | zero =>
            rw [pCoeff_pScale_mod, pCoeff, pCoeff, Nat.mod_eq_of_lt (by decide : 1 < pGl),
                Nat.mul_comm ci c]
            unfold glMul at hci; exact hci
          | succ k =>
            rw [pCoeff_pScale_mod, pCoeff, pCoeff]
            change (ci * pCoeff [] k) % pGl = pCoeff [] k % pGl
            rw [pCoeff_nil, Nat.mul_zero]
        have hfg : pDvd f g := by
          refine ⟨[ci], ?_⟩
          have hq' : pMul [c] g = pTrim f := by
            rw [← pMul_pTrim_left q g, hq_list, pTrim_pMul] at hq
            exact hq.symm
          have h2 := congrArg (fun x => pMul [ci] x) hq'
          rw [← pMul_assoc, pMul_comm [ci] [c], hcci, pMul_one_left, hg_trim,
            pMul_pTrim_right] at h2
          rw [pTrim_pMul, hg_trim]
          exact h2
        exact Or.inl (pDvd_trans hfg hga)
      | cons d ds =>
        rw [hq_list] at hq_eq1
        exact absurd hq_eq1 (Nat.ne_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ ds.length)))
  · have hg_ne : pTrim g ≠ [] := by
      intro h0
      rw [← pMul_pTrim_right q g, h0, pMul_zero_right, pTrim_nil_eq] at hq
      exact hf_ne hq
    have hg_pos : 0 < (pTrim g).length := length_pos_ne_nil (pTrim g) hg_ne
    have hg_eq1 : (pTrim g).length = 1 := Nat.le_antisymm hg1 hg_pos
    rw [hg_trim] at hg_eq1
    cases hg_list : (pXgcd f a).1 with
    | nil => rw [hg_list] at hg_eq1; exact absurd hg_eq1 (by decide)
    | cons c cs =>
      cases cs with
      | nil =>
        have hc_ne : c ≠ 0 := by
          intro hcz; subst hcz
          have h0 : pTrim [0] = [] := by decide
          rw [hg_list, h0] at hg_trim; exact List.cons_ne_nil _ _ hg_trim.symm
        have hc_lt : c < pGl :=
          pTrim_lt (pXgcd f a).1 c (by rw [hg_trim, hg_list]; exact List.mem_singleton.mpr rfl)
        have hc_mod : c % pGl ≠ 0 := by rw [Nat.mod_eq_of_lt hc_lt]; exact hc_ne
        let ci := glInv c
        have hci : glMul c ci = 1 := glMul_glInv_right c hc_mod
        have hmul1 : pMul [c] [ci] = [1] := by
          have h1_trim : pTrim [1] = [1] := by decide
          rw [pMul_singleton_right, ← pTrim_pScale ci [c], ← h1_trim, pTrim_eq_iff_coeff]
          intro i
          cases i with
          | zero =>
            rw [pCoeff_pScale_mod, pCoeff, pCoeff, Nat.mod_eq_of_lt (by decide : 1 < pGl),
                Nat.mul_comm ci c]
            unfold glMul at hci; exact hci
          | succ k =>
            rw [pCoeff_pScale_mod, pCoeff, pCoeff]
            change (ci * pCoeff [] k) % pGl = pCoeff [] k % pGl
            rw [pCoeff_nil, Nat.mul_zero]
        have h1 : pAdd (pMul (pMul [ci] s) f) (pMul (pMul [ci] t) a) = [1] := by
          rw [pMul_assoc, pMul_assoc, ← pMul_add_right, hbez, hg_list, pMul_comm, hmul1]
        have hb1 := congrArg (fun x => pMul x b) h1
        rw [pMul_one_left, pMul_add_left, pMul_assoc (pMul [ci] s) f b,
            pMul_assoc (pMul [ci] t) a b] at hb1
        have hdvd_b : pDvd f (pTrim b) := by
          rw [← hb1]
          exact pDvd_add
            (pDvd_mul_left (pMul [ci] s) (pDvd_mul_right b (pDvd_refl f)))
            (pDvd_mul_left (pMul [ci] t) hdvd)
        exact Or.inr (pDvd_pTrim_right.mp hdvd_b)
      | cons d ds =>
        rw [hg_list] at hg_eq1
        exact absurd hg_eq1 (Nat.ne_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ ds.length)))

/-! ## Constructive Irreducible Factor Extraction (Zero Classical.choice) -/

/-- Decode a base-`pGl` natural number into a fixed-length polynomial coefficient list. -/
def natToPoly : Nat → Nat → List Nat
  | 0, _ => []
  | len + 1, code => (code % pGl) :: natToPoly len (code / pGl)

/-- Encode a polynomial coefficient list as a base-`pGl` natural number. -/
def polyToNat : List Nat → Nat
  | [] => 0
  | c :: cs => c + pGl * polyToNat cs

theorem natToPoly_polyToNat (a : List Nat) (hbound : ∀ c ∈ a, c < pGl) :
    natToPoly a.length (polyToNat a) = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < pGl := hbound x (by simp)
    have hxs : ∀ c ∈ xs, c < pGl := fun c hc => hbound c (by simp [hc])
    simp only [List.length_cons, polyToNat, natToPoly]
    have hmod : (x + pGl * polyToNat xs) % pGl = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have hdiv : (x + pGl * polyToNat xs) / pGl = polyToNat xs := by
      rw [Nat.add_mul_div_left _ _ pGl_pos, Nat.div_eq_of_lt hx, Nat.zero_add]
    rw [hmod, hdiv, ih hxs]

theorem polyToNat_lt (a : List Nat) (hbound : ∀ c ∈ a, c < pGl) :
    polyToNat a < pGl ^ a.length := by
  induction a with
  | nil => simp [polyToNat]
  | cons x xs ih =>
    have hx : x < pGl := hbound x (by simp)
    have hxs : polyToNat xs < pGl ^ xs.length := ih (fun c hc => hbound c (by simp [hc]))
    simp only [List.length_cons, polyToNat, Nat.pow_succ']
    have h1 : x + pGl * polyToNat xs < pGl + pGl * polyToNat xs := Nat.add_lt_add_right hx _
    have h2 : pGl + pGl * polyToNat xs = pGl * (polyToNat xs + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have h3 : pGl * (polyToNat xs + 1) ≤ pGl * pGl ^ xs.length :=
      Nat.mul_le_mul_left pGl hxs
    exact Nat.lt_of_lt_of_le h1 (h2 ▸ h3)

private theorem pCoeff_append (xs ys : List Nat) (i : Nat) :
    pCoeff (xs ++ ys) i = if i < xs.length then pCoeff xs i else pCoeff ys (i - xs.length) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp [pCoeff]
    | succ k =>
      simp only [List.cons_append, List.length_cons, pCoeff]
      rw [ih k]
      by_cases hk : k < xs.length
      · have hk1 : k + 1 < xs.length + 1 := Nat.succ_lt_succ hk
        rw [ite_true' (k < xs.length) hk, ite_true' (k + 1 < xs.length + 1) hk1]
      · have hk1 : ¬(k + 1 < xs.length + 1) := by omega
        have hsub : k - xs.length = k + 1 - (xs.length + 1) := by omega
        rw [ite_false' (k < xs.length) hk, ite_false' (k + 1 < xs.length + 1) hk1, hsub]

private theorem pCoeff_replicate_zero (m i : Nat) :
    pCoeff (List.replicate m 0) i = 0 := by
  induction m generalizing i with
  | zero => exact pCoeff_nil i
  | succ m' ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k

private theorem pLeadCoeff_pScale_monic (a : List Nat) (htrim : pTrim a = a) (hne : a ≠ []) :
    let ci := glInv (pLeadCoeff a)
    pTrim (pScale ci a) = pScale ci a ∧
    (pScale ci a).length = a.length ∧
    pLead (pScale ci a) = 1 := by
  intro ci
  have hlead_ne : pLeadCoeff a ≠ 0 := pLeadCoeff_trimmed_ne_zero a htrim hne
  have hlead_lt : pLeadCoeff a < pGl := pLeadCoeff_lt a htrim hne
  have hlead_mod : pLeadCoeff a % pGl ≠ 0 := by rw [Nat.mod_eq_of_lt hlead_lt]; exact hlead_ne
  have hci : glMul (pLeadCoeff a) ci = 1 := glMul_glInv_right (pLeadCoeff a) hlead_mod
  have htr : pTrim (pScale ci a) = pScale ci a := pTrim_pTrim _
  have htop : pCoeff (pScale ci a) (a.length - 1) = 1 := by
    rw [pCoeff_pScale, ← mod_mul_right ci (pCoeff a (a.length - 1)), pCoeff_length_sub_one a hne,
        mod_mul_right, Nat.mul_comm ci (pLeadCoeff a)]
    unfold glMul at hci; exact hci
  have hgt_len : a.length - 1 < (pScale ci a).length := by
    have h1 := pTrim_length_gt_of_coeff_ne_zero (pScale ci a) (a.length - 1) (by
      rw [htop]; intro hz; exact absurd hz (by decide))
    rwa [htr] at h1
  have hle_len : (pScale ci a).length ≤ a.length := by
    have h1 := pTrim_length_le_of_coeff_zero (pScale ci a) a.length (fun k hk => by
      rw [pCoeff_pScale_mod, pCoeff_ge_length a k hk, Nat.mul_zero, Nat.zero_mod])
    rwa [htr] at h1
  have hpos_a : 0 < a.length := length_pos_ne_nil a hne
  have hlen_eq : (pScale ci a).length = a.length := by omega
  have hsc_ne : pScale ci a ≠ [] := ne_nil_of_len_pos (pScale ci a) (by omega)
  have hlead_eq : pLead (pScale ci a) = 1 := by
    rw [pLead_eq_pLeadCoeff (pScale ci a) (by rwa [htr]), htr]
    have hlast := pCoeff_length_sub_one (pScale ci a) hsc_ne
    rw [hlen_eq, htop] at hlast
    have hlt1 : pLeadCoeff (pScale ci a) < pGl := pLeadCoeff_lt (pScale ci a) htr hsc_ne
    rw [Nat.mod_eq_of_lt hlt1] at hlast
    have h1lt : (1 : Nat) < pGl := by decide
    rw [Nat.mod_eq_of_lt h1lt] at hlast
    exact hlast.symm
  exact ⟨htr, hlen_eq, hlead_eq⟩

/-- Bounded exhaustive search for a degree `>= 1` divisor of `f`. -/
def findProperDivAux (len : Nat) (f : List Nat) : Nat → Option (List Nat)
  | 0 => none
  | rem + 1 =>
    let a := pTrim (natToPoly len rem)
    if 2 ≤ a.length && (pMod f a).isEmpty then some a
    else findProperDivAux len f rem

private theorem pTrim_length_le (a : List Nat) : (pTrim a).length ≤ a.length :=
  pTrim_length_le_of_coeff_zero a a.length (fun k hk => by rw [pCoeff_ge_length a k hk,
    Nat.zero_mod])

private theorem natToPoly_length (len code : Nat) : (natToPoly len code).length = len := by
  induction len generalizing code with
  | zero => rfl
  | succ len' ih => simp [natToPoly, ih]

private theorem findProperDivAux_some (len : Nat) (f : List Nat) (n : Nat) (a : List Nat)
    (h : findProperDivAux len f n = some a) :
    pTrim a = a ∧ 2 ≤ a.length ∧ a.length ≤ len ∧ pMod f a = [] := by
  induction n with
  | zero => simp [findProperDivAux] at h
  | succ rem ih =>
    unfold findProperDivAux at h
    by_cases hcond : (2 ≤
      (pTrim (natToPoly len rem)).length && (pMod f (pTrim (natToPoly len rem))).isEmpty) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hcond
      have hle : (pTrim (natToPoly len rem)).length ≤ len := by
        calc (pTrim (natToPoly len rem)).length
            ≤ (natToPoly len rem).length := pTrim_length_le _
          _ = len := natToPoly_length len rem
      exact ⟨pTrim_pTrim _, hcond.1, hle, hcond.2⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      exact ih h

private theorem findProperDivAux_none (len : Nat) (f : List Nat) (n : Nat)
    (h : findProperDivAux len f n = none) :
    ∀ code, code < n →
      let a := pTrim (natToPoly len code)
      ¬(2 ≤ a.length ∧ pMod f a = []) := by
  induction n with
  | zero => intro code hlt; omega
  | succ rem ih =>
    unfold findProperDivAux at h
    by_cases hcond : (2 ≤
      (pTrim (natToPoly len rem)).length && (pMod f (pTrim (natToPoly len rem))).isEmpty) = true
    · simp [hcond] at h
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      intro code hlt
      by_cases heq : code = rem
      · subst heq
        dsimp only
        intro ⟨hlen, hmod⟩
        apply hcond
        simp [hlen, hmod]
      · exact ih h code (by omega)

theorem exists_irred_dvd_aux :
    ∀ n : Nat, ∀ f : List Nat, (pTrim f).length = n → 2 ≤ n →
      ∃ g : List Nat, IsIrreducibleOverGl g ∧ pDvd g f := by
  intro n
  refine Nat.strongRecOn (motive := fun k => ∀ f : List Nat, (pTrim f).length = k → 2 ≤ k →
      ∃ g : List Nat, IsIrreducibleOverGl g ∧ pDvd g f) n ?_
  intro n ih f hfn hn2
  have hf_ne : pTrim f ≠ [] := ne_nil_of_len_pos (pTrim f) (by omega)
  cases hfind : findProperDivAux (n - 1) f (pGl ^ (n - 1)) with
  | some a =>
    rcases findProperDivAux_some (n - 1) f (pGl ^ (n -
      1)) a hfind with ⟨ha_trim, ha_len, ha_le, ha_mod⟩
    have ha_ne : pTrim a ≠ [] := by
      intro hz
      rw [← ha_trim] at ha_len
      rw [hz, List.length_nil] at ha_len
      omega
    have ha_dvd : pDvd a f := (pDvd_iff_pMod_eq_nil a f ha_ne).mpr ha_mod
    have ha_lt_n : a.length < n := by omega
    rcases ih a.length ha_lt_n a (by rw [ha_trim]) ha_len with ⟨g, hg_irred, hg_dvd_a⟩
    exact ⟨g, hg_irred, pDvd_trans hg_dvd_a ha_dvd⟩
  | none =>
    let ci := glInv (pLeadCoeff (pTrim f))
    let fm := pScale ci (pTrim f)
    have hsc := pLeadCoeff_pScale_monic (pTrim f) (pTrim_pTrim f) hf_ne
    rcases hsc with ⟨hfm_trim, hfm_len, hfm_lead⟩
    have hlead_ne : pLeadCoeff (pTrim f) ≠ 0 :=
      pLeadCoeff_trimmed_ne_zero (pTrim f) (pTrim_pTrim f) hf_ne
    have hlead_lt : pLeadCoeff (pTrim f) < pGl :=
      pLeadCoeff_lt (pTrim f) (pTrim_pTrim f) hf_ne
    have hlead_mod : pLeadCoeff (pTrim f) % pGl ≠ 0 := by
      rw [Nat.mod_eq_of_lt hlead_lt]; exact hlead_ne
    have hci : glMul (pLeadCoeff (pTrim f)) ci = 1 := glMul_glInv_right _ hlead_mod
    have hfm_dvd_f : pDvd fm f := by
      refine ⟨[pLeadCoeff (pTrim f)], ?_⟩
      rw [pMul_singleton_left]
      change pTrim f = pTrim (pScale (pLeadCoeff (pTrim f)) (pScale ci (pTrim f)))
      rw [pScale_pScale]
      have h1 : (pLeadCoeff (pTrim f) * ci) % pGl = 1 := by
        unfold glMul at hci; exact hci
      rw [h1, pScale_one, pTrim_pTrim, pTrim_pTrim]
    have hfm_pos : 0 < fm.length := by
      have : (pScale ci (pTrim f)).length = (pTrim f).length := hfm_len
      change 0 < (pScale ci (pTrim f)).length
      rw [this, hfn]; exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hn2
    have hfm_ne : fm ≠ [] := ne_nil_of_len_pos fm hfm_pos
    refine ⟨fm, ⟨by rw [hfm_trim, hfm_len, hfn]; exact hn2, hfm_lead, ?_⟩, hfm_dvd_f⟩
    · intro a b hab
      rw [hfm_trim] at hab
      by_cases ha1 : (pTrim a).length ≤ 1
      · exact Or.inl ha1
      · by_cases hb1 : (pTrim b).length ≤ 1
        · exact Or.inr hb1
        · exfalso
          have ha_ne : pTrim a ≠ [] := by
            intro hz
            rw [← pMul_pTrim_left a b, hz, pMul_zero_left, pTrim_nil_eq] at hab
            exact hfm_ne hab
          have hb_ne : pTrim b ≠ [] := by
            intro hz
            rw [← pMul_pTrim_right a b, hz, pMul_zero_right, pTrim_nil_eq] at hab
            exact hfm_ne hab
          have ha_ge2 : 2 ≤ (pTrim a).length := by omega
          have hb_ge2 : 2 ≤ (pTrim b).length := by omega
          have hlen_prod := (pMul_nonzero_length a b ha_ne hb_ne).2
          rw [← pTrim_pMul a b, ← hab, hfm_len, hfn] at hlen_prod
          have ha_le : (pTrim a).length ≤ n - 1 := by omega
          let padded := pTrim a ++ List.replicate ((n - 1) - (pTrim a).length) 0
          have hpad_len : padded.length = n - 1 := by
            simp [padded, List.length_append, List.length_replicate]; omega
          have hpad_bound : ∀ c ∈ padded, c < pGl := by
            intro c hc
            simp only [padded, List.mem_append, List.mem_replicate] at hc
            rcases hc with hm | ⟨_, rfl⟩
            · exact pTrim_lt a c hm
            · exact pGl_pos
          have hpad_trim : pTrim padded = pTrim a := by
            rw [← pTrim_pTrim a, pTrim_eq_iff_coeff]
            intro i
            rw [pCoeff_append]
            by_cases hi : i < (pTrim a).length
            · rw [ite_true' (i < (pTrim a).length) hi]
            · rw [ite_false' (i < (pTrim a).length) hi, pCoeff_replicate_zero]
              rw [pCoeff_ge_length (pTrim a) i (Nat.le_of_not_lt hi)]
          have hcode_lt : polyToNat padded < pGl ^ (n - 1) := by
            rw [← hpad_len]
            exact polyToNat_lt padded hpad_bound
          have hnone := findProperDivAux_none (n - 1) f (pGl ^ (n -
            1)) hfind (polyToNat padded) hcode_lt
          dsimp only at hnone
          rw [← hpad_len, natToPoly_polyToNat padded hpad_bound, hpad_trim] at hnone
          apply hnone
          refine ⟨ha_ge2, ?_⟩
          have ha_dvd_fm : pDvd (pTrim a) fm :=
            ⟨pTrim b, by rw [pTrim_pMul, pMul_comm, pMul_pTrim_left, pMul_pTrim_right, ← pTrim_pMul,
              ← hab, hfm_trim]⟩
          exact (pDvd_iff_pMod_eq_nil (pTrim a) f (by rwa [pTrim_pTrim])).mp
            (pDvd_trans ha_dvd_fm hfm_dvd_f)

theorem exists_irred_dvd (f : List Nat) (hf : 2 ≤ (pTrim f).length) :
    ∃ g : List Nat, IsIrreducibleOverGl g ∧ pDvd g f :=
  exists_irred_dvd_aux (pTrim f).length f rfl hf

/-! ## Polynomial Exponentiation, Fermat's Little Theorem in F_p[X]/(g), and Frobenius -/

theorem pPow_zero (a : List Nat) : pPow a 0 = [1] := rfl
theorem pPow_succ (a : List Nat) (n : Nat) : pPow a (n + 1) = pMul a (pPow a n) := rfl

theorem pPow_one (a : List Nat) : pPow a 1 = pTrim a := by
  rw [pPow_succ, pPow_zero, pMul_one_right]

theorem pTrim_pPow (a : List Nat) (n : Nat) : pTrim (pPow a n) = pPow a n := by
  cases n with
  | zero => rfl
  | succ k => exact pTrim_pMul _ _

theorem pPow_add (a : List Nat) (m n : Nat) :
    pPow a (m + n) = pMul (pPow a m) (pPow a n) := by
  induction m with
  | zero => rw [Nat.zero_add, pPow_zero, pMul_one_left, pTrim_pPow]
  | succ m' ih => rw [Nat.succ_add, pPow_succ, ih, pPow_succ, pMul_assoc]

theorem pPow_mul (a : List Nat) (m n : Nat) : pPow a (m * n) = pPow (pPow a m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, pPow_zero, pPow_zero]
  | succ n' ih => rw [Nat.mul_succ, Nat.add_comm, pPow_add, ih, pPow_succ]

theorem pPow_pTrim (a : List Nat) (n : Nat) : pPow (pTrim a) n = pPow a n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pPow_succ, pPow_succ, pMul_pTrim_left, ih]

theorem pPow_pMul (a b : List Nat) (n : Nat) :
    pPow (pMul a b) n = pMul (pPow a n) (pPow b n) := by
  induction n with
  | zero => rw [pPow_zero, pPow_zero, pPow_zero, pMul_one_left]; decide
  | succ k ih =>
    rw [pPow_succ, pPow_succ, pPow_succ, ih]
    rw [← pMul_assoc (pMul a b), pMul_assoc a b (pPow a k), pMul_comm b (pPow a k),
        ← pMul_assoc a (pPow a k) b, pMul_assoc (pMul a (pPow a k)) b (pPow b k)]

private theorem pTrim_pNeg (a : List Nat) : pTrim (pNeg a) = pNeg a := pTrim_pScale (pGl - 1) a

private theorem pNeg_pNeg (a : List Nat) : pNeg (pNeg a) = pTrim a := by
  change pScale (pGl - 1) (pScale (pGl - 1) a) = pTrim a
  rw [pScale_pScale]
  have hsq : ((pGl - 1) * (pGl - 1)) % pGl = 1 := by decide
  rw [hsq, pScale_one]

private theorem pMod_pTrim_self (a g : List Nat) : pMod (pTrim a) g = pMod a g := by
  unfold pMod pDivMod; rw [pTrim_pTrim]

private theorem pTrim_pMod_self (a g : List Nat) (hg : pTrim g ≠ []) :
    pTrim (pMod a g) = pMod a g := (pDivMod_spec a g hg).2.1

theorem pDvd_sub_iff_pMod_eq (x y g : List Nat) (hg : pTrim g ≠ []) :
    pDvd g (pSub x y) ↔ pMod x g = pMod y g := by
  have hx := pDivMod_spec x g hg
  have hy := pDivMod_spec y g hg
  constructor
  · intro hd
    rw [pDvd_iff_pMod_eq_nil g (pSub x y) hg] at hd
    have hrx : pMod x g = pSub (pTrim x) (pMul (pDivMod x g).1 (pTrim g)) := by
      have h1 := congrArg (fun z => pSub z (pMul (pDivMod x g).1 (pTrim g))) hx.2.2.2
      rw [pAdd_comm, pAdd_sub_cancel, hx.2.1] at h1
      exact h1
    have hry : pMod y g = pSub (pTrim y) (pMul (pDivMod y g).1 (pTrim g)) := by
      have h1 := congrArg (fun z => pSub z (pMul (pDivMod y g).1 (pTrim g))) hy.2.2.2
      rw [pAdd_comm, pAdd_sub_cancel, hy.2.1] at h1
      exact h1
    have hdiff : pSub (pMod x g) (pMod y g) =
        pSub (pSub x y) (pMul (pSub (pDivMod x g).1 (pDivMod y g).1) (pTrim g)) := by
      rw [hrx, hry, pMul_pSub_left, pSub_pTrim_left, pSub_pTrim_left]
      simp only [pSub_eq_add_neg]
      have hn1 : pNeg (pAdd y (pNeg (pMul (pDivMod y g).1 (pTrim g)))) =
          pAdd (pNeg y) (pMul (pDivMod y g).1 (pTrim g)) := by
        change pScale (pGl - 1) (pAdd y (pNeg (pMul (pDivMod y g).1 (pTrim g)))) = _
        rw [pScale_pAdd]
        change pAdd (pNeg y) (pNeg (pNeg (pMul (pDivMod y g).1 (pTrim g)))) = _
        rw [pNeg_pNeg, pTrim_pMul]
      have hn2 :
          pNeg (pAdd (pMul (pDivMod x g).1 (pTrim g)) (pNeg (pMul (pDivMod y g).1 (pTrim g)))) =
          pAdd (pNeg (pMul (pDivMod x g).1 (pTrim g))) (pMul (pDivMod y g).1 (pTrim g)) := by
        change pScale (pGl -
          1) (pAdd (pMul (pDivMod x g).1 (pTrim g)) (pNeg (pMul (pDivMod y g).1 (pTrim g)))) = _
        rw [pScale_pAdd]
        change pAdd (pNeg (pMul (pDivMod x g).1 (pTrim g)))
          (pNeg (pNeg (pMul (pDivMod y g).1 (pTrim g)))) = _
        rw [pNeg_pNeg, pTrim_pMul]
      rw [hn1, hn2, pAdd_assoc x (pNeg y), pAdd_assoc x,
          pAdd_comm (pNeg (pMul (pDivMod x g).1 (pTrim g)))
            (pAdd (pNeg y) (pMul (pDivMod y g).1 (pTrim g))),
          pAdd_assoc (pNeg y), pAdd_comm (pMul (pDivMod y g).1 (pTrim g))]
    have hdvd_r : pDvd g (pSub (pMod x g) (pMod y g)) := by
      rw [hdiff]
      exact pDvd_sub ((pDvd_iff_pMod_eq_nil g (pSub x y) hg).mpr hd)
        ⟨pSub (pDivMod x g).1 (pDivMod y g).1, by simp only [pTrim_pMul, pMul_pTrim_right]⟩
    by_cases hnil : pSub (pMod x g) (pMod y g) = []
    · have h0 := congrArg (fun z => pAdd z (pMod y g)) hnil
      rw [pSub_eq_add_neg, pAdd_assoc, pAdd_neg_left, pAdd_zero_right, pAdd_zero_left,
          pTrim_pMod_self x g hg, pTrim_pMod_self y g hg] at h0
      exact h0
    · rcases (pDvd_iff_mul_eq g (pSub (pMod x g) (pMod y g))).mp hdvd_r with ⟨q0, hq0⟩
      have htr : pTrim (pSub (pMod x g) (pMod y g)) = pSub (pMod x g) (pMod y g) := pTrim_pSub _ _
      rw [htr] at hq0
      have hq_ne : pTrim q0 ≠ [] := by
        intro hz
        rw [← pMul_pTrim_right g q0, hz, pMul_zero_right] at hq0
        exact hnil hq0.symm
      have hlen := (pMul_nonzero_length g q0 hg hq_ne).2
      rw [hq0] at hlen
      have hsub_len : (pSub (pMod x g) (pMod y g)).length < (pTrim g).length := by
        have h1 : (pMod x g).length < (pTrim g).length := hx.2.2.1
        have h2 : (pMod y g).length < (pTrim g).length := hy.2.2.1
        have hz : ∀ k, (if (pMod x g).length ≤
          (pMod y g).length then (pMod y g).length else (pMod x g).length) ≤ k →
            pCoeff (pSub (pMod x g) (pMod y g)) k % pGl = 0 := by
          intro k hk
          rw [pCoeff_pSub]
          by_cases hle : (pMod x g).length ≤ (pMod y g).length
          · have hk1 : (pMod x g).length ≤ k := by simp only [hle, ↓reduceIte] at hk; omega
            have hk2 : (pMod y g).length ≤ k := by simp only [hle, ↓reduceIte] at hk; exact hk
            rw [pCoeff_ge_length _ k hk1, pCoeff_ge_length _ k hk2]; decide
          · have hk2 : (pMod y g).length ≤ k := by simp only [hle, ↓reduceIte] at hk; omega
            have hk1 : (pMod x g).length ≤ k := by simp only [hle, ↓reduceIte] at hk; exact hk
            rw [pCoeff_ge_length _ k hk1, pCoeff_ge_length _ k hk2]; decide
        have hle_b := pTrim_length_le_of_coeff_zero (pSub (pMod x g) (pMod y g)) _ hz
        rw [htr] at hle_b
        by_cases hle : (pMod x g).length ≤ (pMod y g).length
        · simp only [hle, ↓reduceIte] at hle_b; exact Nat.lt_of_le_of_lt hle_b h2
        · simp only [hle, ↓reduceIte] at hle_b; exact Nat.lt_of_le_of_lt hle_b h1
      have hg_pos : 0 < (pTrim g).length := length_pos_ne_nil (pTrim g) hg
      have hq_pos : 0 < (pTrim q0).length := length_pos_ne_nil (pTrim q0) hq_ne
      omega
  · intro heq
    refine ⟨pSub (pDivMod x g).1 (pDivMod y g).1, ?_⟩
    rw [pTrim_pSub, pTrim_pMul, pMul_pSub_left, ← pMul_pTrim_right _ g, ← pMul_pTrim_right _ g]
    have hs : pSub (pTrim x) (pTrim y) =
        pSub (pMul (pDivMod x g).1 (pTrim g)) (pMul (pDivMod y g).1 (pTrim g)) := by
      rw [← hx.2.2.2, ← hy.2.2.2]
      change pSub (pAdd (pMul (pDivMod x g).1 (pTrim g)) (pMod x g))
                  (pAdd (pMul (pDivMod y g).1 (pTrim g)) (pMod y g)) = _
      rw [heq, pSub_eq_add_neg, pSub_eq_add_neg]
      have hng : pNeg (pAdd (pMul (pDivMod y g).1 (pTrim g)) (pMod y g)) =
          pAdd (pNeg (pMul (pDivMod y g).1 (pTrim g))) (pNeg (pMod y g)) := pScale_pAdd _ _ _
      rw [hng, pAdd_assoc, ← pAdd_assoc (pMod y g), pAdd_comm (pMod y g) (pNeg _),
          pAdd_assoc (pNeg _), pAdd_neg_right, pAdd_zero_right, pTrim_pNeg, ← pSub_eq_add_neg]
    rw [← pSub_pTrim_left, ← pSub_pTrim_right]
    exact hs

theorem pMod_pAdd_congr (a1 a2 b1 b2 g : List Nat) (hg : pTrim g ≠ [])
    (ha : pMod a1 g = pMod a2 g) (hb : pMod b1 g = pMod b2 g) :
    pMod (pAdd a1 b1) g = pMod (pAdd a2 b2) g := by
  have ha_sub := (pDvd_sub_iff_pMod_eq a1 a2 g hg).mpr ha
  have hb_sub := (pDvd_sub_iff_pMod_eq b1 b2 g hg).mpr hb
  have hsum : pDvd g (pSub (pAdd a1 b1) (pAdd a2 b2)) := by
    have heq : pSub (pAdd a1 b1) (pAdd a2 b2) = pAdd (pSub a1 a2) (pSub b1 b2) := by
      rw [pSub_eq_add_neg, pSub_eq_add_neg, pSub_eq_add_neg]
      change pAdd (pAdd a1 b1) (pScale (pGl - 1) (pAdd a2 b2)) = _
      rw [pScale_pAdd]
      change pAdd (pAdd a1 b1) (pAdd (pNeg a2) (pNeg b2)) = _
      rw [pAdd_assoc a1 b1, ← pAdd_assoc b1 (pNeg a2), pAdd_comm b1 (pNeg a2),
          pAdd_assoc (pNeg a2) b1, ← pAdd_assoc a1 (pNeg a2)]
    rw [heq]
    exact pDvd_add ha_sub hb_sub
  exact (pDvd_sub_iff_pMod_eq (pAdd a1 b1) (pAdd a2 b2) g hg).mp hsum

theorem pMod_pMul_congr (a1 a2 b1 b2 g : List Nat) (hg : pTrim g ≠ [])
    (ha : pMod a1 g = pMod a2 g) (hb : pMod b1 g = pMod b2 g) :
    pMod (pMul a1 b1) g = pMod (pMul a2 b2) g := by
  have ha_sub := (pDvd_sub_iff_pMod_eq a1 a2 g hg).mpr ha
  have hb_sub := (pDvd_sub_iff_pMod_eq b1 b2 g hg).mpr hb
  have hdvd : pDvd g (pSub (pMul a1 b1) (pMul a2 b2)) := by
    have heq : pSub (pMul a1 b1) (pMul a2 b2) =
        pAdd (pMul (pSub a1 a2) b1) (pMul a2 (pSub b1 b2)) := by
      rw [pMul_pSub_left, pMul_pSub_right, pSub_eq_add_neg, pSub_eq_add_neg, pSub_eq_add_neg]
      rw [pAdd_assoc, ← pAdd_assoc (pNeg (pMul a2 b1)), pAdd_comm (pNeg (pMul a2 b1)) (pMul a2 b1),
          pAdd_neg_right, pAdd_zero_left, pTrim_pNeg]
    rw [heq]
    exact pDvd_add (pDvd_mul_right b1 ha_sub) (pDvd_mul_left a2 hb_sub)
  exact (pDvd_sub_iff_pMod_eq (pMul a1 b1) (pMul a2 b2) g hg).mp hdvd

theorem pMod_pMod (a g : List Nat) (hg : pTrim g ≠ []) :
    pMod (pMod a g) g = pMod a g := by
  have h := pDivMod_spec a g hg
  have hdvd : pDvd g (pSub (pMod a g) a) := by
    refine ⟨pNeg (pDivMod a g).1, ?_⟩
    rw [pTrim_pSub, pTrim_pMul]
    have heq2 : pSub (pMod a g) a = pNeg (pMul (pDivMod a g).1 (pTrim g)) := by
      have hh := congrArg (fun z => pSub (pMod a g) z) h.2.2.2
      change pSub (pMod a g) (pAdd (pMul (pDivMod a g).1 (pTrim g)) (pMod a g)) =
        pSub (pMod a g) (pTrim a) at hh
      rw [pAdd_comm (pMul _ _) (pMod a g)] at hh
      have hss : pSub (pMod a g) (pAdd (pMod a g) (pMul (pDivMod a g).1 (pTrim g))) =
          pNeg (pMul (pDivMod a g).1 (pTrim g)) := by
        rw [pSub_eq_add_neg]
        change pAdd (pMod a g) (pScale (pGl -
          1) (pAdd (pMod a g) (pMul (pDivMod a g).1 (pTrim g)))) = _
        rw [pScale_pAdd]
        change pAdd (pMod a g) (pAdd (pNeg (pMod a g)) (pNeg (pMul (pDivMod a g).1 (pTrim g)))) = _
        rw [← pAdd_assoc, pAdd_neg_right, pAdd_zero_left, pTrim_pNeg]
      rw [hss, pSub_pTrim_right] at hh
      exact hh.symm
    rw [heq2]
    change pScale (pGl - 1) (pMul (pDivMod a g).1 (pTrim g)) =
      pMul (pScale (pGl - 1) (pDivMod a g).1) g
    rw [← pScale_pMul_left, pMul_pTrim_right]
  exact (pDvd_sub_iff_pMod_eq (pMod a g) a g hg).mp hdvd

theorem pMod_pPow (a : List Nat) (k : Nat) (g : List Nat) (hg : pTrim g ≠ []) :
    pMod (pPow a k) g = pMod (pPow (pMod a g) k) g := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    rw [pPow_succ, pPow_succ]
    exact pMod_pMul_congr a (pMod a g) (pPow a k') (pPow (pMod a g) k') g hg
      (pMod_pMod a g hg).symm ih

theorem pDvd_pMod_zero (a g : List Nat) (hg : pTrim g ≠ []) :
    pDvd g a ↔ pMod a g = [] :=
  pDvd_iff_pMod_eq_nil g a hg

theorem pMod_zero (g : List Nat) : pMod [] g = [] := by
  unfold pMod pDivMod
  cases hg : pTrim g with
  | nil => rfl
  | cons x xs =>
    simp [pTrim_nil_eq, pDivModAux, List.length]

theorem pDvd_one_length_le_one (g : List Nat) (hd : pDvd g [1]) : (pTrim g).length ≤ 1 := by
  rcases hd with ⟨q, hq⟩
  have h1_trim : pTrim [1] = [1] := by decide
  rw [h1_trim] at hq
  by_cases hg : pTrim g = []
  · rw [hg]; decide
  · have hq_ne : pTrim q ≠ [] := by
      intro hz
      rw [← pMul_pTrim_left q g, hz, pMul_zero_left, pTrim_nil_eq] at hq
      exact List.cons_ne_nil _ _ hq
    have hlen := (pMul_nonzero_length q g hq_ne hg).2
    rw [← pTrim_pMul q g, ← hq] at hlen
    have hq_pos : 0 < (pTrim q).length := length_pos_ne_nil (pTrim q) hq_ne
    simp only [List.length_singleton] at hlen
    omega

/-! ## Constructive `poly_fermat_little` in `F_{pGl}[X]/(g0)` -/

theorem polyToNat_pTrim (l : List Nat) (hb : ∀ c ∈ l, c < pGl) :
    polyToNat (pTrim l) = polyToNat l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < pGl := hb x (List.Mem.head xs)
    have hxs : ∀ c ∈ xs, c < pGl := fun c hc => hb c (List.Mem.tail x hc)
    have ihx := ih hxs
    by_cases hnil : pTrim xs = []
    · rw [hnil] at ihx
      have hx0 : polyToNat xs = 0 := ihx.symm
      by_cases hxz : (x % pGl == 0) = true
      · have hxze : x % pGl = 0 := eq_of_beq hxz
        have htr : pTrim (x :: xs) = [] := by
          conv => lhs; unfold pTrim
          rw [hnil]; simp [hxz]
        rw [htr]; unfold polyToNat
        rw [Nat.mod_eq_of_lt hx] at hxze
        rw [hx0, hxze]; rfl
      · have hxz' : (x % pGl == 0) = false := Bool.eq_false_iff.mpr hxz
        have htr : pTrim (x :: xs) = [x % pGl] := by
          conv => lhs; unfold pTrim
          rw [hnil]; simp [hxz']
        rw [htr]; unfold polyToNat
        rw [Nat.mod_eq_of_lt hx, hx0]; rfl
    · rw [pTrim_cons_ne x xs hnil, polyToNat, polyToNat, Nat.mod_eq_of_lt hx, ihx]

private theorem natToPoly_length_eq (len code : Nat) : (natToPoly len code).length = len :=
  natToPoly_length len code

private theorem natToPoly_lt (len code : Nat) : ∀ c ∈ natToPoly len code, c < pGl := by
  induction len generalizing code with
  | zero => intro c hc; cases hc
  | succ l ih =>
    intro c hc
    simp only [natToPoly, List.mem_cons] at hc
    rcases hc with rfl | htl
    · exact Nat.mod_lt _ pGl_pos
    · exact ih (code / pGl) c htl

private theorem div_lt_of_lt_mul_c {a b c : Nat} (h : a < b * c) : a / b < c := by
  rcases Nat.lt_or_ge (a / b) c with hlt | hge
  · exact hlt
  · exfalso
    have hmul : b * c ≤ b * (a / b) := Nat.mul_le_mul_left b hge
    have hle : b * (a / b) ≤ a := by
      have hdm : b * (a / b) + a % b = a := Nat.div_add_mod a b
      conv => rhs; rw [← hdm]
      exact Nat.le_add_right _ _
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans hmul hle) h)

private theorem polyToNat_natToPoly (len code : Nat) (hc : code < pGl ^ len) :
    polyToNat (natToPoly len code) = code := by
  induction len generalizing code with
  | zero =>
    simp only [Nat.pow_zero] at hc
    have hc0 : code = 0 := by omega
    subst hc0; rfl
  | succ l ih =>
    simp only [Nat.pow_succ'] at hc
    have hdiv : code / pGl < pGl ^ l := div_lt_of_lt_mul_c hc
    simp only [natToPoly, polyToNat]
    rw [ih (code / pGl) hdiv, Nat.add_comm, Nat.div_add_mod]

private theorem polyToNat_pos_of_trimmed_ne_nil (l : List Nat)
    (htr : pTrim l = l) (hne : l ≠ []) (hb : ∀ c ∈ l, c < pGl) :
    0 < polyToNat l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [polyToNat, Nat.mul_zero, Nat.add_zero]
      have hx_ne : x ≠ 0 := by
        intro hx0; subst hx0
        have h0 : pTrim [0] = [] := by decide
        rw [h0] at htr
        exact List.cons_ne_nil _ _ htr.symm
      omega
    | cons y ys =>
      have htail := ih (pTrim_cons_tail x (y :: ys) htr) (List.cons_ne_nil _ _)
        (fun c hc => hb c (List.Mem.tail x hc))
      have hmul : 0 < pGl * polyToNat (y :: ys) := Nat.mul_pos pGl_pos htail
      change 0 < x + pGl * polyToNat (y :: ys)
      omega

private theorem polyToNat_lt_of_len_le (l : List Nat) (d : Nat)
    (hlen : l.length ≤ d) (hb : ∀ c ∈ l, c < pGl) :
    polyToNat l < pGl ^ d := by
  have h1 := polyToNat_lt l hb
  have hpow : pGl ^ l.length ≤ pGl ^ d :=
    Nat.pow_le_pow_right pGl_pos hlen
  exact Nat.lt_of_lt_of_le h1 hpow

private def eraseNat (x : Nat) : List Nat → List Nat
  | [] => []
  | h :: t => if h = x then t else h :: eraseNat x t

private theorem mem_eraseNat_imp {x y : Nat} {l : List Nat} (hx : x ∈ eraseNat y l) : x ∈ l := by
  induction l with
  | nil => cases hx
  | cons h t ih =>
    unfold eraseNat at hx
    by_cases hyh : h = y
    · simp only [hyh, ↓reduceIte] at hx; exact List.Mem.tail _ hx
    · simp only [hyh, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hxt
      · exact List.Mem.head _
      · exact List.Mem.tail _ (ih hxt)

private theorem mem_eraseNat_of_ne {x y : Nat} {l : List Nat} (hne : x ≠ y) (hx : x ∈ l) :
    x ∈ eraseNat y l := by
  induction l with
  | nil => cases hx
  | cons h t ih =>
    unfold eraseNat
    by_cases hyh : h = y
    · simp only [hyh, ↓reduceIte]
      cases hx with
      | head => exact absurd hyh hne
      | tail _ hxt => exact hxt
    · simp only [hyh, ↓reduceIte]
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hxt => exact List.Mem.tail _ (ih hxt)

private theorem nodup_eraseNat (x : Nat) {l : List Nat} (h : l.Nodup) :
    (eraseNat x l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have hnt := (List.nodup_cons.mp h).1
    have hdt := (List.nodup_cons.mp h).2
    unfold eraseNat
    by_cases hxa : a = x
    · simp only [hxa, ↓reduceIte]; exact hdt
    · simp only [hxa, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨fun hm => hnt (mem_eraseNat_imp hm), ih hdt⟩

private theorem length_eraseNat_of_mem {x : Nat} {l : List Nat} (hx : x ∈ l) :
    (eraseNat x l).length + 1 = l.length := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    unfold eraseNat
    by_cases hxa : a = x
    · simp only [hxa, ↓reduceIte, List.length_cons]
    · simp only [hxa, ↓reduceIte, List.length_cons]
      cases hx with
      | head => exact absurd rfl hxa
      | tail _ hxt => rw [← ih hxt]

private theorem nodup_map_on_cf {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (h : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have hnt := (List.nodup_cons.mp h).1
    have hdt := (List.nodup_cons.mp h).2
    simp only [List.map]
    refine List.nodup_cons.mpr ⟨?_, ih (fun x hx y hy =>
      hinj x (List.Mem.tail a hx) y (List.Mem.tail a hy)) hdt⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hyt, hfy⟩
    have hay : y = a := hinj y (List.Mem.tail a hyt) a (List.Mem.head t) hfy
    subst hay
    exact hnt hyt

private theorem nodup_append_singleton_cf' {α : Type} {l : List α} {a : α}
    (hnd : l.Nodup) (hnot : a ∉ l) : (l ++ [a]).Nodup := by
  induction l with
  | nil => exact List.nodup_cons.mpr ⟨(fun h => by cases h), List.nodup_nil⟩
  | cons h t ih =>
    have h1 := List.nodup_cons.mp hnd
    have hne : h ≠ a := fun heq => hnot (heq ▸ List.Mem.head t)
    have hnot_t : a ∉ t := fun hm => hnot (List.Mem.tail h hm)
    simp only [List.cons_append]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h1.2 hnot_t⟩
    rcases List.mem_append.mp hm with hmt | hma
    · exact h1.1 hmt
    · cases hma with
      | head => exact hne rfl
      | tail _ hn => cases hn

private theorem nodup_range_cf' (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [List.range_succ]
    refine nodup_append_singleton_cf' ih (fun hm => ?_)
    have hlt := List.mem_range.mp hm
    omega

private def polyListProd (d : Nat) : List Nat → List Nat
  | [] => [1]
  | c :: cs => pMul (natToPoly d c) (polyListProd d cs)

private theorem polyListProd_erase (d : Nat) (g0 : List Nat) (hg : pTrim g0 ≠ [])
    {l : List Nat} {x : Nat} (hx : x ∈ l) :
    pMod (polyListProd d l) g0 =
      pMod (pMul (natToPoly d x) (polyListProd d (eraseNat x l))) g0 := by
  induction l with
  | nil => cases hx
  | cons h t ih =>
    unfold eraseNat
    by_cases hxh : h = x
    · subst hxh; simp only [↓reduceIte, polyListProd]
    · simp only [hxh, ↓reduceIte, polyListProd]
      have hxt : x ∈ t := by
        cases hx with
        | head => exact absurd rfl hxh
        | tail _ hm => exact hm
      have ihx := ih hxt
      rw [pMod_pMul_congr _ _ _ _ g0 hg rfl ihx]
      rw [← pMul_assoc, pMul_comm (natToPoly d h) (natToPoly d x), pMul_assoc]

private theorem polyListProd_eq_of_nodup_subset_len (d : Nat) (g0 : List Nat) (hg : pTrim g0 ≠ []) :
    ∀ l1 l2 : List Nat, l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 → x ∈ l2) → l1.length = l2.length →
      pMod (polyListProd d l1) g0 = pMod (polyListProd d l2) g0 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ _ hlen
    cases l2 with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons h t ih =>
    intro l2 hnd1 hnd2 hsub hlen
    have hh2 : h ∈ l2 := hsub h (List.Mem.head t)
    have hnot : h ∉ t := (List.nodup_cons.mp hnd1).1
    have hndt : t.Nodup := (List.nodup_cons.mp hnd1).2
    have hnd2' : (eraseNat h l2).Nodup := nodup_eraseNat h hnd2
    have hsub' : ∀ x, x ∈ t → x ∈ eraseNat h l2 := by
      intro x hxt
      have hne : x ≠ h := fun hc => hnot (hc ▸ hxt)
      exact mem_eraseNat_of_ne hne (hsub x (List.Mem.tail h hxt))
    have hlen' : t.length = (eraseNat h l2).length := by
      have hle := length_eraseNat_of_mem hh2
      simp only [List.length_cons] at hlen
      omega
    have hrec := ih (eraseNat h l2) hndt hnd2' hsub' hlen'
    rw [polyListProd_erase d g0 hg hh2]
    simp only [polyListProd]
    exact pMod_pMul_congr _ _ _ _ g0 hg rfl hrec

private theorem polyToNat_replicate_zero (m : Nat) : polyToNat (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => simp [List.replicate, polyToNat, ih]

private theorem polyToNat_append_replicate_zero (p : List Nat) (m : Nat) :
    polyToNat (p ++ List.replicate m 0) = polyToNat p := by
  induction p with
  | nil => simp [polyToNat, polyToNat_replicate_zero]
  | cons x xs ih => simp [polyToNat, ih]

private theorem natToPoly_polyToNat_pTrim (d : Nat) (p : List Nat)
    (htr : pTrim p = p) (hlen : p.length ≤ d) (hb : ∀ c ∈ p, c < pGl) :
    pTrim (natToPoly d (polyToNat p)) = p := by
  let padded := p ++ List.replicate (d - p.length) 0
  have hpad_len : padded.length = d := by
    simp [padded, List.length_append, List.length_replicate]; omega
  have hpad_bound : ∀ c ∈ padded, c < pGl := by
    intro c hc
    simp only [padded, List.mem_append, List.mem_replicate] at hc
    rcases hc with hm | ⟨_, rfl⟩
    · exact hb c hm
    · exact pGl_pos
  have hpad_val : polyToNat padded = polyToNat p := polyToNat_append_replicate_zero p _
  have hpad_trim : pTrim padded = p := by
    rw [← htr, pTrim_eq_iff_coeff]
    intro i
    rw [pCoeff_append]
    by_cases hi : i < p.length
    · rw [ite_true' (i < p.length) hi]
    · rw [ite_false' (i < p.length) hi, pCoeff_replicate_zero,
      pCoeff_ge_length p i (Nat.le_of_not_lt hi)]
  have hnat : natToPoly d (polyToNat p) = padded := by
    rw [← hpad_val, ← hpad_len]
    exact natToPoly_polyToNat padded hpad_bound
  rw [hnat]
  exact hpad_trim

private theorem polyListProd_map_mul (d : Nat) (g0 a : List Nat) (hg : pTrim g0 ≠ [])
    (hd : (pTrim g0).length = d + 1) (l : List Nat) :
    pMod (polyListProd d (l.map (fun c => polyToNat (pMod (pMul a (natToPoly d c)) g0)))) g0 =
    pMod (pMul (pPow a l.length) (polyListProd d l)) g0 := by
  induction l with
  | nil =>
    simp only [List.map, List.length_nil, pPow_zero, pMul_one_left, polyListProd]
    have h1tr : pTrim [1] = [1] := by decide
    rw [← pMod_pTrim_self [1] g0, h1tr]
  | cons c cs ih =>
    simp only [List.map, List.length_cons, polyListProd, pPow_succ]
    have hsp := pDivMod_spec (pMul a (natToPoly d c)) g0 hg
    have hmod_trim : pTrim (pMod (pMul a (natToPoly d c)) g0) = pMod (pMul a (natToPoly d c)) g0 :=
      hsp.2.1
    have hmod_len : (pMod (pMul a (natToPoly d c)) g0).length ≤ d := by
      have hlt : (pDivMod (pMul a (natToPoly d c)) g0).2.length < (pTrim g0).length := hsp.2.2.1
      change (pMod (pMul a (natToPoly d c)) g0).length < (pTrim g0).length at hlt
      omega
    have hmod_lt : ∀ x ∈ pMod (pMul a (natToPoly d c)) g0, x < pGl :=
      fun x hx => pTrim_lt _ x (by rw [hmod_trim]; exact hx)
    have hnat : pTrim (natToPoly d (polyToNat (pMod (pMul a (natToPoly d c)) g0))) =
        pMod (pMul a (natToPoly d c)) g0 :=
      natToPoly_polyToNat_pTrim d _ hmod_trim hmod_len hmod_lt
    have hhead : pMod (natToPoly d (polyToNat (pMod (pMul a (natToPoly d c)) g0))) g0 =
        pMod (pMul a (natToPoly d c)) g0 := by
      rw [← pMod_pTrim_self _ g0, hnat, pMod_pMod _ g0 hg]
    rw [pMod_pMul_congr _ _ _ _ g0 hg hhead ih]
    rw [pMod_pMul_congr (pMul a (natToPoly d c)) (pMul a (natToPoly d c))
        (pMul (pPow a cs.length) (polyListProd d cs))
          (pMul (pPow a cs.length) (polyListProd d cs)) g0 hg rfl rfl]
    have hassoc : pMul (pMul a (natToPoly d c)) (pMul (pPow a cs.length) (polyListProd d cs)) =
        pMul (pMul a (pPow a cs.length)) (pMul (natToPoly d c) (polyListProd d cs)) := by
      rw [pMul_assoc a (natToPoly d c), ← pMul_assoc (natToPoly d c) (pPow a cs.length),
          pMul_comm (natToPoly d c) (pPow a cs.length),
            pMul_assoc (pPow a cs.length) (natToPoly d c),
          ← pMul_assoc a (pPow a cs.length)]
    rw [hassoc]

private theorem polyListProd_codes_not_dvd (d : Nat) (g0 : List Nat) (hirr : IsIrreducibleOverGl g0)
    (hd : (pTrim g0).length = d + 1) (l : List Nat)
    (hl : ∀ c ∈ l, 0 < c ∧ c < pGl ^ d) :
    ¬pDvd g0 (polyListProd d l) := by
  induction l with
  | nil =>
    intro hdiv
    have hle := pDvd_one_length_le_one g0 hdiv
    have := hirr.1
    omega
  | cons c cs ih =>
    intro hdiv
    simp only [polyListProd] at hdiv
    rcases irred_dvd_mul g0 (natToPoly d c) (polyListProd d cs) hirr hdiv with hc_dvd | hcs_dvd
    · have hmem := hl c (List.Mem.head cs)
      by_cases htr : pTrim (natToPoly d c) = []
      · have h0 := polyToNat_pTrim (natToPoly d c) (natToPoly_lt d c)
        rw [htr, polyToNat, polyToNat_natToPoly d c hmem.2] at h0
        omega
      · rcases (pDvd_iff_mul_eq g0 (natToPoly d c)).mp hc_dvd with ⟨q, hq⟩
        have hg_ne : pTrim g0 ≠ [] := by
          have := hirr.1; intro hz; rw [hz] at this; exact absurd this (by decide)
        have hq_ne : pTrim q ≠ [] := by
          intro hz
          rw [← pMul_pTrim_right g0 q, hz, pMul_zero_right] at hq
          exact htr hq.symm
        have hlen := (pMul_nonzero_length q g0 hq_ne hg_ne).2
        rw [pMul_comm q g0, ← pTrim_pMul g0 q, ← pMul_pTrim_right g0 q, pMul_pTrim_right g0 q,
            hq, pTrim_pTrim] at hlen
        have hle1 : (pTrim (natToPoly d c)).length ≤ d := by
          have := pTrim_length_le (natToPoly d c)
          rw [natToPoly_length_eq] at this; exact this
        have hq_pos : 0 < (pTrim q).length := length_pos_ne_nil (pTrim q) hq_ne
        omega
    · exact ih (fun x hx => hl x (List.Mem.tail c hx)) hcs_dvd

theorem poly_fermat_little (g0 : List Nat) (hirr : IsIrreducibleOverGl g0) :
    pDvd g0 (pSub (pPow [0, 1] (pGl ^ ((pTrim g0).length - 1))) [0, 1]) := by
  have hg_ne : pTrim g0 ≠ [] := by
    have := hirr.1; intro hz; rw [hz] at this; exact absurd this (by decide)
  let d := (pTrim g0).length - 1
  have hd_pos : 1 ≤ d := by have := hirr.1; dsimp only [d]; omega
  have hd_eq : (pTrim g0).length = d + 1 := by dsimp only [d]; omega
  by_cases ha_mod : pMod [0, 1] g0 = []
  · have hpow_mod : pMod (pPow [0, 1] (pGl ^ d)) g0 = [] := by
      have hpow_pos : 0 < pGl ^ d := Nat.pow_pos pGl_pos
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpow_pos)
      rw [hk, pPow_succ, pMod_pMul_congr [0, 1] (pMod [0, 1] g0) _ _ g0 hg_ne
          (pMod_pMod [0, 1] g0 hg_ne).symm rfl, ha_mod, pMul_zero_left, pMod_zero]
    rw [pDvd_sub_iff_pMod_eq _ _ g0 hg_ne, hpow_mod, ha_mod]
  · have hx_dvd : ¬pDvd g0 [0, 1] := fun h => ha_mod ((pDvd_iff_pMod_eq_nil g0 [0, 1] hg_ne).mp h)
    let M := pGl ^ d - 1
    have hpow_pos : 0 < pGl ^ d := Nat.pow_pos pGl_pos
    have hM_eq : M + 1 = pGl ^ d := Nat.sub_add_cancel hpow_pos
    let codes := (List.range M).map (· + 1)
    have hcodes_nd : codes.Nodup :=
      nodup_map_on_cf (fun x _ y _ hxy => by omega) (nodup_range_cf' M)
    have hcodes_mem : ∀ c, c ∈ codes ↔ 0 < c ∧ c < pGl ^ d := by
      intro c
      simp only [codes, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨Nat.succ_pos k, by rw [← hM_eq]; exact Nat.succ_lt_succ hk⟩
      · intro ⟨hc0, hclt⟩
        refine ⟨c - 1, ?_, Nat.sub_add_cancel hc0⟩
        rw [← hM_eq] at hclt
        exact Nat.lt_of_succ_lt_succ (show (c - 1) + 1 < M +
          1 by rw [Nat.sub_add_cancel hc0]; exact hclt)
    have hcodes_len : codes.length = M := by simp [codes]
    let f : Nat → Nat := fun c => polyToNat (pMod (pMul [0, 1] (natToPoly d c)) g0)
    let V := codes.map f
    have hf_range : ∀ c ∈ codes, f c ∈ codes := by
      intro c hc
      have hcm := (hcodes_mem c).mp hc
      let rem := pMod (pMul [0, 1] (natToPoly d c)) g0
      have hsp := pDivMod_spec (pMul [0, 1] (natToPoly d c)) g0 hg_ne
      have hrem_trim : pTrim rem = rem := hsp.2.1
      have hrem_len : rem.length ≤ d := by
        have hlt : (pDivMod (pMul [0, 1] (natToPoly d c)) g0).2.length < (pTrim g0).length :=
          hsp.2.2.1
        change rem.length < (pTrim g0).length at hlt
        omega
      have hrem_lt : ∀ x ∈ rem, x < pGl := fun x hx => pTrim_lt _ x (by rw [hrem_trim]; exact hx)
      have hrem_ne : rem ≠ [] := by
        intro hnil
        have hdvd := (pDvd_iff_pMod_eq_nil g0 (pMul [0, 1] (natToPoly d c)) hg_ne).mpr hnil
        rcases irred_dvd_mul g0 [0, 1] (natToPoly d c) hirr hdvd with h1 | h2
        · exact hx_dvd h1
        · have hdc : ¬pDvd g0 (natToPoly d c) := by
            intro hc_dvd
            have hlt1 : (pTrim (natToPoly d c)).length ≤ d := by
              have := pTrim_length_le (natToPoly d c); rw [natToPoly_length_eq] at this; exact this
            have hnt : pTrim (natToPoly d c) ≠ [] := by
              intro hz
              have h0 := polyToNat_pTrim (natToPoly d c) (natToPoly_lt d c)
              rw [hz, polyToNat, polyToNat_natToPoly d c hcm.2] at h0; omega
            rcases (pDvd_iff_mul_eq g0 (natToPoly d c)).mp hc_dvd with ⟨q, hq⟩
            have hq_ne : pTrim q ≠ [] := by
              intro hz; rw [← pMul_pTrim_right g0 q, hz, pMul_zero_right] at hq
              exact hnt hq.symm
            have hlen := (pMul_nonzero_length q g0 hq_ne hg_ne).2
            rw [pMul_comm q g0, ← pTrim_pMul g0 q, hq, pTrim_pTrim] at hlen
            have hq_pos : 0 < (pTrim q).length := length_pos_ne_nil _ hq_ne
            omega
          exact hdc h2
      have hpos : 0 < f c := polyToNat_pos_of_trimmed_ne_nil rem hrem_trim hrem_ne hrem_lt
      have hlt : f c < pGl ^ d := polyToNat_lt_of_len_le rem d hrem_len hrem_lt
      exact (hcodes_mem (f c)).mpr ⟨hpos, hlt⟩
    have hf_inj : ∀ c1 ∈ codes, ∀ c2 ∈ codes, f c1 = f c2 → c1 = c2 := by
      intro c1 hc1 c2 hc2 hfeq
      have hcm1 := (hcodes_mem c1).mp hc1
      have hcm2 := (hcodes_mem c2).mp hc2
      let r1 := pMod (pMul [0, 1] (natToPoly d c1)) g0
      let r2 := pMod (pMul [0, 1] (natToPoly d c2)) g0
      have hsp1 := pDivMod_spec (pMul [0, 1] (natToPoly d c1)) g0 hg_ne
      have hsp2 := pDivMod_spec (pMul [0, 1] (natToPoly d c2)) g0 hg_ne
      have hr1_len : r1.length ≤ d := by
        have hlt : (pDivMod (pMul [0, 1] (natToPoly d c1)) g0).2.length < (pTrim g0).length :=
          hsp1.2.2.1
        change r1.length < (pTrim g0).length at hlt
        omega
      have hr2_len : r2.length ≤ d := by
        have hlt : (pDivMod (pMul [0, 1] (natToPoly d c2)) g0).2.length < (pTrim g0).length :=
          hsp2.2.2.1
        change r2.length < (pTrim g0).length at hlt
        omega
      have hr1_lt : ∀ x ∈ r1, x < pGl := fun x hx => pTrim_lt _ x (by rw [hsp1.2.1]; exact hx)
      have hr2_lt : ∀ x ∈ r2, x < pGl := fun x hx => pTrim_lt _ x (by rw [hsp2.2.1]; exact hx)
      have hre : r1 = r2 := by
        have h1 := natToPoly_polyToNat_pTrim d r1 hsp1.2.1 hr1_len hr1_lt
        have h2 := natToPoly_polyToNat_pTrim d r2 hsp2.2.1 hr2_len hr2_lt
        rw [← h1, ← h2]
        change pTrim (natToPoly d (f c1)) = pTrim (natToPoly d (f c2))
        rw [hfeq]
      have hdvd_diff : pDvd g0 (pMul [0, 1] (pSub (natToPoly d c1) (natToPoly d c2))) := by
        rw [pMul_pSub_right]
        exact (pDvd_sub_iff_pMod_eq _ _ g0 hg_ne).mpr hre
      rcases irred_dvd_mul g0 [0,
        1] (pSub (natToPoly d c1) (natToPoly d c2)) hirr hdvd_diff with h1 | h2
      · exact absurd h1 hx_dvd
      · by_cases hnil : pTrim (pSub (natToPoly d c1) (natToPoly d c2)) = []
        · have htr_sub : pSub (natToPoly d c1) (natToPoly d c2) = [] := by
            rw [← pTrim_pSub]; exact hnil
          have heq_p : pTrim (natToPoly d c1) = pTrim (natToPoly d c2) := by
            have h0 := congrArg (fun z => pAdd z (natToPoly d c2)) htr_sub
            rw [pSub_eq_add_neg, pAdd_assoc, pAdd_neg_left, pAdd_zero_right, pAdd_zero_left] at h0
            exact h0
          have hc1_eq : polyToNat (pTrim (natToPoly d c1)) = c1 := by
            rw [polyToNat_pTrim _ (natToPoly_lt d c1), polyToNat_natToPoly d c1 hcm1.2]
          have hc2_eq : polyToNat (pTrim (natToPoly d c2)) = c2 := by
            rw [polyToNat_pTrim _ (natToPoly_lt d c2), polyToNat_natToPoly d c2 hcm2.2]
          rw [← hc1_eq, ← hc2_eq, heq_p]
        · exfalso
          rcases (pDvd_iff_mul_eq g0 (pSub (natToPoly d c1) (natToPoly d c2))).mp h2 with ⟨q, hq⟩
          have hq_ne : pTrim q ≠ [] := by
            intro hz; rw [← pMul_pTrim_right g0 q, hz, pMul_zero_right] at hq
            exact hnil hq.symm
          have hlen := (pMul_nonzero_length q g0 hq_ne hg_ne).2
          rw [pMul_comm q g0, ← pTrim_pMul g0 q, hq, pTrim_pTrim] at hlen
          have hsub_len : (pTrim (pSub (natToPoly d c1) (natToPoly d c2))).length ≤ d := by
            have hz : ∀ k, d ≤ k → pCoeff (pSub (natToPoly d c1) (natToPoly d c2)) k % pGl = 0 := by
              intro k hk
              rw [pCoeff_pSub, pCoeff_ge_length _ k (by rw [natToPoly_length_eq]; exact hk),
                  pCoeff_ge_length _ k (by rw [natToPoly_length_eq]; exact hk)]
              decide
            exact pTrim_length_le_of_coeff_zero _ d hz
          have hq_pos : 0 < (pTrim q).length := length_pos_ne_nil _ hq_ne
          omega
    have hV_nd : V.Nodup := nodup_map_on_cf hf_inj hcodes_nd
    have hV_sub : ∀ x, x ∈ V → x ∈ codes := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      exact hf_range c hc
    have hV_len : V.length = codes.length := by simp [V]
    have hperm_prod :=
      polyListProd_eq_of_nodup_subset_len d g0 hg_ne V codes hV_nd hcodes_nd hV_sub hV_len
    have hmap_prod := polyListProd_map_mul d g0 [0, 1] hg_ne hd_eq codes
    rw [hperm_prod, hcodes_len] at hmap_prod
    have hmul_one : pMod (pMul (pSub (pPow [0, 1] M) [1]) (polyListProd d codes)) g0 = [] := by
      have h1 : pMod (pMul (pPow [0, 1] M) (polyListProd d codes)) g0 =
          pMod (pMul [1] (polyListProd d codes)) g0 := by
        rw [← hmap_prod, pMul_one_left, pMod_pTrim_self]
      rw [pMul_pSub_left]
      exact (pDvd_pMod_zero _ g0 hg_ne).mp ((pDvd_sub_iff_pMod_eq _ _ g0 hg_ne).mpr h1)
    have hdvd_prod := (pDvd_iff_pMod_eq_nil g0 _ hg_ne).mpr hmul_one
    have hnot_prod : ¬pDvd g0 (polyListProd d codes) :=
      polyListProd_codes_not_dvd d g0 hirr hd_eq codes (fun c hc => (hcodes_mem c).mp hc)
    rcases irred_dvd_mul g0 (pSub (pPow [0,
      1] M) [1]) (polyListProd d codes) hirr hdvd_prod with hpow | hcontr
    · have hmulx := pDvd_mul_left [0, 1] hpow
      rw [pMul_pSub_right, pMul_one_right] at hmulx
      have heqp : pMul [0, 1] (pPow [0, 1] M) = pPow [0, 1] (pGl ^ d) := by
        rw [← hM_eq, Nat.add_comm M 1, ← pPow_succ, Nat.add_comm 1 M]
      rw [heqp] at hmulx
      have hsubt : pSub (pPow [0, 1] (pGl ^ d)) (pTrim [0, 1]) =
          pSub (pPow [0, 1] (pGl ^ d)) [0, 1] := pSub_pTrim_right _ _
      rw [hsubt] at hmulx
      exact hmulx
    · exact absurd hcontr hnot_prod

/-! ## Characteristic-`pGl` Frobenius Endomorphism (`(a + b)^pGl = a^pGl + b^pGl`) -/

/-- Binomial coefficient `C(n, k)`. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

theorem natChoose_zero_right (n : Nat) : natChoose n 0 = 1 := by
  cases n <;> rfl

theorem natChoose_self (n : Nat) : natChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hgt : ∀ m r, m < r → natChoose m r = 0 := by
      intro m
      induction m with
      | zero => intro r hr; cases r with | zero => omega | succ _ => rfl
      | succ m' ihm =>
        intro r hr
        cases r with
        | zero => omega
        | succ r' =>
          simp only [natChoose, ihm r' (by omega), ihm (r' + 1) (by omega), Nat.add_zero]
    simp only [natChoose, ih, hgt k (k + 1) (Nat.lt_succ_self k), Nat.add_zero]

private theorem natChoose_gt {m r : Nat} (h : m < r) : natChoose m r = 0 := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ _ => rfl
  | succ m' ihm =>
    cases r with
    | zero => omega
    | succ r' =>
      simp only [natChoose, ihm (by omega : m' < r'), ihm (by omega : m' < r' + 1), Nat.add_zero]

private theorem natChoose_succ_mul (n k : Nat) :
    (k + 1) * natChoose n (k + 1) = (n - k) * natChoose n k := by
  induction n generalizing k with
  | zero =>
    have hc : natChoose 0 (k + 1) = 0 := rfl
    rw [hc, Nat.mul_zero, Nat.zero_sub, Nat.zero_mul]
  | succ n' ih =>
    by_cases hk : k ≤ n'
    · have lhs_eq : (k + 1) * natChoose (n' + 1) (k + 1) = (n' + 1) * natChoose n' k := by
        simp only [natChoose, Nat.mul_add, ih k]
        have hsum : (k + 1) + (n' - k) = n' + 1 := by omega
        rw [← Nat.add_mul, hsum]
      rw [lhs_eq]
      cases k with
      | zero => simp only [Nat.sub_zero, natChoose_zero_right]
      | succ k' =>
        simp only [natChoose, Nat.mul_add]
        have hsub : n' + 1 - (k' + 1) = n' - k' := by omega
        rw [hsub, ← ih k']
        rw [← Nat.add_mul, show (k' + 1) + (n' - k') = n' + 1 by omega]
    · have hk_lt : n' < k := by omega
      have hsub : n' + 1 - k = 0 := by omega
      have h1 : natChoose (n' + 1) (k + 1) = 0 := natChoose_gt (by omega)
      rw [h1, hsub, Nat.mul_zero, Nat.zero_mul]

private theorem natChoose_mul_succ (n k : Nat) :
    (k + 1) * natChoose (n + 1) (k + 1) = (n + 1) * natChoose n k := by
  simp only [natChoose, Nat.mul_add, natChoose_succ_mul]
  by_cases hk : k ≤ n
  · have hsum : (k + 1) + (n - k) = n + 1 := by omega
    rw [← Nat.add_mul, hsum]
  · have h0 : natChoose n k = 0 := natChoose_gt (by omega)
    rw [h0, Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.mul_zero]

private theorem pGl_dvd_natChoose (k : Nat) (hk0 : 0 < k) (hkp : k < pGl) :
    natChoose pGl k % pGl = 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
  have hp1 : pGl = (pGl - 1) + 1 := by have := pGl_pos; omega
  have hmul : (k' + 1) * natChoose pGl (k' + 1) = pGl * natChoose (pGl - 1) k' := by
    conv => lhs; rw [hp1]
    rw [natChoose_mul_succ, ← hp1]
  have hdvd_prod : pGl ∣ (k' + 1) * natChoose pGl (k' + 1) :=
    ⟨natChoose (pGl - 1) k', hmul⟩
  have hcop : Nat.gcd (k' + 1) pGl = 1 := by
    rcases pGl_isPrime.2 (Nat.gcd (k' + 1) pGl) (Nat.gcd_dvd_right _ _) with h1 | hp
    · exact h1
    · exfalso
      have hle : Nat.gcd (k' + 1) pGl ≤ k' + 1 :=
        Nat.le_of_dvd (Nat.succ_pos _) (Nat.gcd_dvd_left _ _)
      omega
  exact Nat.mod_eq_zero_of_dvd (dvd_of_gcd_one_mul hcop hdvd_prod)

private def polySum (f : Nat → List Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => pAdd (polySum f k) (f k)

private theorem pTrim_polySum (f : Nat → List Nat) (n : Nat) (hn : 1 ≤ n) :
    pTrim (polySum f n) = polySum f n := by
  cases n with
  | zero => omega
  | succ k => exact pTrim_pAdd _ _

private theorem polySum_congr (f g : Nat → List Nat) (n : Nat)
    (h : ∀ k, k < n → pTrim (f k) = pTrim (g k)) :
    pTrim (polySum f n) = pTrim (polySum g n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [polySum]
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 := h k (Nat.lt_succ_self k)
    rw [pTrim_pAdd, pTrim_pAdd, ← pAdd_pTrim_left (polySum f k), ← pAdd_pTrim_left (polySum g k),
        ← pAdd_pTrim_right _ (f k), ← pAdd_pTrim_right _ (g k), h1, h2]

private theorem polySum_add (f g : Nat → List Nat) (n : Nat) :
    pAdd (polySum f n) (polySum g n) = pTrim (polySum (fun k => pAdd (f k) (g k)) n) := by
  induction n with
  | zero => simp [polySum, pAdd_zero_left, pTrim_nil_eq]
  | succ k ih =>
    simp only [polySum]
    rw [pTrim_pAdd]
    rw [pAdd_assoc (polySum f k), ← pAdd_assoc (f k) (polySum g k), pAdd_comm (f k) (polySum g k),
        pAdd_assoc (polySum g k) (f k), ← pAdd_assoc (polySum f k), ih, pAdd_pTrim_left]

private theorem polySum_mul_left (c : List Nat) (f : Nat → List Nat) (n : Nat) :
    pMul c (polySum f n) = pTrim (polySum (fun k => pMul c (f k)) n) := by
  induction n with
  | zero => simp [polySum, pMul_zero_right, pTrim_nil_eq]
  | succ k ih =>
    simp only [polySum]
    rw [pTrim_pAdd, pMul_add_right, ih, pAdd_pTrim_left]

private theorem polySum_succ_shift (f : Nat → List Nat) (n : Nat) :
    pTrim (polySum f (n + 1)) = pAdd (f 0) (polySum (fun k => f (k + 1)) n) := by
  induction n with
  | zero =>
    simp only [polySum, pAdd_zero_left, pAdd_zero_right, pTrim_pTrim]
  | succ k ih =>
    have h1 : polySum f (k + 2) = pAdd (polySum f (k + 1)) (f (k + 1)) := rfl
    have h2 : polySum (fun j => f (j + 1)) (k + 1) =
        pAdd (polySum (fun j => f (j + 1)) k) (f (k + 1)) := rfl
    rw [h1, pTrim_pAdd, ← pAdd_pTrim_left (polySum f (k + 1)), ih, h2, pAdd_assoc]

private def binomTerm (a b : List Nat) (n k : Nat) : List Nat :=
  pScale (natChoose n k) (pMul (pPow a k) (pPow b (n - k)))

private theorem pPow_add_binom (a b : List Nat) (n : Nat) :
    pPow (pAdd a b) n = pTrim (polySum (binomTerm a b n) (n + 1)) := by
  induction n with
  | zero =>
    simp only [pPow_zero, polySum, binomTerm, natChoose_zero_right, Nat.sub_zero,
        pPow_zero, pMul_one_left, pScale_one, pAdd_zero_left]
    decide
  | succ n' ih =>
    rw [pPow_succ, ih, pMul_pTrim_right, pMul_add_left, polySum_mul_left, polySum_mul_left,
        pAdd_pTrim_left, pAdd_pTrim_right]
    have hterm_a : ∀ k, k ≤ n' →
        pTrim (pMul a (binomTerm a b n' k)) =
        pTrim (pScale (natChoose n' k) (pMul (pPow a (k + 1)) (pPow b (n' - k)))) := by
      intro k _
      unfold binomTerm
      rw [pMul_comm a (pScale _ _), pScale_pMul_left, pMul_comm (pMul _ _) a,
          ← pMul_assoc a (pPow a k), ← pPow_succ, pTrim_pScale]
    have hterm_b : ∀ k, k ≤ n' →
        pTrim (pMul b (binomTerm a b n' k)) =
        pTrim (pScale (natChoose n' k) (pMul (pPow a k) (pPow b (n' + 1 - k)))) := by
      intro k hk
      unfold binomTerm
      rw [pMul_comm b (pScale _ _), pScale_pMul_left, pMul_assoc (pPow a k) (pPow b (n' - k)) b,
          pMul_comm (pPow b (n' - k)) b, ← pPow_succ,
          show n' - k + 1 = n' + 1 - k by omega, pTrim_pScale]
    have ha_sum := polySum_congr (fun k => pMul a (binomTerm a b n' k))
        (fun k => pScale (natChoose n' k) (pMul (pPow a (k + 1)) (pPow b (n' - k)))) (n' + 1)
        (fun k hk => hterm_a k (Nat.lt_succ_iff.mp hk))
    have hb_sum := polySum_congr (fun k => pMul b (binomTerm a b n' k))
        (fun k => pScale (natChoose n' k) (pMul (pPow a k) (pPow b (n' + 1 - k)))) (n' + 1)
        (fun k hk => hterm_b k (Nat.lt_succ_iff.mp hk))
    rw [← pAdd_pTrim_left, ← pAdd_pTrim_right, ha_sum, hb_sum, pAdd_pTrim_left, pAdd_pTrim_right]
    have hsplit_a : pAdd (polySum (fun k => pScale (natChoose n' k) (pMul (pPow a (k +
      1)) (pPow b (n' - k)))) n')
        (pPow a (n' + 1)) =
        polySum (fun k => pScale (natChoose n' k) (pMul (pPow a (k + 1)) (pPow b (n' - k)))) (n' +
          1) := by
      simp only [polySum]
      have hlast : pScale (natChoose n' n') (pMul (pPow a (n' + 1)) (pPow b (n' - n'))) =
        pPow a (n' + 1) := by
        rw [natChoose_self, Nat.sub_self, pPow_zero, pMul_one_right, pScale_one, pTrim_pTrim,
          pTrim_pPow]
      rw [hlast]
    have hsplit_b : polySum (fun k => pScale (natChoose n' k) (pMul (pPow a k) (pPow b (n' +
      1 - k)))) (n' + 1) =
        pAdd (pPow b (n' + 1))
          (polySum (fun j => pScale (natChoose n' (j + 1)) (pMul (pPow a (j +
            1)) (pPow b (n' - j)))) n') := by
      rw [← pTrim_polySum _ (n' + 1) (Nat.succ_pos n'), polySum_succ_shift]
      have h0 : pScale (natChoose n' 0) (pMul (pPow a 0) (pPow b (n' + 1 - 0))) =
        pPow b (n' + 1) := by
        rw [natChoose_zero_right, Nat.sub_zero, pPow_zero, pMul_one_left, pTrim_pPow, pScale_one,
          pTrim_pPow]
      rw [h0]
      have hcon := polySum_congr
          (fun j => pScale (natChoose n' (j + 1)) (pMul (pPow a (j + 1)) (pPow b (n' + 1 - (j +
            1)))))
          (fun j => pScale (natChoose n' (j + 1)) (pMul (pPow a (j + 1)) (pPow b (n' - j)))) n'
          (fun j _ => by simp only [Nat.succ_sub_succ_eq_sub])
      rw [← pAdd_pTrim_right, hcon, pAdd_pTrim_right]
    rw [← hsplit_a, hsplit_b]
    rw [pAdd_comm (pPow b (n' + 1)),
        ← pAdd_assoc _ (polySum (fun j => pScale (natChoose n' (j + 1)) (pMul (pPow a (j +
          1)) (pPow b (n' - j)))) n') (pPow b (n' + 1)),
        pAdd_assoc _ (pPow a (n' + 1)), pAdd_comm (pPow a (n' + 1)),
        ← pAdd_assoc _ _ (pPow a (n' + 1)), polySum_add,
        pAdd_comm (pAdd _ (pPow a (n' + 1))) (pPow b (n' + 1)),
        ← pAdd_assoc (pPow b (n' + 1)) _ (pPow a (n' + 1)), pAdd_pTrim_right]
    have hmid : pTrim (polySum (fun k => pAdd
          (pScale (natChoose n' k) (pMul (pPow a (k + 1)) (pPow b (n' - k))))
          (pScale (natChoose n' (k + 1)) (pMul (pPow a (k + 1)) (pPow b (n' - k))))) n') =
        pTrim (polySum (fun j => binomTerm a b (n' + 1) (j + 1)) n') := by
      refine polySum_congr _ _ n' (fun k _ => ?_)
      unfold binomTerm
      rw [show (n' + 1) - (k + 1) = n' - k by omega]
      have hadd_sc : pAdd (pScale (natChoose n' k) (pMul (pPow a (k + 1)) (pPow b (n' - k))))
          (pScale (natChoose n' (k + 1)) (pMul (pPow a (k + 1)) (pPow b (n' - k)))) =
          pScale (natChoose (n' + 1) (k + 1)) (pMul (pPow a (k + 1)) (pPow b (n' - k))) := by
        rw [← pTrim_pAdd, ← pTrim_pScale (natChoose (n' + 1) (k + 1)), pTrim_eq_iff_coeff]
        intro i
        rw [pCoeff_pAdd_mod, pCoeff_pScale_mod, pCoeff_pScale, pCoeff_pScale, natChoose]
        rw [mod_add_left, mod_add_right, Nat.add_mul]
      rw [hadd_sc]
    have hfin : polySum (binomTerm a b (n' + 1)) (n' + 2) =
        pAdd (polySum (binomTerm a b (n' + 1)) (n' + 1)) (pPow a (n' + 1)) := by
      simp only [polySum]
      have hl : binomTerm a b (n' + 1) (n' + 1) = pPow a (n' + 1) := by
        unfold binomTerm; rw [natChoose_self, Nat.sub_self, pPow_zero, pMul_one_right, pScale_one,
          pTrim_pTrim, pTrim_pPow]
      rw [hl]
    have hfin2 : pTrim (polySum (binomTerm a b (n' + 1)) (n' + 1)) =
        pAdd (pPow b (n' + 1)) (polySum (fun j => binomTerm a b (n' + 1) (j + 1)) n') := by
      rw [polySum_succ_shift]
      have hb0 : binomTerm a b (n' + 1) 0 = pPow b (n' + 1) := by
        unfold binomTerm; rw [natChoose_zero_right, Nat.sub_zero, pPow_zero, pMul_one_left,
          pTrim_pPow, pScale_one, pTrim_pPow]
      rw [hb0]
    rw [← pAdd_pTrim_right (pPow b (n' + 1)), hmid, pAdd_pTrim_right, ← hfin2,
        pAdd_pTrim_left]
    rw [← hfin]
    exact (pTrim_polySum _ (n' + 2) (Nat.succ_pos _)).symm

theorem pAdd_pow_pGl (a b : List Nat) :
    pPow (pAdd a b) pGl = pTrim (pAdd (pPow a pGl) (pPow b pGl)) := by
  rw [pPow_add_binom]
  have hsum : polySum (binomTerm a b pGl) (pGl + 1) =
      pAdd (polySum (binomTerm a b pGl) pGl) (pPow a pGl) := by
    simp only [polySum]
    have hl : binomTerm a b pGl pGl = pPow a pGl := by
      unfold binomTerm; rw [natChoose_self, Nat.sub_self, pPow_zero, pMul_one_right, pScale_one,
        pTrim_pTrim, pTrim_pPow]
    rw [hl]
  have hrest : pTrim (polySum (binomTerm a b pGl) pGl) = pPow b pGl := by
    have hp_pos : 1 ≤ pGl := pGl_pos
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp_pos)
    conv => lhs; rw [hm, polySum_succ_shift]
    have hb0 : binomTerm a b pGl 0 = pPow b pGl := by
      unfold binomTerm
      rw [natChoose_zero_right, Nat.sub_zero, pPow_zero, pMul_one_left, pTrim_pPow,
        pScale_one, pTrim_pPow]
    rw [← hm, hb0]
    have hzeros : pTrim (polySum (fun k => binomTerm a b pGl (k + 1)) m) = [] := by
      have hz := polySum_congr (fun k => binomTerm a b pGl (k + 1)) (fun _ => ([] : List Nat)) m
        (fun k hk => by
          unfold binomTerm
          have hdvd := pGl_dvd_natChoose (k + 1) (Nat.succ_pos k) (by omega)
          rw [← pTrim_nil_eq, pTrim_eq_iff_coeff]
          intro i; rw [pCoeff_pScale_mod, ← mod_mul_left, hdvd, Nat.zero_mul]; rfl)
      rw [hz]
      clear hz hm
      induction m with
      | zero => rfl
      | succ m' ihm =>
        simp only [polySum]
        rw [pTrim_pAdd, ← pAdd_pTrim_left, ihm]; rfl
    rw [← pAdd_pTrim_right (pPow b pGl), hzeros, pAdd_zero_right, pTrim_pPow]
  rw [hsum, pTrim_pAdd, ← pAdd_pTrim_left, hrest, pAdd_comm, pTrim_pAdd]

private theorem gl_pow_pGl_eq (c : Nat) : glPow c pGl = c % pGl := by
  by_cases hc : c % pGl = 0
  · rw [glPow_eq_natPow_mod]
    have hp_pos : 0 < pGl := pGl_pos
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp_pos)
    rw [show c ^ pGl =
      c ^ (k + 1) by rw [hk], Nat.pow_succ, Nat.mul_mod, hc, Nat.mul_zero, Nat.zero_mod]
  · have hp_pos : 1 ≤ pGl := pGl_pos
    have h1 : pGl = (pGl - 1) + 1 := by omega
    conv => lhs; arg 2; rw [h1]
    rw [glPow_add, gl_fermat_little c hc, glMul_one_left, glPow_eq_natPow_mod, Nat.pow_one]
    unfold glNorm
    rw [Nat.mod_mod]

private theorem pPow_singleton_pGl (c : Nat) : pPow [c] pGl = pTrim [c] := by
  have hexp : ∀ n, pPow [c] n = pTrim [glPow c n] := by
    intro n
    induction n with
    | zero =>
      rw [pPow_zero, glPow_eq_natPow_mod, Nat.pow_zero, Nat.mod_eq_of_lt (by decide : 1 < pGl)]
      decide
    | succ k ih =>
      rw [pPow_succ, ih, pMul_pTrim_right, pMul_singleton_left]
      rw [← pTrim_pScale, pTrim_eq_iff_coeff]
      intro i
      cases i with
      | zero =>
        rw [pCoeff_pScale_mod]
        have hc0 : pCoeff [glPow c k] 0 = glPow c k := rfl
        have hc1 : pCoeff [glPow c (k + 1)] 0 = glPow c (k + 1) := rfl
        rw [hc0, hc1, glPow_eq_natPow_mod, glPow_eq_natPow_mod, Nat.pow_succ,
            Nat.mul_comm (c ^ k) c, mod_mul_right, Nat.mod_mod]
      | succ m =>
        rw [pCoeff_pScale_mod]
        have hz1 : pCoeff [glPow c k] (m + 1) = 0 := rfl
        have hz2 : pCoeff [glPow c (k + 1)] (m + 1) = 0 := rfl
        rw [hz1, hz2, Nat.mul_zero]
  rw [hexp pGl, gl_pow_pGl_eq c]
  rw [pTrim_eq_iff_coeff]
  intro i
  cases i with
  | zero =>
    have h1 : pCoeff [c % pGl] 0 = c % pGl := rfl
    have h2 : pCoeff [c] 0 = c := rfl
    rw [h1, h2, Nat.mod_mod]
  | succ m =>
    have hz1 : pCoeff [c % pGl] (m + 1) = 0 := rfl
    have hz2 : pCoeff [c] (m + 1) = 0 := rfl
    rw [hz1, hz2]

theorem pScale_pow_pGl (c : Nat) (a : List Nat) :
    pPow (pScale c a) pGl = pTrim (pScale c (pPow a pGl)) := by
  have h1 : pScale c a = pMul [c] a := (pMul_singleton_left c a).symm
  rw [h1, pPow_pMul, pMul_comm (pPow [c] pGl), pPow_singleton_pGl,
      pMul_pTrim_right, pMul_singleton_right, pTrim_pScale]

theorem pEvalPoly_nil (x : List Nat) : pEvalPoly [] x = [] := rfl

theorem pEvalPoly_pTrim_var (f x : List Nat) : pEvalPoly f (pTrim x) = pEvalPoly f x := by
  induction f with
  | nil => rfl
  | cons c cs ih => simp only [pEvalPoly, ih, pMul_pTrim_left]

theorem pEvalPoly_x (f : List Nat) : pEvalPoly f [0, 1] = pTrim f := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    simp only [pEvalPoly, ih, pMul_pTrim_right]
    have hshift : pMul [0, 1] cs = pTrim (0 :: cs) := by
      rw [← pTrim_pMul [0, 1] cs, pTrim_eq_iff_coeff]
      intro i
      cases i with
      | zero =>
        rw [pCoeff_pMul_zero_mod, Nat.zero_mul]; rfl
      | succ k =>
        rw [pCoeff_pMul_succ_mod, Nat.zero_mul, Nat.zero_add, pMul_singleton_left, pScale_one,
          pCoeff_pTrim, Nat.mod_mod]; rfl
    rw [hshift, pAdd_pTrim_right]
    rw [← pTrim_pAdd, pTrim_eq_iff_coeff]
    intro i
    cases i with
    | zero =>
      rw [pCoeff_pAdd_mod]
      change (c + 0) % pGl = c % pGl
      rw [Nat.add_zero]
    | succ k =>
      rw [pCoeff_pAdd_mod]
      change (pCoeff [c] (k + 1) + pCoeff cs k) % pGl = pCoeff cs k % pGl
      rw [show pCoeff [c] (k + 1) = 0 from rfl, Nat.zero_add]

theorem pEvalPoly_pPow_pGl (f x : List Nat) :
    pEvalPoly f (pPow x pGl) = pPow (pEvalPoly f x) pGl := by
  induction f with
  | nil =>
    simp only [pEvalPoly]
    have hp : 1 ≤ pGl := pGl_pos
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [hm, pPow_succ, pMul_zero_left]
  | cons c cs ih =>
    simp only [pEvalPoly, ih]
    rw [pAdd_pow_pGl, pPow_singleton_pGl, pPow_pMul, pAdd_pTrim_left, pTrim_pAdd]

theorem pEvalPoly_pPow_pGl_pow (f : List Nat) (e : Nat) :
    pEvalPoly f (pPow [0, 1] (pGl ^ e)) = pPow (pTrim f) (pGl ^ e) := by
  induction e with
  | zero =>
    simp only [Nat.pow_zero, pPow_one, pEvalPoly_pTrim_var, pEvalPoly_x]
    rw [pTrim_pTrim]
  | succ k ih =>
    rw [Nat.pow_succ, pPow_mul, pEvalPoly_pPow_pGl, ih, ← pPow_mul]

theorem pMod_pEvalPoly_congr (f x y g : List Nat) (hg : pTrim g ≠ [])
    (hxy : pMod x g = pMod y g) :
    pMod (pEvalPoly f x) g = pMod (pEvalPoly f y) g := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    simp only [pEvalPoly]
    exact pMod_pAdd_congr [c] [c] (pMul x (pEvalPoly cs x)) (pMul y (pEvalPoly cs y)) g hg rfl
      (pMod_pMul_congr x y (pEvalPoly cs x) (pEvalPoly cs y) g hg hxy ih)

/-! ## Euclidean Exponent Reduction for Frobenius -/

private theorem pMod_frob_step (g0 : List Nat) (hg : pTrim g0 ≠ []) (k m : Nat) (hkm : k ≤ m)
    (hk : pMod (pPow [0, 1] (pGl ^ k)) g0 = pMod [0, 1] g0)
    (hm : pMod (pPow [0, 1] (pGl ^ m)) g0 = pMod [0, 1] g0) :
    pMod (pPow [0, 1] (pGl ^ (m - k))) g0 = pMod [0, 1] g0 := by
  let h := pPow [0, 1] (pGl ^ (m - k))
  have heq_m : pGl ^ m = pGl ^ (m - k) * pGl ^ k := by
    rw [← Nat.pow_add, show m - k + k = m by omega]
  have heval1 : pEvalPoly h (pPow [0, 1] (pGl ^ k)) = pPow [0, 1] (pGl ^ m) := by
    dsimp only [h]
    rw [pEvalPoly_pPow_pGl_pow, pTrim_pPow, ← pPow_mul, ← heq_m]
  have heval2 : pMod (pEvalPoly h (pPow [0, 1] (pGl ^ k))) g0 = pMod h g0 := by
    rw [pMod_pEvalPoly_congr h (pPow [0, 1] (pGl ^ k)) [0, 1] g0 hg hk, pEvalPoly_x]
    unfold pMod pDivMod; rw [pTrim_pTrim]
  rw [← heval2, heval1, hm]

private theorem pMod_frob_mul (g0 : List Nat) (hg : pTrim g0 ≠ []) (k e : Nat) (hk : 1 ≤ k)
    (he : pMod (pPow [0, 1] (pGl ^ e)) g0 = pMod [0, 1] g0) :
    pMod (pPow [0, 1] (pGl ^ (k * e))) g0 = pMod [0, 1] g0 := by
  induction k with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero => rw [Nat.one_mul]; exact he
    | succ k'' =>
      have hk1 : 1 ≤ k'' + 1 := Nat.succ_pos _
      have ih' := ih hk1
      have hmul : pGl ^ ((k'' + 2) * e) = pGl ^ ((k'' + 1) * e) * pGl ^ e := by
        rw [← Nat.pow_add, ← Nat.succ_mul]
      have heval : pEvalPoly (pPow [0, 1] (pGl ^ ((k'' + 1) * e))) (pPow [0, 1] (pGl ^ e)) =
          pPow [0, 1] (pGl ^ ((k'' + 2) * e)) := by
        rw [pEvalPoly_pPow_pGl_pow, pTrim_pPow, ← pPow_mul, ← hmul]
      rw [← heval, pMod_pEvalPoly_congr _ (pPow [0, 1] (pGl ^ e)) [0, 1] g0 hg he, pEvalPoly_x]
      have hpt : pMod (pTrim (pPow [0, 1] (pGl ^ ((k'' + 1) * e)))) g0 =
          pMod (pPow [0, 1] (pGl ^ ((k'' + 1) * e))) g0 := by
        unfold pMod pDivMod; rw [pTrim_pTrim]
      rw [hpt, ih']

theorem pMod_frob_gcd (g0 : List Nat) (hg : pTrim g0 ≠ []) :
    ∀ s a b : Nat, a + b ≤ s → 1 ≤ a → 1 ≤ b →
      pMod (pPow [0, 1] (pGl ^ a)) g0 = pMod [0, 1] g0 →
      pMod (pPow [0, 1] (pGl ^ b)) g0 = pMod [0, 1] g0 →
      pMod (pPow [0, 1] (pGl ^ Nat.gcd a b)) g0 = pMod [0, 1] g0 := by
  intro s
  induction s with
  | zero => intro a b hs ha _; omega
  | succ s' ih =>
    intro a b hs ha hb hpa hpb
    by_cases heq : a = b
    · subst heq; rw [Nat.gcd_self]; exact hpa
    · by_cases hlt : a < b
      · have hba : 1 ≤ b - a := by omega
        have hstep := pMod_frob_step g0 hg a b (Nat.le_of_lt hlt) hpa hpb
        have hrec := ih a (b - a) (by omega) ha hba hpa hstep
        have hgcd : Nat.gcd a b = Nat.gcd a (b - a) := by
          rw [Nat.gcd_comm a b, ← Nat.gcd_sub_self_left (Nat.le_of_lt hlt), Nat.gcd_comm]
        rwa [hgcd]
      · have hlt2 : b < a := by omega
        have hab : 1 ≤ a - b := by omega
        have hstep := pMod_frob_step g0 hg b a (Nat.le_of_lt hlt2) hpb hpa
        have hrec := ih (a - b) b (by omega) hab hb hstep hpb
        have hgcd : Nat.gcd a b = Nat.gcd (a - b) b :=
          (Nat.gcd_sub_self_left (Nat.le_of_lt hlt2)).symm
        rwa [hgcd]

/-! ## Certificate-Verified Rabin Irreducibility Checker (`validRabinCert`) -/

/-- Polynomial product `a * b` reduced modulo `f`. -/
@[expose] def pMulMod (a b f : List Nat) : List Nat := pMod (pMul a b) f

/-- Horner polynomial evaluation `g(x)` reduced modulo `f`. -/
@[expose] def pEvalPolyMod (g x f : List Nat) : List Nat :=
  match g with
  | [] => []
  | c :: cs => pMod (pAdd [c] (pMul x (pEvalPolyMod cs x f))) f

theorem pEvalPolyMod_eq (g x f : List Nat) (hf : pTrim f ≠ []) :
    pEvalPolyMod g x f = pMod (pEvalPoly g x) f := by
  induction g with
  | nil => simp [pEvalPolyMod, pEvalPoly, pMod_zero]
  | cons c cs ih =>
    simp only [pEvalPolyMod, pEvalPoly, ih]
    exact pMod_pAdd_congr [c] [c] (pMul x (pMod (pEvalPoly cs x) f))
      (pMul x (pEvalPoly cs x)) f hf rfl
      (pMod_pMul_congr x x _ _ f hf rfl (pMod_pMod _ f hf))

/-- Validate a 64-entry repeated-squaring chain `x0^(2^k) mod f`. -/
@[expose] def validPolySqChain (f x0 : List Nat) : List (List Nat) → Bool
  | [] => false
  | c0 :: cs =>
    (c0 == pMod x0 f) &&
    (c0 :: cs).length == 64 &&
    go c0 cs
where
  /-- Stepwise squaring check `c == prev^2 mod f`. -/
  go (prev : List Nat) : List (List Nat) → Bool
    | [] => true
    | c :: rest => (c == pMulMod prev prev f) && go c rest

/-- Evaluate `X^e mod f` using a precomputed repeated-squaring chain. -/
@[expose] def evalPolySqChain (f : List Nat) (e : Nat) (chain : List (List Nat)) : List Nat :=
  go e chain (pMod [1] f)
where
  /-- Binary exponentiation accumulator over `chain`. -/
  go (e : Nat) : List (List Nat) → List Nat → List Nat
    | [], acc => acc
    | c :: cs, acc =>
      let acc' := if e % 2 == 1 then pMulMod acc c f else acc
      go (e / 2) cs acc'

private theorem validPolySqChain_go_spec (f : List Nat) (hf : pTrim f ≠ [])
    (k : Nat) (prev : List Nat) (hprev : prev = pMod (pPow [0, 1] (2 ^ k)) f)
    (cs : List (List Nat)) (hgo : validPolySqChain.go f prev cs = true) :
    ∀ i, i < cs.length → cs[i]! = pMod (pPow [0, 1] (2 ^ (k + i + 1))) f := by
  induction cs generalizing k prev with
  | nil => intro i hi; simp at hi
  | cons c rest ih =>
    simp only [validPolySqChain.go, Bool.and_eq_true, beq_iff_eq] at hgo
    intro i hi
    have hc : c = pMod (pPow [0, 1] (2 ^ (k + 1))) f := by
      rw [hgo.1]; unfold pMulMod; rw [hprev]
      rw [Nat.pow_succ, Nat.mul_two, pPow_add]
      exact (pMod_pMul_congr _ _ _ _ f hf (pMod_pMod _ f hf) (pMod_pMod _ f hf))
    cases i with
    | zero => exact hc
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      have hrec := ih (k + 1) c hc hgo.2 j hj
      rw [show k + 1 + j + 1 = k + (j + 1) + 1 by omega] at hrec
      exact hrec

private theorem evalPolySqChain_go_spec (f : List Nat) (hf : pTrim f ≠ []) :
    ∀ (cs : List (List Nat)) (k e : Nat) (acc : List Nat),
      e < 2 ^ cs.length →
      (∀ i, i < cs.length → cs[i]! = pMod (pPow [0, 1] (2 ^ (k + i))) f) →
      pMod (evalPolySqChain.go f e cs acc) f =
      pMod (pMul acc (pPow [0, 1] (e * 2 ^ k))) f := by
  intro cs
  induction cs with
  | nil =>
    intro k e acc he _
    simp only [List.length_nil, Nat.pow_zero] at he
    have he0 : e = 0 := by omega
    subst he0
    simp only [evalPolySqChain.go, Nat.zero_mul, pPow_zero, pMul_one_right]
    exact (pMod_pTrim_self acc f).symm
  | cons c cs ih =>
    intro k e acc he hcs
    simp only [List.length_cons, Nat.pow_succ'] at he
    have he_div : e / 2 < 2 ^ cs.length := div_lt_of_lt_mul_c he
    have hcs_tail : ∀ i, i < cs.length → cs[i]! = pMod (pPow [0, 1] (2 ^ ((k + 1) + i))) f := by
      intro i hi
      have h1 := hcs (i + 1) (Nat.succ_lt_succ hi)
      rw [show k + (i + 1) = k + 1 + i by omega] at h1
      exact h1
    have hc0 : c = pMod (pPow [0, 1] (2 ^ k)) f := hcs 0 (Nat.zero_lt_succ cs.length)
    simp only [evalPolySqChain.go]
    by_cases hodd : (e % 2 == 1) = true
    · simp only [hodd, ↓reduceIte]
      have hm1 : e % 2 = 1 := eq_of_beq hodd
      have ih_rec := ih (k + 1) (e / 2) (pMulMod acc c f) he_div hcs_tail
      rw [ih_rec]
      unfold pMulMod
      rw [hc0]
      rw [pMod_pMul_congr (pMod (pMul acc (pMod (pPow [0, 1] (2 ^ k)) f)) f)
            (pMul acc (pPow [0, 1] (2 ^ k))) _ _ f hf
            (by
              rw [pMod_pMod _ f hf]
              exact pMod_pMul_congr _ _ _ _ f hf rfl (pMod_pMod _ f hf))
            rfl]
      rw [pMul_assoc, ← pPow_add]
      have hexp : 2 ^ k + (e / 2) * 2 ^ (k + 1) = e * 2 ^ k := by
        rw [Nat.pow_succ', ← Nat.mul_assoc,
            show 2 ^ k + (e / 2) * 2 * 2 ^ k = (2 * (e / 2) + 1) * 2 ^ k by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 (e / 2), Nat.add_comm]]
        have hdm : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
        rw [hm1] at hdm; rw [hdm]
      rw [hexp]
    · have hne1 : e % 2 ≠ 1 := fun h1 => hodd (beq_iff_eq.mpr h1)
      have hodd' : (e % 2 == 1) = false := Bool.eq_false_iff.mpr hodd
      simp only [hodd', Bool.false_eq_true, ↓reduceIte]
      have hm0 : e % 2 = 0 := by have := Nat.mod_lt e (by decide : 0 < 2); omega
      have ih_rec := ih (k + 1) (e / 2) acc he_div hcs_tail
      rw [ih_rec]
      have hexp : (e / 2) * 2 ^ (k + 1) = e * 2 ^ k := by
        rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm (e / 2) 2]
        have hdm : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
        rw [hm0, Nat.add_zero] at hdm; rw [hdm]
      rw [hexp]

private theorem evalPolySqChain_go_mod (f : List Nat) (hf : pTrim f ≠ []) :
    ∀ (cs : List (List Nat)) (e : Nat) (acc : List Nat),
      pMod acc f = acc →
        pMod (evalPolySqChain.go f e cs acc) f = evalPolySqChain.go f e cs acc := by
  intro cs
  induction cs with
  | nil => intro e acc ha; exact ha
  | cons c cs ih =>
    intro e acc ha
    simp only [evalPolySqChain.go]
    by_cases hodd : (e % 2 == 1) = true
    · simp only [hodd, ↓reduceIte]
      exact ih (e / 2) (pMulMod acc c f) (pMod_pMod _ f hf)
    · have hodd' : (e % 2 == 1) = false := Bool.eq_false_iff.mpr hodd
      simp only [hodd', Bool.false_eq_true, ↓reduceIte]
      exact ih (e / 2) acc ha

theorem evalPolySqChain_spec (f : List Nat) (hf : pTrim f ≠ [])
    (chain : List (List Nat)) (hval : validPolySqChain f [0, 1] chain = true)
    (e : Nat) (he : e < 2 ^ 64) :
    evalPolySqChain f e chain = pMod (pPow [0, 1] e) f := by
  cases chain with
  | nil => simp [validPolySqChain] at hval
  | cons c0 cs =>
    simp only [validPolySqChain, Bool.and_eq_true, beq_iff_eq] at hval
    have hc0 : c0 = pMod (pPow [0, 1] (2 ^ 0)) f := by
      rw [Nat.pow_zero, pPow_one]
      have h1 : pMod (pTrim [0, 1]) f = pMod [0, 1] f := by unfold pMod pDivMod; rw [pTrim_pTrim]
      rw [h1]; exact hval.1.1
    have hall : ∀ i, i < (c0 :: cs).length →
      (c0 :: cs)[i]! = pMod (pPow [0, 1] (2 ^ (0 + i))) f := by
      intro i hi
      cases i with
      | zero => exact hc0
      | succ j =>
        have hj : j < cs.length := by simp at hi; omega
        have hj_spec := validPolySqChain_go_spec f hf 0 c0 hc0 cs hval.2 j hj
        rw [show 0 + j + 1 = 0 + (j + 1) by omega] at hj_spec
        exact hj_spec
    have hlen64 : (c0 :: cs).length = 64 := hval.1.2
    have hspec := evalPolySqChain_go_spec f hf (c0 :: cs) 0 e (pMod [1] f)
      (by rw [hlen64]; exact he) hall
    unfold evalPolySqChain
    have hmod_res := evalPolySqChain_go_mod f hf (c0 :: cs) e (pMod [1] f) (pMod_pMod [1] f hf)
    rw [hmod_res] at hspec
    rw [hspec, Nat.pow_zero, Nat.mul_one]
    exact pMod_pMul_congr (pMod [1] f)
      [1] _ _ f hf (pMod_pMod [1] f hf) rfl |>.trans (by rw [pMul_one_left, pTrim_pPow])

/-- Bezout witness `s * f + t * (X^(p^(n/q)) - X) = 1 mod f` for prime factor `q | n`. -/
structure RabinBezout where
  /-- Prime divisor `q` of `deg`. -/
  q : Nat
  /-- Multiplier `s` of `f`. -/
  s : List Nat
  /-- Multiplier `t` of `X^(p^(deg/q)) - X`. -/
  t : List Nat
  deriving Repr, DecidableEq

/-- Certificate package for Rabin's irreducibility criterion over `F_{pGl}[X]`. -/
structure RabinCert where
  /-- Target polynomial degree. -/
  deg : Nat
  /-- 64-step repeated-squaring chain for `X^(2^k) mod f`. -/
  sqChain : List (List Nat)
  /-- Precomputed `X^pGl mod f`. -/
  xPowGl : List Nat
  /-- Frobenius chain `X^(pGl^k) mod f` for `k = 0 .. deg`. -/
  frobSteps : List (List Nat)
  /-- Prime factors whose product equals `deg`. -/
  primeDivs : List Nat
  /-- Bezout witnesses verifying `gcd(f, X^(p^(deg/q)) - X) = 1`. -/
  bezouts : List RabinBezout
  deriving Repr, DecidableEq

/-- Validate the Frobenius power chain `X^(pGl^k) mod f` for `0 <= k <= deg`. -/
@[expose] def validFrobSteps (f xPowGl : List Nat) (deg : Nat) : List (List Nat) → Bool
  | [] => false
  | s0 :: ss =>
    (s0 == pMod [0, 1] f) &&
    ((s0 :: ss).length == deg + 1) &&
    go s0 ss
where
  /-- Stepwise modular composition `s == prev(xPowGl) mod f`. -/
  go (prev : List Nat) : List (List Nat) → Bool
    | [] => true
    | s :: rest => (s == pEvalPolyMod prev xPowGl f) && go s rest

private theorem validFrobSteps_go_spec (f xPowGl : List Nat) (hf : pTrim f ≠ [])
    (hx : xPowGl = pMod (pPow [0, 1] pGl) f)
    (k : Nat) (prev : List Nat) (hprev : prev = pMod (pPow [0, 1] (pGl ^ k)) f)
    (ss : List (List Nat)) (hgo : validFrobSteps.go f xPowGl prev ss = true) :
    ∀ i, i < ss.length → ss[i]! = pMod (pPow [0, 1] (pGl ^ (k + i + 1))) f := by
  induction ss generalizing k prev with
  | nil => intro i hi; simp at hi
  | cons s rest ih =>
    simp only [validFrobSteps.go, Bool.and_eq_true, beq_iff_eq] at hgo
    intro i hi
    have hs : s = pMod (pPow [0, 1] (pGl ^ (k + 1))) f := by
      rw [hgo.1, pEvalPolyMod_eq _ _ f hf]
      have hx_mod : pMod xPowGl f = pMod (pPow [0, 1] pGl) f := by rw [hx, pMod_pMod _ f hf]
      have hpa : pMod (pEvalPoly prev xPowGl) f = pMod (pEvalPoly prev (pPow [0, 1] pGl)) f :=
        pMod_pEvalPoly_congr prev xPowGl (pPow [0, 1] pGl) f hf hx_mod
      rw [hpa, pEvalPoly_pPow_pGl, pEvalPoly_x, pPow_pTrim, hprev, ← pMod_pPow _ pGl f hf,
          ← pPow_mul, ← Nat.pow_succ]
    cases i with
    | zero => exact hs
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      have hrec := ih (k + 1) s hs hgo.2 j hj
      rw [show k + 1 + j + 1 = k + (j + 1) + 1 by omega] at hrec
      exact hrec

theorem validFrobSteps_spec (f xPowGl : List Nat) (hf : pTrim f ≠ [])
    (hx : xPowGl = pMod (pPow [0, 1] pGl) f)
    (deg : Nat) (steps : List (List Nat)) (hval : validFrobSteps f xPowGl deg steps = true) :
    steps.length = deg + 1 ∧
    ∀ i, i ≤ deg → steps[i]! = pMod (pPow [0, 1] (pGl ^ i)) f := by
  cases steps with
  | nil => simp [validFrobSteps] at hval
  | cons s0 ss =>
    simp only [validFrobSteps, Bool.and_eq_true, beq_iff_eq] at hval
    have hs0 : s0 = pMod (pPow [0, 1] (pGl ^ 0)) f := by
      rw [Nat.pow_zero, pPow_one]
      have h1 : pMod (pTrim [0, 1]) f = pMod [0, 1] f := by unfold pMod pDivMod; rw [pTrim_pTrim]
      rw [h1]; exact hval.1.1
    refine ⟨hval.1.2, ?_⟩
    intro i hi
    cases i with
    | zero => exact hs0
    | succ j =>
      have hj : j < ss.length := by have := hval.1.2; simp at this; omega
      have hrec := validFrobSteps_go_spec f xPowGl hf hx 0 s0 hs0 ss hval.2 j hj
      rw [show 0 + j + 1 = j + 1 by omega] at hrec
      exact hrec

/-- Trial-division primality check for small prime divisors `q` of `deg`. -/
@[expose] def checkSmallPrime (q : Nat) : Bool :=
  2 ≤ q && (List.range q).all (fun d => d < 2 || q % d != 0)

private theorem checkSmallPrime_spec (q : Nat) (h : checkSmallPrime q = true) : IsPrime q := by
  simp only [checkSmallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, ?_⟩
  intro d hd
  by_cases hd0 : d = 0
  · subst hd0; rcases hd with ⟨k, hk⟩; simp at hk; omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdq : d = q
      · exact Or.inr hdq
      · exfalso
        have hle : d ≤ q := Nat.le_of_dvd (by omega) hd
        have hlt : d < q := by omega
        have hall := h.2 d (List.mem_range.mpr hlt)
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hall
        rcases hall with hlt2 | hmod
        · omega
        · exact hmod (Nat.mod_eq_zero_of_dvd hd)

/-- Product of a list of natural numbers. -/
@[expose] def listProdNat : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProdNat xs

private theorem prime_dvd_mem_listProdNat (q : Nat) (hq : IsPrime q) (l : List Nat)
    (hprimes : ∀ p ∈ l, IsPrime p) (hdvd : q ∣ listProdNat l) : q ∈ l := by
  induction l with
  | nil =>
    simp only [listProdNat] at hdvd
    have hq1 : q ≤ 1 := Nat.le_of_dvd (by decide) hdvd
    have := hq.1; omega
  | cons p ps ih =>
    simp only [listProdNat] at hdvd
    rcases prime_dvd_mul hq hdvd with hp | hps
    · have hp_pr := hprimes p (List.Mem.head ps)
      rcases hp_pr.2 q hp with h1 | rfl
      · have := hq.1; omega
      · exact List.Mem.head ps
    · exact List.Mem.tail p (ih (fun x hx => hprimes x (List.Mem.tail p hx)) hps)

private def minPrimeDivLoop (m d fuel : Nat) : Nat :=
  match fuel with
  | 0 => m
  | fuel' + 1 =>
    if d * d ≤ m then
      if m % d == 0 then d else minPrimeDivLoop m (d + 1) fuel'
    else m

private theorem minPrimeDivLoop_spec (m : Nat) :
    ∀ fuel d, 2 ≤ d → (∀ k, 2 ≤ k → k < d → ¬(k ∣ m)) → m < d + fuel →
      2 ≤ m →
      let q := minPrimeDivLoop m d fuel
      IsPrime q ∧ q ∣ m := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd hno hlt hm2
    unfold minPrimeDivLoop
    refine ⟨⟨hm2, ?_⟩, Nat.dvd_refl m⟩
    intro k hk
    by_cases hk1 : k = 1
    · exact Or.inl hk1
    · by_cases hkm : k = m
      · exact Or.inr hkm
      · exfalso
        have hk2 : 2 ≤ k := by
          by_cases hk0 : k = 0
          · subst hk0; rcases hk with ⟨x, hx⟩; simp at hx; omega
          · omega
        have hkle : k ≤ m := Nat.le_of_dvd (by omega) hk
        have hk_lt_d : k < d := by omega
        exact hno k hk2 hk_lt_d hk
  | succ fuel' ih =>
    intro d hd hno hlt hm2
    unfold minPrimeDivLoop
    by_cases hsq : d * d ≤ m
    · simp only [hsq, ↓reduceIte]
      by_cases hmod : (m % d == 0) = true
      · simp only [hmod, ↓reduceIte]
        have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero (eq_of_beq hmod)
        refine ⟨⟨hd, ?_⟩, hdvd⟩
        intro k hkd
        by_cases hk1 : k = 1
        · exact Or.inl hk1
        · by_cases hk_d : k = d
          · exact Or.inr hk_d
          · exfalso
            have hk2 : 2 ≤ k := by
              by_cases hk0 : k = 0
              · subst hk0; rcases hkd with ⟨x, hx⟩; simp at hx; omega
              · omega
            have hkle : k ≤ d := Nat.le_of_dvd (by omega) hkd
            exact hno k hk2 (by omega) (Nat.dvd_trans hkd hdvd)
      · have hmod' : (m % d == 0) = false := Bool.eq_false_iff.mpr hmod
        simp only [hmod', Bool.false_eq_true, ↓reduceIte]
        have hno' : ∀ k, 2 ≤ k → k < d + 1 → ¬(k ∣ m) := by
          intro k hk2 hkd hkm
          by_cases heq : k = d
          · subst heq; exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hkm))
          · exact hno k hk2 (by omega) hkm
        exact ih (d + 1) (by omega) hno' (by omega) hm2
    · simp only [hsq, ↓reduceIte]
      refine ⟨⟨hm2, ?_⟩, Nat.dvd_refl m⟩
      intro k hk
      by_cases hk1 : k = 1
      · exact Or.inl hk1
      · by_cases hkm : k = m
        · exact Or.inr hkm
        · exfalso
          have hk2 : 2 ≤ k := by
            by_cases hk0 : k = 0
            · subst hk0; rcases hk with ⟨x, hx⟩; simp at hx; omega
            · omega
          rcases hk with ⟨t, ht⟩
          have ht_ne : t ≠ 0 := by intro hz; subst hz; simp at ht; omega
          have ht1 : t ≠ 1 := by intro hz; subst hz; simp at ht; omega
          have ht2 : 2 ≤ t := by omega
          have hkt_ge : m < d * d := Nat.lt_of_not_ge hsq
          have hk_or_t : k < d ∨ t < d := by
            by_cases hk_ge : d ≤ k
            · by_cases ht_ge : d ≤ t
              · have hmul : d * d ≤ k * t := Nat.mul_le_mul hk_ge ht_ge
                omega
              · exact Or.inr (by omega)
            · exact Or.inl (by omega)
          rcases hk_or_t with hk_lt | ht_lt
          · exact hno k hk2 hk_lt ⟨t, ht⟩
          · exact hno t ht2 ht_lt ⟨k, by rw [Nat.mul_comm]; exact ht⟩

private theorem exists_prime_dvd_constructive (m : Nat) (hm : 2 ≤ m) :
    ∃ q : Nat, IsPrime q ∧ q ∣ m :=
  ⟨minPrimeDivLoop m 2 m,
    minPrimeDivLoop_spec m m 2 (Nat.le_refl 2) (fun k hk2 hk => by omega) (by omega) hm⟩

/-- Executable certificate checker for Rabin irreducibility of `f` over `F_{pGl}`. -/
@[expose] def validRabinCert (cert : RabinCert) (f : List Nat) : Bool :=
  (2 ≤ cert.deg) &&
  (pTrim f == f) &&
  (f.length == cert.deg + 1) &&
  (pLead f == 1) &&
  validPolySqChain f [0, 1] cert.sqChain &&
  (cert.xPowGl == evalPolySqChain f pGl cert.sqChain) &&
  validFrobSteps f cert.xPowGl cert.deg cert.frobSteps &&
  (cert.frobSteps[cert.deg]! == pMod [0, 1] f) &&
  (cert.primeDivs.all checkSmallPrime) &&
  (listProdNat cert.primeDivs == cert.deg) &&
  (cert.primeDivs.all (fun q =>
    cert.bezouts.any (fun bz =>
      (bz.q == q) &&
      (pMod (pAdd (pMul bz.s f) (pMul bz.t (pSub (cert.frobSteps[cert.deg / q]!) [0,
        1]))) f == [1]))))

theorem validRabinCert_implies_irreducible (cert : RabinCert) (f : List Nat)
    (hval : validRabinCert cert f = true) : IsIrreducibleOverGl f := by
  simp only [validRabinCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, List.any_eq_true] at hval
  rcases hval with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn2, hf_trim⟩, hf_len⟩, hf_lead⟩, hsq⟩, hxp⟩, hfrob⟩, hlast⟩, hprimes⟩,
    hprod⟩, hbez⟩
  have hf_ne : pTrim f ≠ [] := by
    intro h0; rw [hf_trim] at h0; rw [h0, List.length_nil] at hf_len; omega
  refine ⟨by rw [hf_trim, hf_len]; omega, hf_lead, ?_⟩
  intro a b hab
  by_cases ha1 : (pTrim a).length ≤ 1
  · exact Or.inl ha1
  · by_cases hb1 : (pTrim b).length ≤ 1
    · exact Or.inr hb1
    · exfalso
      have ha_ne : pTrim a ≠ [] := by intro h0; rw [h0, List.length_nil] at ha1; omega
      have hb_ne : pTrim b ≠ [] := by intro h0; rw [h0, List.length_nil] at hb1; omega
      have hlen_prod := (pMul_nonzero_length a b ha_ne hb_ne).2
      rw [← pTrim_pMul a b, ← hab, hf_trim, hf_len] at hlen_prod
      have ha_ge2 : 2 ≤ (pTrim a).length := by omega
      have hb_ge2 : 2 ≤ (pTrim b).length := by omega
      let h := if (pTrim a).length ≤ (pTrim b).length then pTrim a else pTrim b
      have hh_ge2 : 2 ≤ (pTrim h).length := by
        by_cases hle : (pTrim a).length ≤ (pTrim b).length
        · simp only [h, hle, ↓reduceIte, pTrim_pTrim]; exact ha_ge2
        · simp only [h, hle, ↓reduceIte, pTrim_pTrim]; exact hb_ge2
      have hh_le : (pTrim h).length - 1 ≤ cert.deg / 2 := by
        by_cases hle : (pTrim a).length ≤ (pTrim b).length
        · simp only [h, hle, ↓reduceIte, pTrim_pTrim]; omega
        · simp only [h, hle, ↓reduceIte, pTrim_pTrim]; omega
      have hh_dvd_f : pDvd h f := by
        by_cases hle : (pTrim a).length ≤ (pTrim b).length
        · simp only [h, hle, ↓reduceIte]
          exact ⟨pTrim b, by rw [pTrim_pMul, pMul_comm, pMul_pTrim_left, pMul_pTrim_right,
            ← pTrim_pMul, ← hab]⟩
        · simp only [h, hle, ↓reduceIte]
          exact ⟨pTrim a, by rw [pTrim_pMul, pMul_pTrim_left, pMul_pTrim_right, ← pTrim_pMul,
            ← hab]⟩
      rcases exists_irred_dvd h hh_ge2 with ⟨g0, hg0_irred, hg0_dvd_h⟩
      have hg0_dvd_f : pDvd g0 f := pDvd_trans hg0_dvd_h hh_dvd_f
      have hg0_ne : pTrim g0 ≠ [] := by
        have := hg0_irred.1; intro h0; rw [h0] at this; exact absurd this (by decide)
      have hg0_len_le : (pTrim g0).length ≤ (pTrim h).length := by
        rcases (pDvd_iff_mul_eq g0 h).mp hg0_dvd_h with ⟨q0, hq0⟩
        have hh_ne : pTrim h ≠ [] := by intro h0; rw [h0] at hh_ge2; exact absurd hh_ge2 (by decide)
        have hq0_ne : pTrim q0 ≠ [] := by
          intro hz; rw [← pMul_pTrim_right g0 q0, hz, pMul_zero_right] at hq0
          exact hh_ne hq0.symm
        have hlp := (pMul_nonzero_length q0 g0 hq0_ne hg0_ne).2
        rw [pMul_comm q0 g0, ← pTrim_pMul g0 q0, hq0, pTrim_pTrim] at hlp
        have hqp : 0 < (pTrim q0).length := length_pos_ne_nil _ hq0_ne
        omega
      let d := (pTrim g0).length - 1
      have hd_pos : 1 ≤ d := by have := hg0_irred.1; dsimp only [d]; omega
      have hd_le_half : d ≤ cert.deg / 2 := by dsimp only [d]; omega
      have hd_lt_deg : d < cert.deg := by omega
      have hferm_g0 : pMod (pPow [0, 1] (pGl ^ d)) g0 = pMod [0, 1] g0 :=
        (pDvd_sub_iff_pMod_eq _ _ g0 hg0_ne).mp (poly_fermat_little g0 hg0_irred)
      have hxp_eq : cert.xPowGl = pMod (pPow [0, 1] pGl) f := by
        rw [hxp]
        exact evalPolySqChain_spec f hf_ne cert.sqChain hsq pGl (by decide : pGl < 2 ^ 64)
      rcases validFrobSteps_spec f cert.xPowGl hf_ne hxp_eq cert.deg cert.frobSteps hfrob with
        ⟨hfrob_len, hfrob_at⟩
      have hf_frob_n : pMod (pPow [0, 1] (pGl ^ cert.deg)) f = pMod [0, 1] f := by
        rw [← hfrob_at cert.deg (Nat.le_refl _), hlast]
      have hg0_frob_n : pMod (pPow [0, 1] (pGl ^ cert.deg)) g0 = pMod [0, 1] g0 := by
        have hdvd_f : pDvd f (pSub (pPow [0, 1] (pGl ^ cert.deg)) [0, 1]) :=
          (pDvd_sub_iff_pMod_eq _ _ f hf_ne).mpr hf_frob_n
        exact (pDvd_sub_iff_pMod_eq _ _ g0 hg0_ne).mp (pDvd_trans hg0_dvd_f hdvd_f)
      let e := Nat.gcd d cert.deg
      have he_dvd_d : e ∣ d := Nat.gcd_dvd_left d cert.deg
      have he_dvd_deg : e ∣ cert.deg := Nat.gcd_dvd_right d cert.deg
      have he_pos : 1 ≤ e := Nat.gcd_pos_of_pos_left cert.deg hd_pos
      have he_le_d : e ≤ d := Nat.le_of_dvd hd_pos he_dvd_d
      have hg0_frob_e : pMod (pPow [0, 1] (pGl ^ e)) g0 = pMod [0, 1] g0 :=
        pMod_frob_gcd g0 hg0_ne (d +
          cert.deg) d cert.deg (Nat.le_refl _) hd_pos (by omega) hferm_g0 hg0_frob_n
      let m := cert.deg / e
      have hm_eq : m * e = cert.deg := Nat.div_mul_cancel he_dvd_deg
      have hm_ge2 : 2 ≤ m := by
        have hlt_deg : e < cert.deg := Nat.lt_of_le_of_lt he_le_d hd_lt_deg
        rcases Nat.lt_or_ge m 2 with hltm | hge2
        · have hle1 : m ≤ 1 := Nat.lt_succ_iff.mp hltm
          rcases Nat.eq_or_lt_of_le hle1 with h1 | hlt1
          · rw [h1, Nat.one_mul] at hm_eq; omega
          · have h0 : m = 0 := Nat.lt_one_iff.mp hlt1
            rw [h0, Nat.zero_mul] at hm_eq; omega
        · exact hge2
      rcases exists_prime_dvd_constructive m hm_ge2 with ⟨q, hq_prime, hq_dvd_m⟩
      have hq_dvd_deg : q ∣ cert.deg := Nat.dvd_trans hq_dvd_m ⟨e, hm_eq.symm⟩
      have hq_mem : q ∈ cert.primeDivs := by
        refine prime_dvd_mem_listProdNat q hq_prime cert.primeDivs ?_
          (by rw [hprod]; exact hq_dvd_deg)
        intro p hp
        exact checkSmallPrime_spec p (hprimes p hp)
      rcases hbez q hq_mem with ⟨bz, _, _, hbz_eq⟩
      have hq_pos : 1 ≤ q := by have := hq_prime.1; omega
      have hdiv_q : (cert.deg / q) * q = cert.deg := Nat.div_mul_cancel hq_dvd_deg
      rcases hq_dvd_m with ⟨k, hk⟩
      have hkd : k * e = cert.deg / q := by
        have hmul_q : (k * e) * q = (cert.deg / q) * q := by
          rw [hdiv_q, ← hm_eq, hk, Nat.mul_comm q k, Nat.mul_assoc, Nat.mul_comm e q,
            ← Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_right (by omega) hmul_q
      have hk_pos : 1 ≤ k := by
        by_cases hk0 : k = 0
        · subst hk0; simp at hk; omega
        · omega
      have hg0_frob_nq : pMod (pPow [0, 1] (pGl ^ (cert.deg / q))) g0 = pMod [0, 1] g0 := by
        rw [← hkd]
        exact pMod_frob_mul g0 hg0_ne k e hk_pos hg0_frob_e
      have hg0_dvd_diff : pDvd g0 (pSub (cert.frobSteps[cert.deg / q]!) [0, 1]) := by
        have hstep_eq : cert.frobSteps[cert.deg / q]! = pMod (pPow [0,
          1] (pGl ^ (cert.deg / q))) f :=
          hfrob_at (cert.deg / q) (Nat.div_le_self cert.deg q)
        have hdvd_f_step : pDvd f (pSub (cert.frobSteps[cert.deg / q]!) (pPow [0,
          1] (pGl ^ (cert.deg / q)))) := by
          rw [pDvd_sub_iff_pMod_eq _ _ f hf_ne, hstep_eq, pMod_pMod _ f hf_ne]
        have hdvd_g0_step : pDvd g0 (pSub (cert.frobSteps[cert.deg / q]!) (pPow [0,
          1] (pGl ^ (cert.deg / q)))) :=
          pDvd_trans hg0_dvd_f hdvd_f_step
        have hdvd_g0_pow : pDvd g0 (pSub (pPow [0, 1] (pGl ^ (cert.deg / q))) [0, 1]) :=
          (pDvd_sub_iff_pMod_eq _ _ g0 hg0_ne).mpr hg0_frob_nq
        have hsum_diff : pSub (cert.frobSteps[cert.deg / q]!) [0, 1] =
            pAdd (pSub (cert.frobSteps[cert.deg / q]!) (pPow [0, 1] (pGl ^ (cert.deg / q))))
                 (pSub (pPow [0, 1] (pGl ^ (cert.deg / q))) [0, 1]) := by
          rw [pSub_eq_add_neg, pSub_eq_add_neg, pSub_eq_add_neg,
              pAdd_assoc, ← pAdd_assoc (pNeg (pPow [0, 1] (pGl ^ (cert.deg / q)))),
              pAdd_neg_left, pAdd_zero_left, pTrim_pNeg]
        rw [hsum_diff]
        exact pDvd_add hdvd_g0_step hdvd_g0_pow
      let comb := pAdd (pMul bz.s f) (pMul bz.t (pSub (cert.frobSteps[cert.deg / q]!) [0, 1]))
      have hg0_dvd_comb : pDvd g0 comb :=
        pDvd_add (pDvd_mul_left bz.s hg0_dvd_f) (pDvd_mul_left bz.t hg0_dvd_diff)
      have hspec_c := pDivMod_spec comb f hf_ne
      have heq_c : pAdd (pMul (pDivMod comb f).1 (pTrim f)) [1] = pTrim comb := by
        have h1 := hspec_c.2.2.2
        change pAdd (pMul (pDivMod comb f).1 (pTrim f)) (pMod comb f) = pTrim comb at h1
        rw [hbz_eq] at h1
        exact h1
      have hg0_dvd_one : pDvd g0 [1] := by
        have hsub_one : pSub comb (pMul (pDivMod comb f).1 (pTrim f)) = [1] := by
          rw [← pSub_pTrim_left, ← heq_c, pAdd_comm, pAdd_sub_cancel]; rfl
        rw [← hsub_one]
        exact pDvd_sub hg0_dvd_comb
          (pDvd_mul_left (pDivMod comb f).1 (pDvd_pTrim_right.mpr hg0_dvd_f))
      have hle1 := pDvd_one_length_le_one g0 hg0_dvd_one
      have := hg0_irred.1
      omega

end Papers.zk_goldilocks_poseidon2_fri




