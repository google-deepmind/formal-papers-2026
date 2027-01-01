/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import PaperLib.Computability.Complexity.SchaeferPolymorphismHolant.SchaeferCloneClassification
import Mathlib.Tactic

/-!
# Affine operations in Boolean clones

The Boolean clone calculation used for the constant-free expressibility
criterion of arXiv:2609.32357v1. All truth-table checks are finite.
-/

namespace Papers.arxiv_2609_32357

public section

open PaperLib PaperLib.Computability.SchaeferHolantKernel

private theorem boolFun2_ext {f g : (Fin 2 → Bool) → Bool}
    (h : ∀ a b : Bool, f ![a, b] = g ![a, b]) : f = g := by
  funext x
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hx]
  exact (h (x 0) (x 1)).trans (congrArg g hx.symm)

/-- An idempotent binary operation is a projection if the clone omits conjunction and
disjunction. -/
theorem binary_projection_of_excludes_and_or {C : Clone Bool}
    (hand : andOp ∉ C.ops 2) (hor : orOp ∉ C.ops 2)
    {f : (Fin 2 → Bool) → Bool} (hf : f ∈ C.ops 2)
    (hid : ∀ b : Bool, f (fun _ => b) = b) : ∃ i : Fin 2, f = fun x => x i := by
  have h₀ : f ![false, false] = false := by
    convert hid false using 2
    ext i; fin_cases i <;> rfl
  have h₁ : f ![true, true] = true := by
    convert hid true using 2
    ext i; fin_cases i <;> rfl
  cases h01 : f ![false, true] <;> cases h10 : f ![true, false]
  · exfalso
    apply hand
    convert hf using 1
    symm
    apply boolFun2_ext
    intro a b
    cases a <;> cases b <;> simp [andOp_def, h₀, h₁, h01, h10]
  · refine ⟨0, boolFun2_ext ?_⟩
    intro a b
    cases a <;> cases b <;> simp [h₀, h₁, h01, h10]
  · refine ⟨1, boolFun2_ext ?_⟩
    intro a b
    cases a <;> cases b <;> simp [h₀, h₁, h01, h10]
  · exfalso
    apply hor
    convert hf using 1
    symm
    apply boolFun2_ext
    intro a b
    cases a <;> cases b <;> simp [orOp_def, h₀, h₁, h01, h10]

/-- An idempotent operation in this clone commutes with bitwise complement. -/
theorem idempotent_selfDual_of_excludes_and_or {C : Clone Bool}
    (hand : andOp ∉ C.ops 2) (hor : orOp ∉ C.ops 2)
    {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : f ∈ C.ops n)
    (hid : ∀ b : Bool, f (fun _ => b) = b) (x : Fin n → Bool) :
    f (fun i => !(x i)) = !(f x) := by
  let σ (i : Fin n) : Fin 2 := if x i then 1 else 0
  let g : (Fin 2 → Bool) → Bool := minorOp f σ
  have hg : g ∈ C.ops 2 := C.minorOp_mem hf σ
  have hgid (b : Bool) : g (fun _ => b) = b := by
    simpa [g, minorOp_apply, Function.comp_def] using hid b
  obtain ⟨j, hj⟩ := binary_projection_of_excludes_and_or hand hor hg hgid
  have he₁ : (![true, false] : Fin 2 → Bool) ∘ σ = fun i => !(x i) := by
    funext i
    cases hx : x i <;> simp [σ, hx]
  have he₀ : (![false, true] : Fin 2 → Bool) ∘ σ = x := by
    funext i
    cases hx : x i <;> simp [σ, hx]
  have hg₁ := congrFun hj (![true, false] : Fin 2 → Bool)
  have hg₀ := congrFun hj (![false, true] : Fin 2 → Bool)
  simp only [g, minorOp_apply, he₀, he₁] at hg₀ hg₁
  rw [hg₀, hg₁]
  fin_cases j <;> rfl

private def ternaryTable (a b c : Bool) (x : Fin 3 → Bool) : Bool :=
  match x 0, x 1, x 2 with
  | false, false, false => false
  | true, false, false => a
  | false, true, false => b
  | false, false, true => c
  | false, true, true => !a
  | true, false, true => !b
  | true, true, false => !c
  | true, true, true => true

private theorem ternaryTable_cases (a b c : Bool) :
    (∃ i : Fin 3, ternaryTable a b c = fun x => x i) ∨
      ternaryTable a b c = affineOp ∨ ternaryTable a b c = majOp ∨
      ∃ i : Fin 3, (fun x => ternaryTable a b c (Function.update x i (ternaryTable a b c x))) =
        majOp := by
  rw [affineOp_def, majOp_def]
  cases a <;> cases b <;> cases c <;> decide

private theorem eq_ternaryTable {f : (Fin 3 → Bool) → Bool}
    (hid : ∀ b : Bool, f (fun _ => b) = b)
    (hdual : ∀ x, f (fun i => !(x i)) = !(f x)) :
    f = ternaryTable (f ![true, false, false]) (f ![false, true, false])
      (f ![false, false, true]) := by
  funext x
  have h (a b c : Bool) : (fun i : Fin 3 => !(![a, b, c] i)) = ![!a, !b, !c] := by
    ext i
    fin_cases i <;> rfl
  have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hx]
  unfold ternaryTable
  cases x 0 <;> cases x 1 <;> cases x 2
  · convert hid false using 2
    ext i; fin_cases i <;> rfl
  · rfl
  · rfl
  · simpa only [h, Bool.not_true, Bool.not_false] using hdual ![true, false, false]
  · rfl
  · simpa only [h, Bool.not_true, Bool.not_false] using hdual ![false, true, false]
  · simpa only [h, Bool.not_true, Bool.not_false] using hdual ![false, false, true]
  · convert hid true using 2
    ext i; fin_cases i <;> rfl

/-- An idempotent ternary operation must be a projection or the ternary parity operation
when conjunction, disjunction and majority are absent from the clone. -/
theorem ternary_projection_or_parity {C : Clone Bool}
    (hand : andOp ∉ C.ops 2) (hor : orOp ∉ C.ops 2) (hmaj : majOp ∉ C.ops 3)
    {f : (Fin 3 → Bool) → Bool} (hf : f ∈ C.ops 3)
    (hid : ∀ b : Bool, f (fun _ => b) = b) :
    (∃ i : Fin 3, f = fun x => x i) ∨ f = affineOp := by
  have heq := eq_ternaryTable hid (idempotent_selfDual_of_excludes_and_or hand hor hf hid)
  have h := ternaryTable_cases (f ![true, false, false]) (f ![false, true, false])
    (f ![false, false, true])
  rw [← heq] at h
  rcases h with h | h | h | ⟨i, hi⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (hmaj (h ▸ hf))
  · exfalso
    apply hmaj
    rw [← hi]
    let g (j : Fin 3) (x : Fin 3 → Bool) := if j = i then f x else x j
    have hgs (j : Fin 3) : g j ∈ C.ops 3 := by
      by_cases hji : j = i
      · simpa [g, hji] using hf
      · simpa [g, hji] using C.proj_mem j
    convert C.comp_mem hf hgs using 1
    funext x
    congr 1
    funext j
    by_cases hji : j = i
    · simp [g, hji]
    · simp [g, hji]

private theorem idempotent_disjoint_or {C : Clone Bool}
    (hand : andOp ∉ C.ops 2) (hor : orOp ∉ C.ops 2) (hmaj : majOp ∉ C.ops 3)
    {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : f ∈ C.ops n)
    (hid : ∀ b : Bool, f (fun _ => b) = b)
    (x y : Fin n → Bool) (hxy : ∀ i, (x i && y i) = false) :
    f (fun i => x i || y i) = (f x ^^ f y) := by
  let σ (i : Fin n) : Fin 3 := if x i then 0 else if y i then 1 else 2
  let g : (Fin 3 → Bool) → Bool := minorOp f σ
  have hgid (b : Bool) : g (fun _ => b) = b := by
    simpa [g, minorOp_apply, Function.comp_def] using hid b
  have hx : (![true, false, false] : Fin 3 → Bool) ∘ σ = x := by
    funext i
    cases ha : x i <;> cases hb : y i <;> simp [σ, ha, hb]
  have hy : (![false, true, false] : Fin 3 → Bool) ∘ σ = y := by
    funext i
    have hd := hxy i
    cases ha : x i <;> cases hb : y i <;> simp_all [σ]
  have hxy' : (![true, true, false] : Fin 3 → Bool) ∘ σ = fun i => x i || y i := by
    funext i
    cases ha : x i <;> cases hb : y i <;> simp [σ, ha, hb]
  have hs : g ![true, true, false] = (g ![true, false, false] ^^ g ![false, true, false]) := by
    rcases ternary_projection_or_parity hand hor hmaj (C.minorOp_mem hf σ) hgid with
      ⟨i, hi⟩ | hi
    · change g = _ at hi
      rw [hi]
      fin_cases i <;> decide
    · change g = _ at hi
      rw [hi, affineOp_def]
      decide
  simpa only [g, minorOp_apply, hx, hy, hxy'] using hs

/-- Every idempotent operation in such a clone preserves componentwise exclusive-or. -/
theorem idempotent_preserves_xor {C : Clone Bool}
    (hand : andOp ∉ C.ops 2) (hor : orOp ∉ C.ops 2) (hmaj : majOp ∉ C.ops 3)
    {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : f ∈ C.ops n)
    (hid : ∀ b : Bool, f (fun _ => b) = b) (x y : Fin n → Bool) :
    f (fun i => x i ^^ y i) = (f x ^^ f y) := by
  let a (i : Fin n) := x i && !(y i)
  let b (i : Fin n) := !(x i) && y i
  let c (i : Fin n) := x i && y i
  have hab : (fun i => a i || b i) = fun i => x i ^^ y i := by
    funext i
    dsimp [a, b]
    cases x i <;> cases y i <;> rfl
  have hac : (fun i => a i || c i) = x := by
    funext i
    dsimp [a, c]
    cases x i <;> cases y i <;> rfl
  have hbc : (fun i => b i || c i) = y := by
    funext i
    dsimp [b, c]
    cases x i <;> cases y i <;> rfl
  have ha := idempotent_disjoint_or hand hor hmaj hf hid a b (by
    intro i
    dsimp [a, b]
    cases x i <;> cases y i <;> rfl)
  have hb := idempotent_disjoint_or hand hor hmaj hf hid a c (by
    intro i
    dsimp [a, c]
    cases x i <;> cases y i <;> rfl)
  have hc := idempotent_disjoint_or hand hor hmaj hf hid b c (by
    intro i
    dsimp [b, c]
    cases x i <;> cases y i <;> rfl)
  rw [hab] at ha
  rw [hac] at hb
  rw [hbc] at hc
  rw [ha, hb, hc]
  cases f a <;> cases f b <;> cases f c <;> rfl

private theorem idempotent_preserves_ternaryXor_closed {n r : ℕ} (hn : 0 < n)
    {f : (Fin n → Bool) → Bool} (hid : ∀ b : Bool, f (fun _ => b) = b)
    (hxor : ∀ x y : Fin n → Bool, f (fun i => x i ^^ y i) = (f x ^^ f y))
    {R : Set (Fin r → Bool)}
    (hR : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, (fun i => (x i ^^ y i) ^^ z i) ∈ R)
    (M : Fin n → Fin r → Bool) (hM : ∀ i, M i ∈ R) :
    (fun j => f (fun i => M i j)) ∈ R := by
  let anchor := M ⟨0, hn⟩
  let out (S : Finset (Fin n)) (j : Fin r) := f (fun i => if i ∈ S then M i j else anchor j)
  have ha : anchor ∈ R := hM _
  have hstep (S : Finset (Fin n)) : out S ∈ R := by
    induction S using Finset.induction_on with
    | empty =>
      have heq : out ∅ = anchor := by funext j; simp [out, hid]
      exact heq ▸ ha
    | @insert i S hi ih =>
      let e (j : Fin n) : Bool := decide (j = i)
      have hs (b : Bool) :
          f (fun k => if k = i then b else false) = (f e && b) := by
        cases b
        · simp [hid]
        · have he : (fun k => if k = i then true else false) = e := by
            funext k
            by_cases h : k = i <;> simp [e, h]
          rw [he, Bool.and_true]
      have heq (j : Fin r) : (fun k => if k ∈ insert i S then M k j else anchor j) =
          fun k => (if k ∈ S then M k j else anchor j) ^^
            (if k = i then M i j ^^ anchor j else false) := by
        funext k
        by_cases hki : k = i
        · subst k
          simp only [Finset.mem_insert, true_or, ite_true, hi, ite_false]
          cases M i j <;> cases anchor j <;> rfl
        · simp [Finset.mem_insert, hki]
      have hout (j : Fin r) : out (insert i S) j =
          (out S j ^^ (f e && (M i j ^^ anchor j))) := by
        unfold out
        rw [heq, hxor, hs]
      cases hb : f e
      · have he : out (insert i S) = out S := by
          funext j
          simp [hout, hb]
        exact he ▸ ih
      · have he : out (insert i S) = fun j => (out S j ^^ M i j) ^^ anchor j := by
          funext j
          simp only [hout, hb, Bool.true_and]
          cases out S j <;> cases M i j <;> cases anchor j <;> rfl
        exact he ▸ hR _ ih _ (hM i) _ ha
  simpa [out] using hstep Finset.univ

/-- Omitting the five width-generating Boolean operations forces preservation of all
relations closed under ternary parity and complement. -/
theorem clone_preserves_selfDual_affine {C : Clone Bool}
    (h0 : constFalseOp ∉ C.ops 1) (h1 : constTrueOp ∉ C.ops 1)
    (hand : andOp ∉ C.ops 2) (hor : orOp ∉ C.ops 2) (hmaj : majOp ∉ C.ops 3)
    {r : ℕ} {R : Set (Fin r → Bool)}
    (hxor : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, (fun i => (x i ^^ y i) ^^ z i) ∈ R)
    (hneg : ∀ x ∈ R, (fun i => !(x i)) ∈ R) :
    R ∈ invariantRelations C r := by
  rw [mem_invariantRelations_iff]
  intro n f hf
  rw [isPolymorphismOf_iff]
  intro M hM
  let d : (Fin 1 → Bool) → Bool := minorOp f (fun _ => 0)
  have hd : d ∈ C.ops 1 := C.minorOp_mem hf _
  have hne : f (fun _ => false) ≠ f (fun _ => true) := by
    intro he
    have hc (x : Fin 1 → Bool) : d x = f (fun _ => false) := by
      change f (fun _ => x 0) = _
      cases x 0
      · rfl
      · exact he.symm
    cases e : f (fun _ => false)
    · have heq : d = constFalseOp := by
        rw [constFalseOp_def]
        exact funext fun x => (hc x).trans e
      exact h0 (heq ▸ hd)
    · have heq : d = constTrueOp := by
        rw [constTrueOp_def]
        exact funext fun x => (hc x).trans e
      exact h1 (heq ▸ hd)
  have hn : 0 < n := by
    by_contra! hz
    obtain rfl : n = 0 := by omega
    exact hne (congrArg f (funext fun i => i.elim0))
  by_cases hz : f (fun _ => false) = false
  · have hid (b : Bool) : f (fun _ => b) = b := by
      cases b
      · exact hz
      · cases h : f (fun _ => true)
        · exact False.elim (hne (hz.trans h.symm))
        · rfl
    exact idempotent_preserves_ternaryXor_closed hn hid
      (idempotent_preserves_xor hand hor hmaj hf hid) hxor M hM
  · have ht : f (fun _ => false) = true := by
      cases h : f (fun _ => false) <;> simp_all
    have hu : f (fun _ => true) = false := by
      cases h : f (fun _ => true) <;> simp_all
    have hdf (x : Fin 1 → Bool) : d x = !(x 0) := by
      change f (fun _ => x 0) = !(x 0)
      cases h : x 0 <;> simp [ht, hu]
    let g (x : Fin n → Bool) := !(f x)
    have hg : g ∈ C.ops n := by
      have hcomp := C.comp_mem (g := fun _ : Fin 1 => f) hd (fun _ => hf)
      convert hcomp using 1
      exact funext fun x => (hdf (fun _ => f x)).symm
    have hgid (b : Bool) : g (fun _ => b) = b := by
      cases b <;> simp [g, ht, hu]
    have hout := idempotent_preserves_ternaryXor_closed hn hgid
      (idempotent_preserves_xor hand hor hmaj hg hgid) hxor M hM
    simpa [g] using hneg _ hout

end

end Papers.arxiv_2609_32357
