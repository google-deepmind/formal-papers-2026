/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Shared polynomial-time combinators and encoding-size bounds

Reusable `Turing.MultiTapeTM.ComputableInPolyTime` combinators for list and option operations
used across the flow, connectivity, and graph-manipulation algorithms (`List.set`, `List.modify`,
`List.mapIdx`, `List.filterMap`, `List.zipWith`, `List.erase`, `List.eraseDups`, `List.mapM`,
`Option.map`, binary arithmetic helpers, and encoding-length bounds for matrices and options).
-/

public section

namespace Papers.arxiv_2608_30945.PolyTime

open Turing.MultiTapeTM ComputableInPolyTime Cslib

/-! ### Encoding-length bounds -/

/-- Monotonicity of binary natural encoding length. -/
theorem length_encNat_mono {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  rw [length_encNat_eq_size, length_encNat_eq_size]
  exact Nat.size_le_size h

/-- Binary encoding length of a sum is at most one more than the maximum of the operands. -/
theorem length_encNat_add_le_max (a b : ℕ) :
    (encNat (a + b)).length ≤ max (encNat a).length (encNat b).length + 1 := by
  rw [length_encNat_eq_size, length_encNat_eq_size, length_encNat_eq_size]
  exact Nat.size_add_le_max a b

/-- Encoding length of an `Option` value bounded by an element bound `b`. -/
theorem length_encOption_le {α : Type*} (enc : α ↪ List Bool) {o : Option α} {b : ℕ}
    (ho : ∀ x, o = some x → (enc x).length ≤ b) :
    (encOption enc o).length ≤ b + 1 := by
  cases o with
  | none => simp
  | some x =>
    have hx := ho x rfl
    simp only [encOption_some, List.length_cons]
    omega

/-- Encoding length of a matrix (`List (List ℕ)`) whose rows and entries have bounded size. -/
theorem length_encMatrix_le (a : List (List ℕ)) {R C B : ℕ}
    (hR : a.length ≤ R)
    (hC : ∀ row ∈ a, row.length ≤ C)
    (hB : ∀ row ∈ a, ∀ x ∈ row, (encNat x).length ≤ B) :
    (encList (encList encNat) a).length ≤ R * (2 * (C * (2 * B + 1)) + 1) := by
  have hrow : ∀ row ∈ a, (encList encNat row).length ≤ C * (2 * B + 1) := fun row hmem =>
    (length_encList_le encNat row (hB row hmem)).trans
      (Nat.mul_le_mul_right _ (hC row hmem))
  exact (length_encList_le (encList encNat) a hrow).trans (Nat.mul_le_mul_right _ hR)

/-- Every entry of a matrix has encoding length bounded by the matrix's encoding length. -/
theorem length_encNat_le_encMatrix {a : List (List ℕ)} {row : List ℕ} {x : ℕ}
    (hrow : row ∈ a) (hx : x ∈ row) :
    (encNat x).length ≤ (encList (encList encNat) a).length :=
  (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) row x hx).trans
    (SizedListEncoding.length_elem_le (encA := encList encNat)
      (encL := encList (encList encNat)) a row hrow)

/-- Every row of a matrix has length bounded by the matrix's encoding length. -/
theorem length_row_le_encMatrix {a : List (List ℕ)} {row : List ℕ} (hrow : row ∈ a) :
    row.length ≤ (encList (encList encNat) a).length :=
  (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) row).trans
    (SizedListEncoding.length_elem_le (encA := encList encNat)
      (encL := encList (encList encNat)) a row hrow)

/-- Encoding length of a matrix whose row lengths match `cap` and entries are bounded by `B`. -/
theorem length_encMatrix_of_shape {a cap : List (List ℕ)} {B : ℕ}
    (hshape : a.map List.length = cap.map List.length)
    (hB : ∀ row ∈ a, ∀ x ∈ row, (encNat x).length ≤ B) :
    (encList (encList encNat) a).length ≤
      (encList (encList encNat) cap).length *
        (2 * ((encList (encList encNat) cap).length * (2 * B + 1)) + 1) := by
  have hlen : a.length = cap.length := by
    simpa only [List.length_map] using congrArg List.length hshape
  have hR : a.length ≤ (encList (encList encNat) cap).length :=
    hlen ▸ SizedListEncoding.length_le (encA := encList encNat)
      (encL := encList (encList encNat)) cap
  have hC : ∀ row ∈ a, row.length ≤ (encList (encList encNat) cap).length := by
    intro row hrow
    have hmem : row.length ∈ cap.map List.length := hshape ▸ List.mem_map_of_mem hrow
    obtain ⟨crow, hcrow, hclen⟩ := List.mem_map.mp hmem
    exact hclen ▸ length_row_le_encMatrix hcrow
  exact length_encMatrix_le a hR hC hB

/-! ### Binary natural and option combinators -/

/-- Equality of binary naturals, fixing the intermediate `encNat` encoding. -/
theorem binary_eq' {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => decide (a x = b x)) encIn encBool :=
  decide_eq' ha hb

/-- Boolean equality of binary naturals, fixing the intermediate `encNat` encoding. -/
theorem binary_beq' {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => a x == b x) encIn encBool :=
  (binary_eq' ha hb).of_enc_eq fun x => congrArg encBool (by by_cases h : a x = b x <;> simp [h])

/-- Minimum of two binary naturals. -/
theorem binary_min' {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => min (a x) (b x)) encIn encNat :=
  (ite (binary_le' ha hb) ha hb).of_enc_eq fun x => by
    by_cases h : a x ≤ b x <;> simp [Nat.min_def, h]

/-- Map a computed function over an `Option`. -/
theorem optionMapWithInput {γ α β : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {o : γ → Option α} {f : γ → α → β}
    (ho : ComputableInPolyTime o encIn (encOption encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x => (o x).map (f x)) encIn (encOption encB) :=
  (optionElimWithInput ho (const none) ((optionSome encB).comp hf)).of_enc_eq fun x => by
    cases o x <;> rfl

private theorem sum_le_length_encList_unary (l : List ℕ) :
    l.sum ≤ (encList encUnary l).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, encList_cons, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    omega

/-- Sum of a list of unary naturals in unary. -/
theorem unary_sum : ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
      (encPair encUnary encUnary) encUnary := unary_add
  have hB : PolyBounded (fun l : List ℕ => (encList encUnary l).length)
      (fun l => (encList encUnary l).length) :=
    PolyBounded.of_forall_le 1 1 fun l => by simp
  refine (ComputableInPolyTime.foldl' (encA := encUnary) (encB := encUnary)
    (encL := encList encUnary) (list := fun l => l) (init := fun _ => 0) (step := (· + ·))
    id' (const 0) hstep hB fun l i _ => ?_).of_enc_eq fun l => ?_
  · have hsum_le : ((l.take i).foldl (· + ·) 0) ≤ (encList encUnary l).length := by
      have h1 : (l.take i).foldl (· + ·) 0 = (l.take i).sum := by rw [List.sum_eq_foldl]
      rw [h1]
      exact (List.Sublist.sum_le_sum (List.take_sublist i l) fun _ _ => Nat.zero_le _).trans
        (sum_le_length_encList_unary l)
    simpa only [encUnary_apply, List.length_replicate] using hsum_le
  · rw [List.sum_eq_foldl]

/-! ### List combinators: `mapIdx`, `modify`, `set`, `filterMap`, `zipWith`, `erase`, `eraseDups`,
`mapM` -/

private theorem mapIdx_eq_zipIdx_map {α β : Type*} (l : List α) (f : ℕ → α → β) :
    l.mapIdx f = l.zipIdx.map fun p => f p.2 p.1 := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- `List.mapIdx` with a computed list and input-capturing function (unary index). -/
theorem mapIdxWithInput {γ α β : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List α} {f : γ → ℕ → α → β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × (α × ℕ) => f p.1 p.2.2 p.2.1)
      (encPair encIn (encPair encA encUnary)) encB) :
    ComputableInPolyTime (fun x => (list x).mapIdx (f x)) encIn (encList encB) :=
  (mapWithInput (f := fun x p => f x p.2 p.1) ((zipIdx encA).comp hlist) hf).of_enc_eq fun x => by
    simp only [mapIdx_eq_zipIdx_map, Function.comp_def]

private theorem modify_eq_mapIdx {α : Type*} (l : List α) (i : ℕ) (f : α → α) :
    l.modify i f = l.mapIdx fun k a => if k = i then f a else a := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_modify, List.getElem_mapIdx]
    split_ifs <;> first | rfl | omega

/-- `List.modify` at a unary index with an input-capturing update function. -/
theorem listModify_unary {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {idx : γ → ℕ} {f : γ → α → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encPair encIn encA) encA) :
    ComputableInPolyTime (fun x => (list x).modify (idx x) (f x)) encIn (encList encA) := by
  refine (mapIdxWithInput hlist (f := fun x k a => if k = idx x then f x a else a) ?_).of_enc_eq
    fun x => by rw [modify_eq_mapIdx]
  exact ite_decide (unary_eq' (snd _ _ |>.comp (snd _ _)) (hidx.comp (fst _ _)))
    (hf.comp ((fst _ _).prod ((fst _ _).comp (snd _ _))))
    ((fst _ _).comp (snd _ _))

/-- `List.modify` at a binary index with an input-capturing update function. -/
theorem listModify_binary {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {idx : γ → ℕ} {f : γ → α → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encNat)
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encPair encIn encA) encA) :
    ComputableInPolyTime (fun x => (list x).modify (idx x) (f x)) encIn (encList encA) := by
  refine (mapIdxWithInput hlist (f := fun x k a => if k = idx x then f x a else a) ?_).of_enc_eq
    fun x => by rw [modify_eq_mapIdx]
  exact ite_decide
    (binary_eq' (unary_to_binary.comp ((snd _ _).comp (snd _ _))) (hidx.comp (fst _ _)))
    (hf.comp ((fst _ _).prod ((fst _ _).comp (snd _ _))))
    ((fst _ _).comp (snd _ _))

private theorem set_eq_modify {α : Type*} (l : List α) (i : ℕ) (v : α) :
    l.set i v = l.modify i (fun _ => v) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_set, List.getElem_modify]

/-- `List.set` at a unary index. -/
theorem listSet_unary {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {idx : γ → ℕ} {val : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hval : ComputableInPolyTime val encIn encA) :
    ComputableInPolyTime (fun x => (list x).set (idx x) (val x)) encIn (encList encA) :=
  (listModify_unary hlist hidx (hval.comp (fst _ _))).of_enc_eq fun x => by
    rw [set_eq_modify]

/-- `List.set` at a binary index. -/
theorem listSet_binary {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {idx : γ → ℕ} {val : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encNat)
    (hval : ComputableInPolyTime val encIn encA) :
    ComputableInPolyTime (fun x => (list x).set (idx x) (val x)) encIn (encList encA) :=
  (listModify_binary hlist hidx (hval.comp (fst _ _))).of_enc_eq fun x => by
    rw [set_eq_modify]

private theorem filterMap_eq_flatMap {α β : Type*} (l : List α) (f : α → Option β) :
    l.filterMap f = l.flatMap fun a => (f a).elim [] fun b => [b] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap_cons, List.flatMap_cons, ih]
    cases f a <;> simp

/-- `List.filterMap` with an input-capturing partial map. -/
theorem filterMapWithInput {γ α β : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List α} {f : γ → α → Option β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encPair encIn encA) (encOption encB)) :
    ComputableInPolyTime (fun x => (list x).filterMap (f x)) encIn (encList encB) := by
  refine (flatMapWithInput hlist (f := fun x a => (f x a).elim [] fun b => [b]) ?_).of_enc_eq
    fun x => by rw [filterMap_eq_flatMap]
  exact optionElimWithInput hf (const []) ((cons encB).comp ((snd _ _).prod (const [])))

private theorem zipWith_eq_zip_map {α β δ : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → δ) :
    List.zipWith f l₁ l₂ = (l₁.zip l₂).map fun p => f p.1 p.2 := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b t₂ => simp [ih]

/-- `List.zipWith` with an input-capturing binary function. -/
theorem zipWithWithInput {γ α β δ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encD : δ ↪ List Bool}
    {l₁ : γ → List α} {l₂ : γ → List β} {f : γ → α → β → δ}
    (hl₁ : ComputableInPolyTime l₁ encIn (encList encA))
    (hl₂ : ComputableInPolyTime l₂ encIn (encList encB))
    (hf : ComputableInPolyTime (fun p : γ × (α × β) => f p.1 p.2.1 p.2.2)
      (encPair encIn (encPair encA encB)) encD) :
    ComputableInPolyTime (fun x => List.zipWith (f x) (l₁ x) (l₂ x)) encIn (encList encD) :=
  (mapWithInput (f := fun x p => f x p.1 p.2)
    ((zip encA encB).comp (hl₁.prod hl₂)) hf).of_enc_eq fun x => by
    simp only [zipWith_eq_zip_map, Function.comp_def]

private def eraseStep {α : Type*} [BEq α] (a : α) (st : Bool × List α) (x : α) :
    Bool × List α :=
  if !st.1 && (x == a) then (true, st.2) else (st.1, st.2 ++ [x])

private theorem foldl_eraseStep_eq {α : Type*} [BEq α] [LawfulBEq α] (a : α) :
    ∀ (l : List α) (done : Bool) (acc : List α),
      (l.foldl (eraseStep a) (done, acc)).2 =
        acc ++ (if done then l else l.erase a)
  | [], _, acc => by simp
  | x :: t, done, acc => by
    simp only [List.foldl_cons, eraseStep]
    cases done
    · cases h : (x == a)
      · simp [h, foldl_eraseStep_eq, List.append_assoc]
      · have h' : x = a := eq_of_beq h
        subst h'
        simp [foldl_eraseStep_eq]
    · simp [foldl_eraseStep_eq, List.append_assoc]

private theorem foldl_eraseStep_sublist {α : Type*} [BEq α] [LawfulBEq α] (a : α) :
    ∀ (l : List α) (done : Bool) (acc : List α),
      List.Sublist (l.foldl (eraseStep a) (done, acc)).2 (acc ++ l)
  | [], _, acc => by simp
  | x :: t, done, acc => by
    rw [foldl_eraseStep_eq]
    cases done
    · exact List.Sublist.append_left List.erase_sublist acc
    · exact List.Sublist.refl _

/-- One fold step of `List.erase` is computable in polynomial time. -/
private theorem computableInPolyTime_eraseStep {α : Type} [BEq α] [LawfulBEq α]
    {encA : α ↪ List Bool} :
    ComputableInPolyTime
      (fun p : (α × (Bool × List α)) × α => eraseStep p.1.1 p.1.2 p.2)
      (encPair (encPair encA (encPair encBool (encList encA))) encA)
      (encPair encBool (encList encA)) := by
  let _ : DecidableEq α := fun a b =>
    if h : (a == b) = true then isTrue (eq_of_beq h)
    else isFalse (fun heq => h (heq ▸ beq_self_eq_true a))
  unfold eraseStep
  have hcond : ComputableInPolyTime
      (fun p : (α × (Bool × List α)) × α => !p.1.2.1 && (p.2 == p.1.1))
      (encPair (encPair encA (encPair encBool (encList encA))) encA) encBool :=
    bool_and' (bool_not.comp ((fst _ _).comp ((snd _ _).comp (fst _ _))))
      ((decide_eq' (snd _ _) ((fst _ _).comp (fst _ _))).of_enc_eq fun p =>
        congrArg encBool (by by_cases h : p.2 = p.1.1 <;> simp [h]))
  exact ite hcond
    ((const true).prod ((snd _ _).comp ((snd _ _).comp (fst _ _))))
    (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod
      ((listAppend encA).comp (((snd _ _).comp ((snd _ _).comp (fst _ _))).prod
        ((cons encA).comp ((snd _ _).prod (const []))))))

/-- `List.erase` on a computed framed list with a computed element. -/
theorem listEraseWithInput {γ α : Type} [BEq α] [LawfulBEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {elem : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (helem : ComputableInPolyTime elem encIn encA) :
    ComputableInPolyTime (fun x => (list x).erase (elem x)) encIn (encList encA) := by
  let encSt := encPair encBool (encList encA)
  have hB : PolyBounded (fun x => (encIn x).length)
      (fun x => 2 * (encList encA (list x)).length + 8) := by
    obtain ⟨c, d, hcd⟩ := hlist.polyBounded_length.exists_le
    refine PolyBounded.of_forall_le (2 * c + 8) d fun x => ?_
    have h1 := hcd x
    have hpow : 1 ≤ ((encIn x).length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  have hfold : ComputableInPolyTime
      (fun x => (list x).foldl (eraseStep (elem x)) (false, [])) encIn encSt := by
    refine ComputableInPolyTime.foldlWith (encA := encA) (encB := encSt)
      (encL := encList encA) (encP := encA)
      helem hlist (const (false, [])) computableInPolyTime_eraseStep hB fun x i _ => ?_
    have hsub : List.Sublist
        (((list x).take i).foldl (eraseStep (elem x)) (false, [])).2 (list x) := by
      have h1 := foldl_eraseStep_sublist (elem x) ((list x).take i) false []
      simp only [List.nil_append] at h1
      exact h1.trans (List.take_sublist i (list x))
    have hlen : (encList encA
        (((list x).take i).foldl (eraseStep (elem x)) (false, [])).2).length ≤
        (encList encA (list x)).length := length_encList_sublist encA hsub
    simp only [encSt, encPair_apply, List.length_append, length_frame, encBool_apply,
      List.length_singleton]
    omega
  exact ((snd encBool (encList encA)).comp hfold).of_enc_eq fun x => by
    have h := foldl_eraseStep_eq (elem x) (list x) false []
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
    simp only [Function.comp_def, h]

/-- `List.eraseDups` on a computed framed list. -/
theorem eraseDupsWithInput {γ α : Type} [BEq α] [LawfulBEq α]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α}
    (hlist : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x => (list x).eraseDups) encIn (encList encA) := by
  let _ : DecidableEq α := fun a b =>
    if h : (a == b) = true then isTrue (eq_of_beq h)
    else isFalse (fun heq => h (heq ▸ beq_self_eq_true a))
  have hr : ComputableInPolyTime (fun p : (γ × α) × α => p.1.2 == p.2)
      (encPair (encPair encIn encA) encA) encBool :=
    (decide_eq' ((snd _ _).comp (fst _ _)) (snd _ _)).of_enc_eq fun p =>
      congrArg encBool (by by_cases h : p.1.2 = p.2 <;> simp [h])
  exact (eraseDupsByWithInput (r := fun _ a b => a == b) hlist hr).of_enc_eq fun x => by
    simp only [List.eraseDups]

private theorem mapM_option_eq {α β : Type*} (l : List α) (f : α → Option β) :
    l.mapM f = if (l.map f).all Option.isSome then some ((l.map f).filterMap id) else none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.mapM_cons, List.map_cons, List.all_cons, List.filterMap_cons, id_eq]
    cases h : f a with
    | none => simp
    | some b =>
      simp only [Option.isSome_some, Bool.true_and, ih]
      split_ifs <;> simp

/-- `List.mapM` into `Option` with an input-capturing partial map. -/
theorem listMapMWithInput {γ α β : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List α} {f : γ → α → Option β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encPair encIn encA) (encOption encB)) :
    ComputableInPolyTime (fun x => (list x).mapM (f x)) encIn (encOption (encList encB)) := by
  have hmap : ComputableInPolyTime (fun x => (list x).map (f x)) encIn (encList (encOption encB)) :=
    mapWithInput hlist hf
  have hall : ComputableInPolyTime (fun x => ((list x).map (f x)).all Option.isSome)
      encIn encBool :=
    allWithInput hmap (optionIsSome (encB := encB) (snd _ _))
  have hfm : ComputableInPolyTime (fun x => ((list x).map (f x)).filterMap id)
      encIn (encList encB) :=
    filterMapWithInput hmap (snd _ _)
  exact (ite hall ((optionSome (encList encB)).comp hfm) (const none)).of_enc_eq fun x => by
    simp only [mapM_option_eq, Function.comp_def]

/-! ### Multi-parameter loop wrappers -/

/-- `foldlWith` with two captured parameters, avoiding `isDefEq` unfolding of `step` under
`List.foldl`. -/
theorem foldlWith_pair {γ α β π₁ π₂ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encL : List α ↪ List Bool}
    {encP1 : π₁ ↪ List Bool} {encP2 : π₂ ↪ List Bool}
    [ListEncoding encA encL] [SizedListEncoding encA encL]
    {p1 : γ → π₁} {p2 : γ → π₂} {list : γ → List α} {init : γ → β} {step : π₁ → π₂ → β → α → β}
    (hp1 : ComputableInPolyTime p1 encIn encP1)
    (hp2 : ComputableInPolyTime p2 encIn encP2)
    (hlist : ComputableInPolyTime list encIn encL)
    (hinit : ComputableInPolyTime init encIn encB)
    (hstep : ComputableInPolyTime (fun q : ((π₁ × π₂) × β) × α => step q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encP1 encP2) encB) encA) encB)
    {B : γ → ℕ} (hB : PolyBounded (fun x => (encIn x).length) B)
    (hstates : ∀ x, ∀ i ≤ (list x).length,
      (encB (((list x).take i).foldl (step (p1 x) (p2 x)) (init x))).length ≤ B x) :
    ComputableInPolyTime (fun x => (list x).foldl (step (p1 x) (p2 x)) (init x)) encIn encB :=
  ComputableInPolyTime.foldlWith (encP := encPair encP1 encP2)
    (par := fun x => (p1 x, p2 x)) (step := fun p => step p.1 p.2)
    (hp1.prod hp2) hlist hinit hstep hB hstates

/-- `iterateWith` with two captured parameters, avoiding `isDefEq` unfolding of `step` under
`Nat.iterate`. -/
theorem iterateWith_pair {α β π₁ π₂ : Type} {encIn : α ↪ List Bool} {encState : β ↪ List Bool}
    {encP1 : π₁ ↪ List Bool} {encP2 : π₂ ↪ List Bool}
    {p1 : α → π₁} {p2 : α → π₂} {count : α → ℕ} {init : α → β} {step : π₁ → π₂ → β → β}
    (hp1 : ComputableInPolyTime p1 encIn encP1)
    (hp2 : ComputableInPolyTime p2 encIn encP2)
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encState)
    (hstep : ComputableInPolyTime (fun q : (π₁ × π₂) × β => step q.1.1 q.1.2 q.2)
      (encPair (encPair encP1 encP2) encState) encState)
    {bound : α → ℕ} (hbound : PolyBounded (fun x => (encIn x).length) bound)
    (hstates : ∀ x, ∀ i ≤ count x,
      (encState ((step (p1 x) (p2 x))^[i] (init x))).length ≤ bound x) :
    ComputableInPolyTime (fun x => (step (p1 x) (p2 x))^[count x] (init x)) encIn encState :=
  ComputableInPolyTime.iterateWith (encPar := encPair encP1 encP2)
    (par := fun x => (p1 x, p2 x)) (step := fun p => step p.1 p.2)
    (hp1.prod hp2) hcount hinit hstep hbound hstates

/-- `iterateWith` with three captured parameters. -/
theorem iterateWith_triple {α β π₁ π₂ π₃ : Type} {encIn : α ↪ List Bool}
    {encState : β ↪ List Bool}
    {encP1 : π₁ ↪ List Bool} {encP2 : π₂ ↪ List Bool} {encP3 : π₃ ↪ List Bool}
    {p1 : α → π₁} {p2 : α → π₂} {p3 : α → π₃} {count : α → ℕ} {init : α → β}
    {step : π₁ → π₂ → π₃ → β → β}
    (hp1 : ComputableInPolyTime p1 encIn encP1)
    (hp2 : ComputableInPolyTime p2 encIn encP2)
    (hp3 : ComputableInPolyTime p3 encIn encP3)
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encState)
    (hstep : ComputableInPolyTime (fun q : ((π₁ × π₂) × π₃) × β => step q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encP1 encP2) encP3) encState) encState)
    {bound : α → ℕ} (hbound : PolyBounded (fun x => (encIn x).length) bound)
    (hstates : ∀ x, ∀ i ≤ count x,
      (encState ((step (p1 x) (p2 x) (p3 x))^[i] (init x))).length ≤ bound x) :
    ComputableInPolyTime (fun x => (step (p1 x) (p2 x) (p3 x))^[count x] (init x))
      encIn encState :=
  ComputableInPolyTime.iterateWith (encPar := encPair (encPair encP1 encP2) encP3)
    (par := fun x => ((p1 x, p2 x), p3 x)) (step := fun p => step p.1.1 p.1.2 p.2)
    ((hp1.prod hp2).prod hp3) hcount hinit hstep hbound hstates

/-- `iterateWith` with four captured parameters. -/
theorem iterateWith_quad {α β π₁ π₂ π₃ π₄ : Type} {encIn : α ↪ List Bool}
    {encState : β ↪ List Bool}
    {encP1 : π₁ ↪ List Bool} {encP2 : π₂ ↪ List Bool}
    {encP3 : π₃ ↪ List Bool} {encP4 : π₄ ↪ List Bool}
    {p1 : α → π₁} {p2 : α → π₂} {p3 : α → π₃} {p4 : α → π₄} {count : α → ℕ} {init : α → β}
    {step : π₁ → π₂ → π₃ → π₄ → β → β}
    (hp1 : ComputableInPolyTime p1 encIn encP1)
    (hp2 : ComputableInPolyTime p2 encIn encP2)
    (hp3 : ComputableInPolyTime p3 encIn encP3)
    (hp4 : ComputableInPolyTime p4 encIn encP4)
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encState)
    (hstep : ComputableInPolyTime
      (fun q : (((π₁ × π₂) × π₃) × π₄) × β => step q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encP1 encP2) encP3) encP4) encState) encState)
    {bound : α → ℕ} (hbound : PolyBounded (fun x => (encIn x).length) bound)
    (hstates : ∀ x, ∀ i ≤ count x,
      (encState ((step (p1 x) (p2 x) (p3 x) (p4 x))^[i] (init x))).length ≤ bound x) :
    ComputableInPolyTime (fun x => (step (p1 x) (p2 x) (p3 x) (p4 x))^[count x] (init x))
      encIn encState :=
  ComputableInPolyTime.iterateWith (encPar := encPair (encPair (encPair encP1 encP2) encP3) encP4)
    (par := fun x => (((p1 x, p2 x), p3 x), p4 x))
    (step := fun p => step p.1.1.1 p.1.1.2 p.1.2 p.2)
    (((hp1.prod hp2).prod hp3).prod hp4) hcount hinit hstep hbound hstates

end Papers.arxiv_2608_30945.PolyTime

end
