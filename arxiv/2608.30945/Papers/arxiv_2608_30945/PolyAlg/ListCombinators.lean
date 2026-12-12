/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2608_30945.Algorithm.GraphOps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Data.List.GetD

/-!
# Additional polynomial-time combinators and list bounds for `GLPartition`

This file supplements `Papers.arxiv_2608_30945.PolyTime.Combinators` with list membership/sublist
lemmas used in the `GLState` and `GLWState` reachability invariants, `List.eraseIdx` and
`List.findIdx?` certificates, `Option.bind`, binary `List.range`, and multi-argument composition
wrappers that keep pair projections beta-reduced.
-/

public section

namespace Papers.arxiv_2608_30945.PolyTime

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Encoding-length and list bounds -/

/-- Binary encoding length is at most `n + 1`. -/
theorem length_encNat_le_add_one (n : ℕ) : (encNat n).length ≤ n + 1 := by
  have h := length_encNat_le_log2 (j := n) (N := n) le_rfl
  exact h.trans (Nat.add_le_add_right (Nat.log2_le_self n) 1)

/-- Removing duplicates from a list never increases its length. -/
theorem length_eraseDups_le {α : Type*} [BEq α] : ∀ l : List α, l.eraseDups.length ≤ l.length
  | [] => by simp only [List.eraseDups_nil, List.length_nil, le_refl]
  | a :: as => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have h1 := length_eraseDups_le (as.filter fun b => !b == a)
    have h2 := List.length_filter_le (fun b => !b == a) as
    omega
termination_by l => l.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Any element returned by `List.getD` is either the default or a member of the list. -/
theorem getD_eq_or_mem {α : Type*} (l : List α) (i : ℕ) (d : α) :
    l.getD i d = d ∨ l.getD i d ∈ l := by
  by_cases hi : i < l.length
  · right
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  · left
    exact List.getD_eq_default _ _ (Nat.le_of_not_lt hi)

/-- Any element returned by `List.headD` is either the default or a member of the list. -/
theorem headD_eq_or_mem {α : Type*} (l : List α) (d : α) :
    l.headD d = d ∨ l.headD d ∈ l := by
  cases l with
  | nil => left; rfl
  | cons a _ => right; simp only [List.headD_cons, List.mem_cons, true_or]

/-- Every element of `l.set i x` is either `x` or an element of `l`. -/
theorem mem_set_or {α : Type*} {l : List α} {i : ℕ} {x y : α} (hy : y ∈ l.set i x) :
    y = x ∨ y ∈ l := by
  rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
  rw [List.length_set] at hj
  by_cases hij : i = j
  · left; simp only [List.getElem_set, hij, ↓reduceIte]
  · right
    simp only [List.getElem_set, hij, ↓reduceIte]
    exact List.getElem_mem hj

/-- Every element of `l.modify i f` is either an element of `l` or `f a` for some `a ∈ l`. -/
theorem mem_modify_or {α : Type*} {l : List α} {i : ℕ} {f : α → α} {y : α}
    (hy : y ∈ l.modify i f) : y ∈ l ∨ ∃ a ∈ l, y = f a := by
  rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
  have hj' : j < l.length := by rw [List.length_modify] at hj; exact hj
  by_cases hij : i = j
  · subst hij
    right
    exact ⟨l[i], List.getElem_mem hj', by simp only [List.getElem_modify, ↓reduceIte]⟩
  · left
    simp only [List.getElem_modify, hij, ↓reduceIte]
    exact List.getElem_mem hj'

/-- `((l₁.zip l₂).filter p).map Prod.fst` is a sublist of `l₁`. -/
theorem map_fst_filter_zip_sublist {α β : Type*} (l₁ : List α) (l₂ : List β)
    (p : α × β → Bool) : (((l₁.zip l₂).filter p).map Prod.fst).Sublist l₁ := by
  induction l₁ generalizing l₂ with
  | nil => simp only [List.zip_nil_left, List.filter_nil, List.map_nil, List.Sublist.refl]
  | cons a as ih =>
    cases l₂ with
    | nil => simp only [List.zip_nil_right, List.filter_nil, List.map_nil, List.nil_sublist]
    | cons b bs =>
      simp only [List.zip_cons_cons, List.filter_cons]
      cases p (a, b)
      · exact List.Sublist.cons a (ih bs)
      · exact List.Sublist.cons_cons a (ih bs)

/-- `((l₁.zip l₂).filter p).map Prod.snd` is a sublist of `l₂`. -/
theorem map_snd_filter_zip_sublist {α β : Type*} (l₁ : List α) (l₂ : List β)
    (p : α × β → Bool) : (((l₁.zip l₂).filter p).map Prod.snd).Sublist l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp only [List.zip_nil_left, List.filter_nil, List.map_nil, List.nil_sublist]
  | cons a as ih =>
    cases l₂ with
    | nil => simp only [List.zip_nil_right, List.filter_nil, List.map_nil, List.Sublist.refl]
    | cons b bs =>
      simp only [List.zip_cons_cons, List.filter_cons]
      cases p (a, b)
      · exact List.Sublist.cons b (ih bs)
      · exact List.Sublist.cons_cons b (ih bs)

/-- Every pair `(p, t)` returned by `Algorithm.terminalMatching adj ps ts` has `t ∈ ts`. -/
theorem snd_mem_of_terminalMatching_eq_some {adj : List (List ℕ)} {ps ts : List ℕ}
    {M : List (ℕ × ℕ)} (hM : Algorithm.terminalMatching adj ps ts = some M) :
    ∀ pt ∈ M, pt.2 ∈ ts := by
  unfold Algorithm.terminalMatching at hM
  dsimp only at hM
  generalize hf :
      (fun t : ℕ =>
        (ps.find? fun p =>
          decide (0 < MaxFlow.flowOn
            (MaxFlow.matrixOfArcs (adj.length + 2)
              (ps.map (fun p => (adj.length, p, 1)) ++
                ps.flatMap (fun p => ((adj.getD p []).filter (· ∈ ts)).map fun t => (p, t, 1)) ++
                ts.map (fun t => (t, adj.length + 1, 1))))
            (MaxFlow.maxFlowResidual
              (MaxFlow.matrixOfArcs (adj.length + 2)
                (ps.map (fun p => (adj.length, p, 1)) ++
                  ps.flatMap (fun p => ((adj.getD p []).filter (· ∈ ts)).map fun t => (p, t, 1)) ++
                  ts.map (fun t => (t, adj.length + 1, 1))))
              adj.length (adj.length + 1))
            p t)).map (·, t)) = f
  rw [hf] at hM
  have hspec : ∀ (t : ℕ) (pt : ℕ × ℕ), f t = some pt → pt.2 = t := by
    intro t pt hft
    rw [← hf] at hft
    rcases Option.map_eq_some_iff.mp hft with ⟨p, _, rfl⟩
    rfl
  clear hf
  induction ts generalizing M with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hM
    subst hM
    intro pt hpt
    cases hpt
  | cons t ts ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hM
    rcases hM with ⟨pt₀, hpt₀, rest, hrest, rfl⟩
    intro pt hpt
    simp only [List.mem_cons] at hpt ⊢
    rcases hpt with rfl | hpt
    · exact Or.inl (hspec t pt hpt₀)
    · exact Or.inr (ih hrest pt hpt)

/-! ### Composition and list/option polynomial-time combinators -/

/-- Transfer a polynomial-time certificate along pointwise equality without unfolding `encOut`. -/
theorem of_fun_eq {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

/-- Composition written as `fun x => g (f x)` rather than `g ∘ f`. -/
theorem comp' {α β γ : Type*} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {g : β → γ} {f : α → β}
    (hg : ComputableInPolyTime g encB encC) (hf : ComputableInPolyTime f encA encB) :
    ComputableInPolyTime (fun x => g (f x)) encA encC :=
  hg.comp hf

/-- Two-argument composition without residual pair projections. -/
theorem comp2 {α β₁ β₂ γ : Type} {eα : α ↪ List Bool} {e₁ : β₁ ↪ List Bool}
    {e₂ : β₂ ↪ List Bool} {eγ : γ ↪ List Bool} {h : β₁ → β₂ → γ}
    {f₁ : α → β₁} {f₂ : α → β₂}
    (hh : ComputableInPolyTime (fun p : β₁ × β₂ => h p.1 p.2) (encPair e₁ e₂) eγ)
    (hf₁ : ComputableInPolyTime f₁ eα e₁) (hf₂ : ComputableInPolyTime f₂ eα e₂) :
    ComputableInPolyTime (fun x => h (f₁ x) (f₂ x)) eα eγ :=
  of_fun_eq (hh.comp (hf₁.prod hf₂)) fun _ => rfl

/-- Three-argument composition with right-associated pairs. -/
theorem comp3 {α β₁ β₂ β₃ γ : Type} {eα : α ↪ List Bool} {e₁ : β₁ ↪ List Bool}
    {e₂ : β₂ ↪ List Bool} {e₃ : β₃ ↪ List Bool} {eγ : γ ↪ List Bool}
    {h : β₁ → β₂ → β₃ → γ} {f₁ : α → β₁} {f₂ : α → β₂} {f₃ : α → β₃}
    (hh : ComputableInPolyTime (fun p : β₁ × β₂ × β₃ => h p.1 p.2.1 p.2.2)
      (encPair e₁ (encPair e₂ e₃)) eγ)
    (hf₁ : ComputableInPolyTime f₁ eα e₁) (hf₂ : ComputableInPolyTime f₂ eα e₂)
    (hf₃ : ComputableInPolyTime f₃ eα e₃) :
    ComputableInPolyTime (fun x => h (f₁ x) (f₂ x) (f₃ x)) eα eγ :=
  of_fun_eq (hh.comp (hf₁.prod (hf₂.prod hf₃))) fun _ => rfl

/-- Four-argument composition with right-associated pairs. -/
theorem comp4 {α β₁ β₂ β₃ β₄ γ : Type} {eα : α ↪ List Bool} {e₁ : β₁ ↪ List Bool}
    {e₂ : β₂ ↪ List Bool} {e₃ : β₃ ↪ List Bool} {e₄ : β₄ ↪ List Bool} {eγ : γ ↪ List Bool}
    {h : β₁ → β₂ → β₃ → β₄ → γ} {f₁ : α → β₁} {f₂ : α → β₂} {f₃ : α → β₃} {f₄ : α → β₄}
    (hh : ComputableInPolyTime (fun p : β₁ × β₂ × β₃ × β₄ => h p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair e₁ (encPair e₂ (encPair e₃ e₄))) eγ)
    (hf₁ : ComputableInPolyTime f₁ eα e₁) (hf₂ : ComputableInPolyTime f₂ eα e₂)
    (hf₃ : ComputableInPolyTime f₃ eα e₃) (hf₄ : ComputableInPolyTime f₄ eα e₄) :
    ComputableInPolyTime (fun x => h (f₁ x) (f₂ x) (f₃ x) (f₄ x)) eα eγ :=
  of_fun_eq (hh.comp (hf₁.prod (hf₂.prod (hf₃.prod hf₄)))) fun _ => rfl

/-- Three-argument composition with left-associated pairs (matching `PolyTime/`). -/
theorem comp3L {α β₁ β₂ β₃ γ : Type} {eα : α ↪ List Bool} {e₁ : β₁ ↪ List Bool}
    {e₂ : β₂ ↪ List Bool} {e₃ : β₃ ↪ List Bool} {eγ : γ ↪ List Bool}
    {h : β₁ → β₂ → β₃ → γ} {f₁ : α → β₁} {f₂ : α → β₂} {f₃ : α → β₃}
    (hh : ComputableInPolyTime (fun p : (β₁ × β₂) × β₃ => h p.1.1 p.1.2 p.2)
      (encPair (encPair e₁ e₂) e₃) eγ)
    (hf₁ : ComputableInPolyTime f₁ eα e₁) (hf₂ : ComputableInPolyTime f₂ eα e₂)
    (hf₃ : ComputableInPolyTime f₃ eα e₃) :
    ComputableInPolyTime (fun x => h (f₁ x) (f₂ x) (f₃ x)) eα eγ :=
  of_fun_eq (hh.comp ((hf₁.prod hf₂).prod hf₃)) fun _ => rfl

/-- Four-argument composition with left-associated pairs (matching `PolyTime/`). -/
theorem comp4L {α β₁ β₂ β₃ β₄ γ : Type} {eα : α ↪ List Bool} {e₁ : β₁ ↪ List Bool}
    {e₂ : β₂ ↪ List Bool} {e₃ : β₃ ↪ List Bool} {e₄ : β₄ ↪ List Bool} {eγ : γ ↪ List Bool}
    {h : β₁ → β₂ → β₃ → β₄ → γ} {f₁ : α → β₁} {f₂ : α → β₂} {f₃ : α → β₃} {f₄ : α → β₄}
    (hh : ComputableInPolyTime (fun p : ((β₁ × β₂) × β₃) × β₄ => h p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair e₁ e₂) e₃) e₄) eγ)
    (hf₁ : ComputableInPolyTime f₁ eα e₁) (hf₂ : ComputableInPolyTime f₂ eα e₂)
    (hf₃ : ComputableInPolyTime f₃ eα e₃) (hf₄ : ComputableInPolyTime f₄ eα e₄) :
    ComputableInPolyTime (fun x => h (f₁ x) (f₂ x) (f₃ x) (f₄ x)) eα eγ :=
  of_fun_eq (hh.comp (((hf₁.prod hf₂).prod hf₃).prod hf₄)) fun _ => rfl

/-- Five-argument composition with left-associated pairs (matching `PolyTime/`). -/
theorem comp5L {α β₁ β₂ β₃ β₄ β₅ γ : Type} {eα : α ↪ List Bool} {e₁ : β₁ ↪ List Bool}
    {e₂ : β₂ ↪ List Bool} {e₃ : β₃ ↪ List Bool} {e₄ : β₄ ↪ List Bool}
    {e₅ : β₅ ↪ List Bool} {eγ : γ ↪ List Bool}
    {h : β₁ → β₂ → β₃ → β₄ → β₅ → γ}
    {f₁ : α → β₁} {f₂ : α → β₂} {f₃ : α → β₃} {f₄ : α → β₄} {f₅ : α → β₅}
    (hh : ComputableInPolyTime
      (fun p : (((β₁ × β₂) × β₃) × β₄) × β₅ => h p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair e₁ e₂) e₃) e₄) e₅) eγ)
    (hf₁ : ComputableInPolyTime f₁ eα e₁) (hf₂ : ComputableInPolyTime f₂ eα e₂)
    (hf₃ : ComputableInPolyTime f₃ eα e₃) (hf₄ : ComputableInPolyTime f₄ eα e₄)
    (hf₅ : ComputableInPolyTime f₅ eα e₅) :
    ComputableInPolyTime (fun x => h (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x)) eα eγ :=
  of_fun_eq (hh.comp ((((hf₁.prod hf₂).prod hf₃).prod hf₄).prod hf₅)) fun _ => rfl

/-- `List.eraseIdx` equals `l.take i ++ l.drop (i + 1)` for all indices `i`. -/
private theorem eraseIdx_eq_take_append_drop {α : Type*} (l : List α) (i : ℕ) :
    l.eraseIdx i = l.take i ++ l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp only [List.eraseIdx_nil, List.take_nil, List.drop_nil, List.append_nil]
  | cons a as ih =>
    cases i with
    | zero => simp only [List.eraseIdx_cons_zero, List.take_zero, List.drop_succ_cons,
        List.drop_zero, List.nil_append]
    | succ i =>
      simp only [List.eraseIdx_cons_succ, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append, ih]

/-- `List.eraseIdx` at a unary index is computable in polynomial time. -/
theorem listEraseIdx_unary {γ α : Type} {encIn : γ ↪ List Bool} (encA : α ↪ List Bool)
    {list : γ → List α} {idx : γ → ℕ}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => (list x).eraseIdx (idx x)) encIn (encList encA) := by
  have htake : ComputableInPolyTime (fun x => (list x).take (idx x)) encIn (encList encA) :=
    listTakeWithInput hlist hidx
  have hsucc : ComputableInPolyTime (fun x => idx x + 1) encIn encUnary :=
    unary_add' hidx (const 1)
  have hdrop : ComputableInPolyTime (fun x => (list x).drop (idx x + 1)) encIn (encList encA) :=
    (dropUnary (encA := encA)).comp (hlist.prod hsucc)
  have happ : ComputableInPolyTime
      (fun x => (list x).take (idx x) ++ (list x).drop (idx x + 1)) encIn (encList encA) :=
    (listAppend encA).comp (htake.prod hdrop)
  exact of_fun_eq happ fun x => eraseIdx_eq_take_append_drop (list x) (idx x)

/-- `List.findIdx?` equals searching `List.zipIdx` and projecting the index. -/
private theorem findIdx?_eq_zipIdx_find? {α : Type*} (l : List α) (p : α → Bool) :
    l.findIdx? p = (l.zipIdx.find? fun q => p q.1).map Prod.snd := by
  suffices ∀ (k : ℕ),
      (l.findIdx? p).map (· + k) = ((l.zipIdx k).find? fun q => p q.1).map Prod.snd by
    have h := this 0
    cases hfind : l.findIdx? p with
    | none => rw [hfind, Option.map_none] at h; exact h
    | some idx => rw [hfind, Option.map_some, Nat.add_zero] at h; exact h
  induction l with
  | nil =>
    intro k
    simp only [List.findIdx?_nil, Option.map_none, List.zipIdx_nil, List.find?_nil]
  | cons a as ih =>
    intro k
    simp only [List.findIdx?_cons, List.zipIdx_cons, List.find?_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_map]
      rw [← ih (k + 1)]
      cases as.findIdx? p <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq, Function.comp_apply]
      omega
    · simp only [↓reduceIte, Option.map_some, Nat.zero_add]

/-- `List.findIdx?` on a framed list returns a unary optional index in polynomial time. -/
theorem listFindIdx?_withInput {γ α : Type} {encIn : γ ↪ List Bool} (encA : α ↪ List Bool)
    {list : γ → List α} {p : γ → α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hp : ComputableInPolyTime (fun q : γ × α => p q.1 q.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).findIdx? (p x)) encIn (encOption encUnary) := by
  have hzip : ComputableInPolyTime (fun x => (list x).zipIdx) encIn
      (encList (encPair encA encUnary)) := (zipIdx encA).comp hlist
  have hpred : ComputableInPolyTime (fun q : γ × (α × ℕ) => p q.1 q.2.1)
      (encPair encIn (encPair encA encUnary)) encBool :=
    hp.comp ((fst encIn _).prod (snd encIn _).fst')
  have hfind : ComputableInPolyTime (fun x => (list x).zipIdx.find? fun q => p x q.1)
      encIn (encOption (encPair encA encUnary)) :=
    findWithInput hzip hpred
  have hmap : ComputableInPolyTime
      (fun x => ((list x).zipIdx.find? fun q => p x q.1).map Prod.snd)
      encIn (encOption encUnary) :=
    ComputableInPolyTime.optionMapWithInput hfind (snd encIn (encPair encA encUnary)).snd'
  exact of_fun_eq hmap fun x => findIdx?_eq_zipIdx_find? (list x) (p x)

/-- `Option.bind` with a captured input is computable in polynomial time. -/
theorem optionBindWithInput {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {value : α → Option β} {f : α → β → Option γ}
    (hvalue : ComputableInPolyTime value encA (encOption encB))
    (hf : ComputableInPolyTime (fun p : α × β => f p.1 p.2) (encPair encA encB) (encOption encC)) :
    ComputableInPolyTime (fun a => (value a).bind (f a)) encA (encOption encC) := by
  have h := optionElimWithInput hvalue (const none) hf
  exact of_fun_eq h fun a => by cases value a <;> rfl

/-- `List.range` from a unary length to a binary-encoded list of natural numbers is computable in
polynomial time. -/
theorem range_binary : ComputableInPolyTime List.range encUnary (encList encNat) := by
  have h : ComputableInPolyTime (fun n : ℕ => (List.range n).map id) encUnary (encList encNat) :=
    mapWithInput range (unary_to_binary.comp (snd encUnary encUnary))
  exact of_fun_eq h fun n => (List.map_id (List.range n)).symm

/-- Computing `List.range (n x)` in binary from a unary count `n x` is polynomial-time. -/
theorem range_binary_withInput {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (n x)) encIn (encList encNat) :=
  comp' range_binary hn

/-- Testing emptiness of a framed list via `decide (l = [])`. -/
theorem decide_list_eq_nil {γ α : Type} {encIn : γ ↪ List Bool} (encA : α ↪ List Bool)
    {list : γ → List α} (hlist : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x => decide (list x = [])) encIn encBool := by
  have h : ComputableInPolyTime (fun x => (list x).isEmpty) encIn encBool :=
    (listIsEmpty' encA).comp hlist
  exact of_fun_eq h fun x => by cases list x <;> rfl

end Papers.arxiv_2608_30945.PolyTime

end
