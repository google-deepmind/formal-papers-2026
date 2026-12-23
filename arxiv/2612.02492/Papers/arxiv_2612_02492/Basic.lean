module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinping Su, "Every finite p-group is a
   Cerny group", arXiv:2612.02492 (v1), https://arxiv.org/abs/2612.02492. Original paper
   copyright (c) 2026 Xinping Su, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Automata, inverse images, translation words and the directed diameter

This module fixes the automaton vocabulary of Section 2 of `arXiv:2612.02492v1`.

* An automaton on a state type `Q` with alphabet `K` is a map `δ : K → Q → Q`; there is no
  finiteness or other restriction on the alphabet, so arbitrary adjoined transformations are
  allowed.
* `run δ w x` is the state `xw` reached by reading the word `w : List K` from `x`, from left to
  right.
* `pre δ w S` is the inverse image `w⁻¹(S) = {x : xw ∈ S}` of a finite set of states.
* `IsResetWord δ w` says that `w` sends all states to one state; `IsSynchronizing δ` says that a
  reset word exists.
* For a group `G` acting on itself, `IsTransLetter δ A c` says that the letter `c` acts as a left
  translation `x ↦ a * x` by an element `a ∈ A`, and `HasTransWord δ A D g` says that some word
  of length at most `D` over such letters acts as left multiplication by `g`.
* `transDiam δ A` is the number `D` of the paper: the maximum over `g ∈ G` of the least length of
  a word over the translation letters acting as left multiplication by `g`.

## Main declarations

- `run`, `pre`, `run_append`, `pre_append`, `mem_pre`
- `IsResetWord`, `IsSynchronizing`
- `IsTransLetter`, `HasTransWord`, `transDiam`, `hasTransWord_transDiam`, `transDiam_le`
-/

public section

namespace Papers.arxiv_2612_02492

variable {Q K : Type*}

/-- The state `xw` reached from `x` by reading the word `w`, from left to right. -/
@[expose] def run (δ : K → Q → Q) : List K → Q → Q
  | [], x => x
  | c :: w, x => run δ w (δ c x)

@[simp] theorem run_nil (δ : K → Q → Q) (x : Q) : run δ [] x = x := rfl

@[simp] theorem run_cons (δ : K → Q → Q) (c : K) (w : List K) (x : Q) :
    run δ (c :: w) x = run δ w (δ c x) := rfl

theorem run_append (δ : K → Q → Q) (u w : List K) (x : Q) :
    run δ (u ++ w) x = run δ w (run δ u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons c u ih => exact ih (δ c x)

theorem run_concat (δ : K → Q → Q) (u : List K) (c : K) (x : Q) :
    run δ (u ++ [c]) x = δ c (run δ u x) := by
  rw [run_append, run_cons, run_nil]

/-- A word is a reset word if it sends all states to one state. -/
@[expose] def IsResetWord (δ : K → Q → Q) (w : List K) : Prop :=
  ∃ y, ∀ x, run δ w x = y

/-- An automaton is synchronizing if it has a reset word. -/
@[expose] def IsSynchronizing (δ : K → Q → Q) : Prop :=
  ∃ w, IsResetWord δ w

theorem run_injective {δ : K → Q → Q} (h : ∀ c, Function.Injective (δ c)) (w : List K) :
    Function.Injective (run δ w) := by
  induction w with
  | nil => exact fun _ _ hxy => hxy
  | cons c w ih => exact fun _ _ hxy => h c (ih hxy)

/-- A synchronizing automaton with at least two states has a singular letter, i.e. a letter
that is not injective. -/
theorem exists_not_injective [Nontrivial Q] {δ : K → Q → Q} (h : IsSynchronizing δ) :
    ∃ b, ¬ Function.Injective (δ b) := by
  by_contra hall
  push Not at hall
  obtain ⟨w, y, hy⟩ := h
  obtain ⟨x, x', hne⟩ := exists_pair_ne Q
  exact hne (run_injective hall w ((hy x).trans (hy x').symm))

section Pre

variable [Fintype Q] [DecidableEq Q]

/-- The inverse image `w⁻¹(S) = {x : xw ∈ S}` of a set of states under a word. -/
@[expose] def pre (δ : K → Q → Q) (w : List K) (S : Finset Q) : Finset Q :=
  Finset.univ.filter fun x => run δ w x ∈ S

@[simp] theorem mem_pre (δ : K → Q → Q) (w : List K) (S : Finset Q) (x : Q) :
    x ∈ pre δ w S ↔ run δ w x ∈ S := by
  simp [pre]

@[simp] theorem pre_nil (δ : K → Q → Q) (S : Finset Q) : pre δ [] S = S := by
  ext x
  simp

/-- Inverse images compose: `(uw)⁻¹(S) = u⁻¹(w⁻¹(S))`. -/
theorem pre_append (δ : K → Q → Q) (u w : List K) (S : Finset Q) :
    pre δ (u ++ w) S = pre δ u (pre δ w S) := by
  ext x
  simp [run_append]

end Pre

section Group

variable {G : Type*} [Group G]

/-- The letter `c` acts as the left translation `x ↦ a * x` for some `a ∈ A`. -/
@[expose] def IsTransLetter (δ : K → G → G) (A : Set G) (c : K) : Prop :=
  ∃ a ∈ A, ∀ x, δ c x = a * x

/-- Some word of length at most `D` over the translation letters acts as left multiplication
by `g`. -/
@[expose] def HasTransWord (δ : K → G → G) (A : Set G) (D : ℕ) (g : G) : Prop :=
  ∃ w : List K, (∀ c ∈ w, IsTransLetter δ A c) ∧ w.length ≤ D ∧ ∀ x, run δ w x = g * x

/-- The directed diameter `D`: the maximum, over `g`, of the least length of a word over the
translation letters acting as left multiplication by `g`. It is the least `D` such that every
`g` has such a word of length at most `D`. -/
@[expose] noncomputable def transDiam (δ : K → G → G) (A : Set G) : ℕ :=
  sInf {D | ∀ g : G, HasTransWord δ A D g}

variable {δ : K → G → G} {A : Set G}

theorem HasTransWord.mono {D D' : ℕ} {g : G} (h : HasTransWord δ A D g) (hD : D ≤ D') :
    HasTransWord δ A D' g := by
  obtain ⟨w, hw, hlen, hact⟩ := h
  exact ⟨w, hw, hlen.trans hD, hact⟩

theorem hasTransWord_one : HasTransWord δ A 0 (1 : G) :=
  ⟨[], by simp, le_rfl, by simp⟩

/-- Concatenating translation words multiplies the group elements (first `g'`, then `g`). -/
theorem HasTransWord.mul {D D' : ℕ} {g g' : G} (h : HasTransWord δ A D g)
    (h' : HasTransWord δ A D' g') : HasTransWord δ A (D + D') (g * g') := by
  obtain ⟨w, hw, hlen, hact⟩ := h
  obtain ⟨w', hw', hlen', hact'⟩ := h'
  refine ⟨w' ++ w, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hw' c hc
    · exact hw c hc
  · rw [List.length_append]
    omega
  · intro x
    rw [run_append, hact', hact, mul_assoc]

theorem hasTransWord_of_mem (hletter : ∀ a ∈ A, ∃ c, ∀ x, δ c x = a * x) {a : G}
    (ha : a ∈ A) : HasTransWord δ A 1 a := by
  obtain ⟨c, hc⟩ := hletter a ha
  exact ⟨[c], by simpa using ⟨a, ha, hc⟩, le_rfl, by simpa using hc⟩

theorem hasTransWord_pow (hletter : ∀ a ∈ A, ∃ c, ∀ x, δ c x = a * x) {a : G}
    (ha : a ∈ A) (j : ℕ) : HasTransWord δ A j (a ^ j) := by
  induction j with
  | zero => simpa using (hasTransWord_one (δ := δ) (A := A))
  | succ j ih =>
    rw [pow_succ', add_comm]
    exact (hasTransWord_of_mem hletter ha).mul ih

/-- A word over translation letters acts as left multiplication by some group element. -/
theorem exists_mul_of_transLetters {w : List K} (hw : ∀ c ∈ w, IsTransLetter δ A c) :
    ∃ g : G, ∀ x, run δ w x = g * x := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨1, by simp⟩
  | append_singleton w c ih =>
    obtain ⟨g, hg⟩ := ih fun d hd => hw d (List.mem_append_left _ hd)
    obtain ⟨a, -, ha⟩ := hw c (by simp)
    exact ⟨a * g, fun x => by rw [run_concat, hg, ha, mul_assoc]⟩

theorem hasTransWord_transDiam (h : ∃ D, ∀ g : G, HasTransWord δ A D g) (g : G) :
    HasTransWord δ A (transDiam δ A) g :=
  Nat.sInf_mem (s := {D | ∀ g : G, HasTransWord δ A D g}) h g

theorem transDiam_le {D : ℕ} (h : ∀ g : G, HasTransWord δ A D g) : transDiam δ A ≤ D :=
  Nat.sInf_le h

end Group

end Papers.arxiv_2612_02492
