/-
Copyright (c) 2026 zeworman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: zeworman
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-assisted Lean 4 formalization) from: Gabriel Nivasch, Lior Shiboli,
   "A simple and full proof of termination of Buchholz hydras", arXiv:2612.29269 (v1),
   https://arxiv.org/abs/2612.29269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Mathlib.Data.Nat.Notation

/-!
# Definitions for Buchholz Hydras (arXiv:2612.29269v1)

Released under Apache 2.0 license as described in the file LICENSE.

Formalization of definitions from:
  Gabriel Nivasch and Lior Shiboli,
  "A simple and full proof of termination of Buchholz hydras" (2026),
  arXiv:2612.29269v1, licensed under CC-BY-4.0
  (https://creativecommons.org/licenses/by/4.0/).

This module defines labels in `ω + 1`, labeled rooted trees (`Tree`) and forests
(`Hydra`), proper hydras `ℋ_a`, the standard Buchholz step relation
(`BuchholzStep`), the level-`n` special moves (`LevelStep`) used in Section 2,
Okada's restricted step relation (`OkadaStep`) used in Section 3, and concrete
non-vacuity witnesses for each rule case.
-/

namespace Papers.arxiv_2612_29269

@[expose] public section

/-- Node labels in `ω + 1 = {0, 1, 2, ...} ∪ {ω}`. -/
inductive Label : Type
  | fin : ℕ → Label
  | omega : Label
  deriving DecidableEq, Repr, Inhabited

/-- Less-than-or-equal order on `ω + 1`. -/
def Label.le : Label → Label → Prop
  | .fin a, .fin b => a ≤ b
  | .fin _, .omega => True
  | .omega, .fin _ => False
  | .omega, .omega => True

/-- Strict order on `ω + 1`. -/
def Label.lt : Label → Label → Prop
  | .fin a, .fin b => a < b
  | .fin _, .omega => True
  | .omega, .fin _ => False
  | .omega, .omega => False

instance : LE Label := ⟨Label.le⟩
instance : LT Label := ⟨Label.lt⟩

instance (a b : Label) : Decidable (a ≤ b) :=
  match a, b with
  | .fin x, .fin y => inferInstanceAs (Decidable (x ≤ y))
  | .fin _, .omega => isTrue trivial
  | .omega, .fin _ => isFalse id
  | .omega, .omega => isTrue trivial

instance (a b : Label) : Decidable (a < b) :=
  match a, b with
  | .fin x, .fin y => inferInstanceAs (Decidable (x < y))
  | .fin _, .omega => isTrue trivial
  | .omega, .fin _ => isFalse id
  | .omega, .omega => isFalse id

@[simp] theorem Label.fin_le_fin {a b : ℕ} : Label.fin a ≤ Label.fin b ↔ a ≤ b := Iff.rfl
@[simp] theorem Label.fin_lt_fin {a b : ℕ} : Label.fin a < Label.fin b ↔ a < b := Iff.rfl
@[simp] theorem Label.fin_le_omega {a : ℕ} : Label.fin a ≤ Label.omega := trivial
@[simp] theorem Label.fin_lt_omega {a : ℕ} : Label.fin a < Label.omega := trivial
@[simp] theorem Label.omega_le_omega : Label.omega ≤ Label.omega := trivial
@[simp] theorem Label.not_omega_le_fin {a : ℕ} : ¬ (Label.omega ≤ Label.fin a) := id
@[simp] theorem Label.not_omega_lt_fin {a : ℕ} : ¬ (Label.omega < Label.fin a) := id
@[simp] theorem Label.not_omega_lt_omega : ¬ (Label.omega < Label.omega) := id

theorem Label.le_refl (a : Label) : a ≤ a := by
  cases a <;> simp

theorem Label.le_trans {a b c : Label} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;> simp_all
  omega

theorem Label.lt_of_lt_of_le {a b c : Label} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  cases a <;> cases b <;> cases c <;> simp_all; omega

theorem Label.le_of_lt {a b : Label} (h : a < b) : a ≤ b := by
  cases a <;> cases b <;> simp_all; omega

theorem Label.lt_or_le (a b : Label) : a < b ∨ b ≤ a := by
  cases a <;> cases b <;> simp; omega

theorem Label.le_antisymm {a b : Label} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  cases a <;> cases b <;> simp_all; omega

theorem Label.lt_irrefl (a : Label) : ¬ a < a := by
  cases a <;> simp

/-- A rooted hydra component whose nodes carry labels in `ω + 1`. -/
inductive Tree : Type
  | node : Label → List Tree → Tree
  deriving Repr

/-- A hydra is a finite forest (list) of rooted trees. -/
abbrev Hydra : Type := List Tree

/-- The label at the root of a tree. -/
def Tree.label : Tree → Label
  | .node a _ => a

/-- The children of the root of a tree. -/
def Tree.children : Tree → List Tree
  | .node _ cs => cs

/-- Structural induction principle for `Tree` with a universal hypothesis over children. -/
theorem Tree.induction {P : Tree → Prop}
    (hnode : ∀ (a : Label) (cs : List Tree), (∀ c ∈ cs, P c) → P (.node a cs)) :
    ∀ t : Tree, P t
  | .node a cs => hnode a cs (fun c hc =>
      have : sizeOf c < sizeOf (Tree.node a cs) := by
        have hlt := List.sizeOf_lt_of_mem hc
        simp only [Tree.node.sizeOf_spec]
        omega
      Tree.induction hnode c)
termination_by t => sizeOf t

/-- `(H)_a`: attach all components of `H` as children of a new root labeled `a`. -/
def addRoot (a : Label) (H : Hydra) : Tree :=
  .node a H

/-- `H ∈ ℋ_a`: every root in `H` has label at most `a`. -/
def ProperHydra (a : Label) (H : Hydra) : Prop :=
  ∀ t ∈ H, t.label ≤ a

/-- A hydra `H` has all node labels bounded above by `m`. -/
def Tree.allLabelsLe (m : Label) : Tree → Prop
  | .node a cs => a ≤ m ∧ ∀ c ∈ cs, c.allLabelsLe m

/-- Forest version of `Tree.allLabelsLe`. -/
def AllLabelsLe (m : Label) (H : Hydra) : Prop :=
  ∀ t ∈ H, t.allLabelsLe m

/-- Every component of `H` is strictly positive in height, and `0`-labeled heads
    behave according to the Kirby–Paris rule.

    `KPChop t ts'` holds when chopping a non-root `0`-labeled head inside `t`
    replaces `t` with the list `ts'` of subtrees (of length `n + 1` when `t` is
    the parent of the chopped head, or length `1` when the parent is strictly
    inside `t`). -/
inductive KPChop : Tree → List Tree → Prop
  | here (a : Label) (cl cr : List Tree) (n : ℕ) :
      KPChop (.node a (cl ++ .node (.fin 0) [] :: cr))
             (List.replicate (n + 1) (.node a (cl ++ cr)))
  | step (a : Label) (cl cr : List Tree) (c : Tree) (cs' : List Tree) :
      KPChop c cs' →
      KPChop (.node a (cl ++ c :: cr)) [.node a (cl ++ cs' ++ cr)]

/-- Chopping an `ω`-labeled leaf replaces its label with any finite `n : ℕ`. -/
inductive OmegaChop : Tree → Tree → Prop
  | here (n : ℕ) : OmegaChop (.node .omega []) (.node (.fin n) [])
  | step (a : Label) (cl cr : List Tree) (c c' : Tree) :
      OmegaChop c c' →
      OmegaChop (.node a (cl ++ c :: cr)) (.node a (cl ++ c' :: cr))

/-- Replace an improper head labeled `fin (b + 1)` inside a tree by `s`,
    requiring every proper ancestor inside the tree to have label `≥ fin (b + 1)`. -/
inductive ReplaceImproperHead (b : ℕ) (s : Tree) : Tree → Tree → Prop
  | here : ReplaceImproperHead b s (.node (.fin (b + 1)) []) s
  | step (a : Label) (cl cr : List Tree) (c c' : Tree) :
      Label.fin (b + 1) ≤ a →
      ReplaceImproperHead b s c c' →
      ReplaceImproperHead b s (.node a (cl ++ c :: cr)) (.node a (cl ++ c' :: cr))

/-- A one-hole tree context whose every node along the path to the hole has
    label `≥ fin (b + 1)`. Plugging `.node (.fin (b + 1)) []` into the hole
    identifies a unique improper head occurrence `u` of label `fin (b + 1)`. -/
inductive ImproperHeadCtx (b : ℕ) : (Tree → Tree) → Prop
  | hole : ImproperHeadCtx b id
  | step (a : Label) (cl cr : List Tree) (ctx : Tree → Tree) :
      Label.fin (b + 1) ≤ a →
      ImproperHeadCtx b ctx →
      ImproperHeadCtx b (fun s => .node a (cl ++ ctx s :: cr))

/-- Any `ImproperHeadCtx` yields a `ReplaceImproperHead` derivation for every replacement `s`. -/
theorem improperHeadCtx_replace {b : ℕ} {ctx : Tree → Tree}
    (hctx : ImproperHeadCtx b ctx) (s : Tree) :
    ReplaceImproperHead b s (ctx (.node (.fin (b + 1)) [])) (ctx s) := by
  induction hctx with
  | hole => exact ReplaceImproperHead.here
  | step a cl cr ctx' ha _ ih =>
    exact ReplaceImproperHead.step a cl cr _ _ ha ih

/-- Buchholz's rule for chopping a proper head labeled `fin (b + 1)` inside a tree:
    at the closest ancestor `v` with label `< fin (b + 1)`, build `T'` from the
    entire subtree at `v` with `u` relabeled to `0` and `v` relabeled to `fin b`,
    and replace the same occurrence `u` by `T'`. -/
inductive BuchholzPosChop : Tree → Tree → Prop
  | here (b : ℕ) (a : Label) (cl cr : List Tree) (ctx : Tree → Tree) :
      a < Label.fin (b + 1) →
      ImproperHeadCtx b ctx →
      BuchholzPosChop
        (.node a (cl ++ ctx (.node (.fin (b + 1)) []) :: cr))
        (.node a (cl ++ ctx (.node (.fin b) (cl ++ ctx (.node (.fin 0) []) :: cr)) :: cr))
  | step (a : Label) (cl cr : List Tree) (c c' : Tree) :
      BuchholzPosChop c c' →
      BuchholzPosChop (.node a (cl ++ c :: cr)) (.node a (cl ++ c' :: cr))

/-- Okada's restricted rule for chopping a proper head labeled `fin (b + 1)`:
    unlike Buchholz's rule, sibling subtrees `cl` and `cr` of the child `c`
    containing `u` are NOT replicated inside `T'`, and both substitutions target
    the same occurrence `u`. -/
inductive OkadaPosChop : Tree → Tree → Prop
  | here (b : ℕ) (a : Label) (cl cr : List Tree) (ctx : Tree → Tree) :
      a < Label.fin (b + 1) →
      ImproperHeadCtx b ctx →
      OkadaPosChop
        (.node a (cl ++ ctx (.node (.fin (b + 1)) []) :: cr))
        (.node a (cl ++ ctx (.node (.fin b) [ctx (.node (.fin 0) [])]) :: cr))
  | step (a : Label) (cl cr : List Tree) (c c' : Tree) :
      OkadaPosChop c c' →
      OkadaPosChop (.node a (cl ++ c :: cr)) (.node a (cl ++ c' :: cr))

/-- One step of the standard Buchholz hydra game on a forest `H`. -/
inductive BuchholzStep : Hydra → Hydra → Prop
  | zeroRoot (l r : Hydra) :
      BuchholzStep (l ++ .node (.fin 0) [] :: r) (l ++ r)
  | kp (l r : Hydra) (t : Tree) (ts' : List Tree) :
      KPChop t ts' →
      BuchholzStep (l ++ t :: r) (l ++ ts' ++ r)
  | omega (l r : Hydra) (t t' : Tree) :
      OmegaChop t t' →
      BuchholzStep (l ++ t :: r) (l ++ t' :: r)
  | pos (l r : Hydra) (t t' : Tree) :
      BuchholzPosChop t t' →
      BuchholzStep (l ++ t :: r) (l ++ t' :: r)

/-- One step of Okada's restricted hydra game on a forest `H`. -/
inductive OkadaStep : Hydra → Hydra → Prop
  | zeroRoot (l r : Hydra) :
      OkadaStep (l ++ .node (.fin 0) [] :: r) (l ++ r)
  | kp (l r : Hydra) (t : Tree) (ts' : List Tree) :
      KPChop t ts' →
      OkadaStep (l ++ t :: r) (l ++ ts' ++ r)
  | omega (l r : Hydra) (t t' : Tree) :
      OmegaChop t t' →
      OkadaStep (l ++ t :: r) (l ++ t' :: r)
  | pos (l r : Hydra) (t t' : Tree) :
      OkadaPosChop t t' →
      OkadaStep (l ++ t :: r) (l ++ t' :: r)

/-- Special move replacing an improper head labeled `fin (n + 1)` with a
    single-component tree `s` whose root has label `≤ fin n` and satisfies `P s`. -/
def SpecialReplace (n : ℕ) (P : Tree → Prop) (H H' : Hydra) : Prop :=
  ∃ (l r : Hydra) (t t' s : Tree),
    H = l ++ t :: r ∧
    H' = l ++ t' :: r ∧
    s.label ≤ Label.fin n ∧
    P s ∧
    ReplaceImproperHead n s t t'

/-- Level-`n` special move relation, defined jointly with `𝒯_n` by recursion on `n`
    (Section 2 of arXiv:2612.29269v1). -/
def LevelStep : ℕ → Hydra → Hydra → Prop
  | 0, H, H' => BuchholzStep H H'
  | n + 1, H, H' =>
      LevelStep n H H' ∨
      SpecialReplace n (fun s => Acc (fun x y => LevelStep n y x) [s]) H H'

/-- Union of all finite-level special moves (used to define `𝒯_ω`). -/
def SpecialStep (H H' : Hydra) : Prop :=
  ∃ n : ℕ, LevelStep n H H'

/-- A hydra is terminating (under all finite-level special moves) when it is
    accessible for the converse of `SpecialStep`. -/
abbrev Terminating (H : Hydra) : Prop :=
  Acc (fun x y => SpecialStep y x) H

/-- Absence of any infinite battle starting at `H` under move relation `R`. -/
def NoInfiniteBattle (R : Hydra → Hydra → Prop) (H : Hydra) : Prop :=
  ¬ ∃ f : ℕ → Hydra, f 0 = H ∧ ∀ i : ℕ, R (f i) (f (i + 1))

theorem noInfiniteBattle_of_acc {R : Hydra → Hydra → Prop} {H : Hydra}
    (h : Acc (fun x y => R y x) H) : NoInfiniteBattle R H := by
  rintro ⟨f, hf0, hstep⟩
  have aux : ∀ x, Acc (fun a b => R b a) x → ∀ k, f k = x → False := by
    intro x hacc
    induction hacc with
    | intro x _ ih =>
      intro k hk
      exact ih (f (k + 1)) (hk ▸ hstep k) (k + 1) rfl
  exact aux H h 0 hf0

theorem acc_of_noInfiniteBattle {R : Hydra → Hydra → Prop} {H : Hydra}
    (h : NoInfiniteBattle R H) : Acc (fun x y => R y x) H := by
  apply Classical.byContradiction
  intro hna
  have step_exists : ∀ x, ¬ Acc (fun a b => R b a) x →
      ∃ y, R x y ∧ ¬ Acc (fun a b => R b a) y := by
    intro x hx
    apply Classical.byContradiction
    intro hne
    apply hx
    refine Acc.intro x (fun y hy => Classical.byContradiction (fun hny => hne ⟨y, hy, hny⟩))
  let g : ℕ → { x : Hydra // ¬ Acc (fun a b => R b a) x } :=
    Nat.rec ⟨H, hna⟩ (fun _ cur =>
      ⟨(step_exists cur.val cur.property).choose, (step_exists cur.val cur.property).choose_spec.2⟩)
  refine h ⟨fun i => (g i).val, rfl, fun i => ?_⟩
  exact (step_exists (g i).val (g i).property).choose_spec.1

theorem levelStep_mono {m n : ℕ} (hmn : m ≤ n) {H H' : Hydra}
    (h : LevelStep m H H') : LevelStep n H H' := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem buchholzStep_imp_specialStep {H H' : Hydra} (h : BuchholzStep H H') :
    SpecialStep H H' :=
  ⟨0, h⟩

/-- `ReplaceImproperHead` preserves the root label when the head is not the root. -/
theorem replaceImproperHead_label_of_ne {b : ℕ} {s t t' : Tree}
    (h : ReplaceImproperHead b s t t') (hne : t.label ≠ Label.fin (b + 1) ∨ s.label ≤ t.label) :
    t'.label ≤ t.label := by
  cases h with
  | here =>
    rcases hne with hne | hle
    · exact absurd rfl hne
    · exact hle
  | step a cl cr c c' _ _ =>
    exact Label.le_refl a

theorem kpChop_label {t : Tree} {ts' : List Tree} (h : KPChop t ts') :
    ∀ t' ∈ ts', t'.label = t.label := by
  cases h with
  | here a cl cr n =>
    intro t' ht'
    have := List.eq_of_mem_replicate ht'
    subst this
    rfl
  | step a cl cr c cs' _ =>
    intro t' ht'
    simp only [List.mem_singleton] at ht'
    subst ht'
    rfl

theorem omegaChop_label {t t' : Tree} (h : OmegaChop t t') :
    t'.label ≤ t.label := by
  cases h with
  | here n => simp [Tree.label]
  | step a cl cr c c' _ => exact Label.le_refl a

theorem buchholzPosChop_label {t t' : Tree} (h : BuchholzPosChop t t') :
    t'.label = t.label := by
  cases h <;> rfl

/-- `SpecialStep` never raises the label of any root component. -/
theorem levelStep_proper {n : ℕ} {a : Label} {H H' : Hydra}
    (hH : ProperHydra a H) (hstep : LevelStep n H H') : ProperHydra a H' := by
  induction n generalizing H H' with
  | zero =>
    cases hstep with
    | zeroRoot l r =>
      intro x hx
      apply hH x
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      exact hx.elim Or.inl (fun hr => Or.inr (Or.inr hr))
    | kp l r t ts' hkp =>
      intro x hx
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hH x (by simp [hx])
      · rw [kpChop_label hkp x hx]
        exact hH t (by simp)
      · exact hH x (by simp [hx])
    | omega l r t t' hom =>
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hH x (by simp [hx])
      · exact Label.le_trans (omegaChop_label hom) (hH t (by simp))
      · exact hH x (by simp [hx])
    | pos l r t t' hp =>
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hH x (by simp [hx])
      · rw [buchholzPosChop_label hp]
        exact hH t (by simp)
      · exact hH x (by simp [hx])
  | succ n ih =>
    rcases hstep with hprev | ⟨l, r, t, t', s, rfl, rfl, hsle, _, hrep⟩
    · exact ih hH hprev
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hH x (by simp [hx])
      · have ht : t.label ≤ a := hH t (by simp)
        cases hrep with
        | here =>
          exact Label.le_trans
            (Label.le_trans hsle (Label.le_of_lt (Label.fin_lt_fin.mpr (Nat.lt_succ_self n)))) ht
        | step ra cl cr c c' _ _ =>
          exact ht
      · exact hH x (by simp [hx])

theorem specialStep_proper {a : Label} {H H' : Hydra}
    (hH : ProperHydra a H) (hstep : SpecialStep H H') : ProperHydra a H' := by
  rcases hstep with ⟨n, hn⟩
  exact levelStep_proper hH hn

/-! ### Non-vacuity witnesses -/

/-- Witness for chopping a `0`-labeled root component. -/
example : BuchholzStep [.node (.fin 0) []] [] :=
  BuchholzStep.zeroRoot [] []

/-- Witness for the `l(u) = 0` Kirby–Paris rule on a 2-node hydra. -/
example : BuchholzStep [.node (.fin 0) [.node (.fin 0) []]]
                       [.node (.fin 0) [], .node (.fin 0) []] :=
  BuchholzStep.kp [] [] (.node (.fin 0) [.node (.fin 0) []])
    [.node (.fin 0) [], .node (.fin 0) []] (KPChop.here (.fin 0) [] [] 1)

/-- Witness for `KPChop.step` (depth ≥ 2): `(0, (1, (0)))` → `(0, (1), (1))` (`n = 1`). -/
example : BuchholzStep [.node (.fin 0) [.node (.fin 1) [.node (.fin 0) []]]]
                       [.node (.fin 0) [.node (.fin 1) [], .node (.fin 1) []]] :=
  BuchholzStep.kp [] [] _ _
    (KPChop.step (.fin 0) [] [] (.node (.fin 1) [.node (.fin 0) []])
      [.node (.fin 1) [], .node (.fin 1) []] (KPChop.here (.fin 1) [] [] 1))

/-- Witness for the `0 < l(u) < ω` Buchholz rule on `(0, (1))` → `(0, (0, (0)))`. -/
example : BuchholzStep [.node (.fin 0) [.node (.fin 1) []]]
                       [.node (.fin 0) [.node (.fin 0) [.node (.fin 0) []]]] :=
  BuchholzStep.pos [] [] _ _
    (BuchholzPosChop.here 0 (.fin 0) [] [] id (by simp) ImproperHeadCtx.hole)

/-- Witness for `BuchholzPosChop.here` skipping a `≥ b + 1` ancestor:
    `(0, (2, (2)))` → `(0, (2, (1, (2, (0)))))`. -/
example : BuchholzStep [.node (.fin 0) [.node (.fin 2) [.node (.fin 2) []]]]
    [.node (.fin 0) [.node (.fin 2) [.node (.fin 1) [.node (.fin 2) [.node (.fin 0) []]]]]] :=
  BuchholzStep.pos [] [] _ _
    (BuchholzPosChop.here 1 (.fin 0) [] [] (fun s => .node (.fin 2) [s])
      (by simp) (ImproperHeadCtx.step (.fin 2) [] [] id (by simp) ImproperHeadCtx.hole))

/-- Multi-child contrast: on `(0, (0), (1))`, `BuchholzStep` replicates sibling `(0)`... -/
example : BuchholzStep [.node (.fin 0) [.node (.fin 0) [], .node (.fin 1) []]]
    [.node (.fin 0) [.node (.fin 0) [], .node (.fin 0) [.node (.fin 0) [], .node (.fin 0) []]]] :=
  BuchholzStep.pos [] [] _ _
    (BuchholzPosChop.here 0 (.fin 0) [.node (.fin 0) []] [] id (by simp) ImproperHeadCtx.hole)

/-- ...while `OkadaStep` on `(0, (0), (1))` does NOT replicate sibling `(0)`. -/
example : OkadaStep [.node (.fin 0) [.node (.fin 0) [], .node (.fin 1) []]]
    [.node (.fin 0) [.node (.fin 0) [], .node (.fin 0) [.node (.fin 0) []]]] :=
  OkadaStep.pos [] [] _ _
    (OkadaPosChop.here 0 (.fin 0) [.node (.fin 0) []] [] id (by simp) ImproperHeadCtx.hole)

/-- Witness for the `l(u) = ω` rule on `(0, (ω))` → `(0, (3))`. -/
example : BuchholzStep [.node (.fin 0) [.node .omega []]]
                       [.node (.fin 0) [.node (.fin 3) []]] :=
  BuchholzStep.omega [] [] _ _
    (OmegaChop.step (.fin 0) [] [] (.node .omega []) (.node (.fin 3) []) (OmegaChop.here 3))

/-- Witness for `LevelStep 1` (`SpecialReplace`): `[1]` → `[0]`. -/
example : LevelStep 1 [.node (.fin 1) []] [.node (.fin 0) []] := by
  right
  refine ⟨[], [], .node (.fin 1) [], .node (.fin 0) [], .node (.fin 0) [],
    rfl, rfl, Label.le_refl (.fin 0), ?_, ReplaceImproperHead.here⟩
  refine Acc.intro [Tree.node (.fin 0) []] (fun y hy => ?_)
  generalize hs : [Tree.node (.fin 0) []] = a at hy
  have hnil : ∀ {l r : Hydra} {x : Tree}, l ++ x :: r = [Tree.node (.fin 0) []] →
      l = [] ∧ x = Tree.node (.fin 0) [] ∧ r = [] := by
    intro l r x h
    cases l with
    | nil => simpa using h
    | cons _ ls =>
      simp only [List.cons_append, List.cons.injEq] at h
      have hlen := congrArg List.length h.2
      simp at hlen
  cases hy with
  | zeroRoot l r =>
    rcases hnil hs.symm with ⟨rfl, _, rfl⟩
    refine Acc.intro [] (fun z hz => ?_)
    generalize h0 : ([] : Hydra) = b at hz
    cases hz <;> (have := congrArg List.length h0; simp at this)
  | kp l r _ _ hkp =>
    rcases hnil hs.symm with ⟨rfl, rfl, rfl⟩
    generalize heq : Tree.node (.fin 0) [] = t at hkp
    cases hkp <;> (injection heq with _ hcs; have := congrArg List.length hcs; simp at this)
  | omega l r _ _ hom =>
    rcases hnil hs.symm with ⟨rfl, rfl, rfl⟩
    generalize heq : Tree.node (.fin 0) [] = t at hom
    cases hom with
    | here _ => cases heq
    | step _ _ _ _ _ _ =>
      injection heq with _ hcs; have := congrArg List.length hcs; simp at this
  | pos l r _ _ hp =>
    rcases hnil hs.symm with ⟨rfl, rfl, rfl⟩
    generalize heq : Tree.node (.fin 0) [] = t at hp
    cases hp <;> (injection heq with _ hcs; have := congrArg List.length hcs; simp at this)

private theorem improperHeadCtx_leaf_inv {b : ℕ} {a : Label} {ctx : Tree → Tree}
    (hctx : ImproperHeadCtx b ctx) (heq : ctx (.node (.fin (b + 1)) []) = .node a []) :
    a = .fin (b + 1) ∧ ∀ s, ctx s = s := by
  cases hctx with
  | hole =>
    injection heq with ha _
    exact ⟨ha.symm, fun _ => rfl⟩
  | step _ cl cr _ _ _ =>
    injection heq with _ hcs
    have := congrArg List.length hcs; simp at this

private theorem improperHeadCtx_two_heads_inv {b : ℕ} {ctx : Tree → Tree}
    (hctx : ImproperHeadCtx b ctx)
    (heq : ctx (.node (.fin (b + 1)) []) =
      .node (.fin 2) [.node (.fin 2) [], .node (.fin 2) []]) :
    b = 1 ∧
      ((∀ s, ctx s = .node (.fin 2) [s, .node (.fin 2) []]) ∨
       (∀ s, ctx s = .node (.fin 2) [.node (.fin 2) [], s])) := by
  cases hctx with
  | hole =>
    injection heq with _ hcs; simp at hcs
  | step ra cl cr ctx' _ hctx' =>
    injection heq with hra hcs
    subst hra
    cases cl with
    | nil =>
      cases cr with
      | nil => simp at hcs
      | cons r1 rs =>
        simp only [List.nil_append, List.cons.injEq] at hcs
        rcases hcs with ⟨h1, hr1, hrs⟩
        have hr1' : r1 = .node (.fin 2) [] := hr1
        subst hr1'
        have hrs' : rs = [] := hrs
        subst hrs'
        rcases improperHeadCtx_leaf_inv hctx' h1 with ⟨hb, hfn⟩
        have hb1 : b = 1 := by injection hb with hn; omega
        exact ⟨hb1, Or.inl (fun s => by simp [hfn s])⟩
    | cons l1 ls =>
      cases ls with
      | nil =>
        cases cr with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hcs
          rcases hcs with ⟨hl1, h1, _⟩
          have hl1' : l1 = .node (.fin 2) [] := hl1
          subst hl1'
          rcases improperHeadCtx_leaf_inv hctx' h1 with ⟨hb, hfn⟩
          have hb1 : b = 1 := by injection hb with hn; omega
          exact ⟨hb1, Or.inr (fun s => by simp [hfn s])⟩
        | cons _ _ =>
          have := congrArg List.length hcs; simp at this
      | cons _ _ =>
        have := congrArg List.length hcs; simp at this

private theorem no_buchholzPosChop_leaf {a : Label} {t' : Tree}
    (h : BuchholzPosChop (.node a []) t') : False := by
  generalize heq : Tree.node a [] = t at h
  cases h <;> (injection heq with _ hcs; have := congrArg List.length hcs; simp at this)

private theorem no_okadaPosChop_leaf {a : Label} {t' : Tree}
    (h : OkadaPosChop (.node a []) t') : False := by
  generalize heq : Tree.node a [] = t at h
  cases h <;> (injection heq with _ hcs; have := congrArg List.length hcs; simp at this)

private theorem no_inner_pos_two_heads_buchholz {t' : Tree}
    (h : BuchholzPosChop (.node (.fin 2) [.node (.fin 2) [], .node (.fin 2) []]) t') : False := by
  generalize heq : Tree.node (.fin 2) [.node (.fin 2) [], .node (.fin 2) []] = t at h
  cases h with
  | here b a cl cr ctx hlt hctx =>
    injection heq with ha hcs
    subst ha
    cases cl with
    | nil =>
      cases cr with
      | nil => simp at hcs
      | cons _ _ =>
        simp only [List.nil_append, List.cons.injEq] at hcs
        rcases improperHeadCtx_leaf_inv hctx hcs.1.symm with ⟨hb, _⟩
        have : b = 1 := by injection hb with hn; omega
        subst this; simp at hlt
    | cons _ ls =>
      cases ls with
      | nil =>
        cases cr with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hcs
          rcases improperHeadCtx_leaf_inv hctx hcs.2.1.symm with ⟨hb, _⟩
          have : b = 1 := by injection hb with hn; omega
          subst this; simp at hlt
        | cons _ _ => have := congrArg List.length hcs; simp at this
      | cons _ _ => have := congrArg List.length hcs; simp at this
  | step _ cl cr _ _ hinner =>
    injection heq with _ hcs
    cases cl with
    | nil =>
      cases cr with
      | nil => simp at hcs
      | cons _ _ =>
        simp only [List.nil_append, List.cons.injEq] at hcs
        exact no_buchholzPosChop_leaf (hcs.1 ▸ hinner)
    | cons _ ls =>
      cases ls with
      | nil =>
        cases cr with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hcs
          exact no_buchholzPosChop_leaf (hcs.2.1 ▸ hinner)
        | cons _ _ => have := congrArg List.length hcs; simp at this
      | cons _ _ => have := congrArg List.length hcs; simp at this

private theorem no_inner_pos_two_heads_okada {t' : Tree}
    (h : OkadaPosChop (.node (.fin 2) [.node (.fin 2) [], .node (.fin 2) []]) t') : False := by
  generalize heq : Tree.node (.fin 2) [.node (.fin 2) [], .node (.fin 2) []] = t at h
  cases h with
  | here b a cl cr ctx hlt hctx =>
    injection heq with ha hcs
    subst ha
    cases cl with
    | nil =>
      cases cr with
      | nil => simp at hcs
      | cons _ _ =>
        simp only [List.nil_append, List.cons.injEq] at hcs
        rcases improperHeadCtx_leaf_inv hctx hcs.1.symm with ⟨hb, _⟩
        have : b = 1 := by injection hb with hn; omega
        subst this; simp at hlt
    | cons _ ls =>
      cases ls with
      | nil =>
        cases cr with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hcs
          rcases improperHeadCtx_leaf_inv hctx hcs.2.1.symm with ⟨hb, _⟩
          have : b = 1 := by injection hb with hn; omega
          subst this; simp at hlt
        | cons _ _ => have := congrArg List.length hcs; simp at this
      | cons _ _ => have := congrArg List.length hcs; simp at this
  | step _ cl cr _ _ hinner =>
    injection heq with _ hcs
    cases cl with
    | nil =>
      cases cr with
      | nil => simp at hcs
      | cons _ _ =>
        simp only [List.nil_append, List.cons.injEq] at hcs
        exact no_okadaPosChop_leaf (hcs.1 ▸ hinner)
    | cons _ ls =>
      cases ls with
      | nil =>
        cases cr with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hcs
          exact no_okadaPosChop_leaf (hcs.2.1 ▸ hinner)
        | cons _ _ => have := congrArg List.length hcs; simp at this
      | cons _ _ => have := congrArg List.length hcs; simp at this

/-- Negative witness: cross-head substitution (zeroing the left `2`-leaf while splicing
    into the right `2`-leaf) is rejected by `BuchholzPosChop`. -/
example : ¬ BuchholzPosChop
    (.node (.fin 0) [.node (.fin 2) [.node (.fin 2) [], .node (.fin 2) []]])
    (.node (.fin 0) [.node (.fin 2) [.node (.fin 2) [],
      .node (.fin 1) [.node (.fin 2) [.node (.fin 0) [], .node (.fin 2) []]]]]) := by
  intro h
  generalize hs :
    Tree.node (.fin 0) [.node (.fin 2) [.node (.fin 2) [], .node (.fin 2) []]] = s at h
  generalize hr :
    Tree.node (.fin 0) [.node (.fin 2) [.node (.fin 2) [],
      .node (.fin 1) [.node (.fin 2) [.node (.fin 0) [], .node (.fin 2) []]]]] = r at h
  cases h with
  | here b a cl cr ctx _ hctx =>
    injection hs with ha hcs
    injection hr with _ hcr
    subst ha
    cases cl with
    | nil =>
      cases cr with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hcs hcr
        rcases improperHeadCtx_two_heads_inv hctx hcs.1.symm with ⟨rfl, hleft | hright⟩
        · simp only [hleft] at hcr
          simp at hcr
        · simp only [hright] at hcr
          simp at hcr
      | cons _ _ => have := congrArg List.length hcs; simp at this
    | cons _ _ => have := congrArg List.length hcs; simp at this
  | step _ cl cr _ _ hinner =>
    injection hs with _ hcs
    cases cl with
    | nil =>
      cases cr with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hcs
        exact no_inner_pos_two_heads_buchholz (hcs.1 ▸ hinner)
      | cons _ _ => have := congrArg List.length hcs; simp at this
    | cons _ _ => have := congrArg List.length hcs; simp at this

/-- Negative witness: cross-head substitution is also rejected by `OkadaPosChop`. -/
example : ¬ OkadaPosChop
    (.node (.fin 0) [.node (.fin 2) [.node (.fin 2) [], .node (.fin 2) []]])
    (.node (.fin 0) [.node (.fin 2) [.node (.fin 2) [],
      .node (.fin 1) [.node (.fin 2) [.node (.fin 0) [], .node (.fin 2) []]]]]) := by
  intro h
  generalize hs :
    Tree.node (.fin 0) [.node (.fin 2) [.node (.fin 2) [], .node (.fin 2) []]] = s at h
  generalize hr :
    Tree.node (.fin 0) [.node (.fin 2) [.node (.fin 2) [],
      .node (.fin 1) [.node (.fin 2) [.node (.fin 0) [], .node (.fin 2) []]]]] = r at h
  cases h with
  | here b a cl cr ctx _ hctx =>
    injection hs with ha hcs
    injection hr with _ hcr
    subst ha
    cases cl with
    | nil =>
      cases cr with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hcs hcr
        rcases improperHeadCtx_two_heads_inv hctx hcs.1.symm with ⟨rfl, hleft | hright⟩
        · simp only [hleft] at hcr
          simp at hcr
        · simp only [hright] at hcr
          simp at hcr
      | cons _ _ => have := congrArg List.length hcs; simp at this
    | cons _ _ => have := congrArg List.length hcs; simp at this
  | step _ cl cr _ _ hinner =>
    injection hs with _ hcs
    cases cl with
    | nil =>
      cases cr with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hcs
        exact no_inner_pos_two_heads_okada (hcs.1 ▸ hinner)
      | cons _ _ => have := congrArg List.length hcs; simp at this
    | cons _ _ => have := congrArg List.length hcs; simp at this

end

end Papers.arxiv_2612_29269
