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

public import Papers.arxiv_2612_29269.Defs

/-!
# Reduction from Buchholz's Rule to Okada's Rule (Section 3 of arXiv:2612.29269v1)

Released under Apache 2.0 license as described in the file LICENSE.

Formalization of Section 3 from:
  Gabriel Nivasch and Lior Shiboli,
  "A simple and full proof of termination of Buchholz hydras" (2026),
  arXiv:2612.29269v1, licensed under CC-BY-4.0
  (https://creativecommons.org/licenses/by/4.0/).

Proves:
- `lem_trunk`: if `H` is terminating under Okada's rule and `R` is a trunk of `H`,
  then there exists an Okada battle transforming `H` into `R`.
- `lem_lower_to_0`: any head in a terminating Okada hydra can be lowered to `0`
  without affecting the rest of the hydra.
- `obs_sim_nonzero_pos`, `obs_sim_nonzero_omega`: a single Okada step on `hatHydra m H`
  simulates a nonzero-label Buchholz step on `H`.
- `lem_sim_zero_kp`, `lem_sim_zero_root`: a nonempty finite sequence of Okada steps
  on `hatHydra m H` simulates a zero-label Buchholz step on `H`.
- `lem_o_to_b`: termination under Okada's rule implies termination under
  Buchholz's rule (for all proper hydras `H ∈ ℋ_0`).
-/

namespace Papers.arxiv_2612_29269

@[expose] public section

/-! ### Basic properties of `Label.max`, `AllLabelsLe`, and `OkadaStep` -/

/-- Maximum of two labels in `ω + 1`. -/
def Label.max (a b : Label) : Label := if a ≤ b then b else a

theorem Label.le_max_left (a b : Label) : a ≤ Label.max a b := by
  unfold Label.max
  split
  · assumption
  · exact Label.le_refl a

theorem Label.le_max_right (a b : Label) : b ≤ Label.max a b := by
  unfold Label.max
  split
  · exact Label.le_refl b
  · next h =>
    rcases Label.lt_or_le a b with hlt | hle
    · exact absurd (Label.le_of_lt hlt) h
    · exact hle

theorem Label.max_le {a b c : Label} (ha : a ≤ c) (hb : b ≤ c) : Label.max a b ≤ c := by
  unfold Label.max
  split <;> assumption

/-- Maximum label occurring anywhere in a tree. -/
def Tree.maxLabel : Tree → Label
  | .node a cs => cs.foldr (fun c acc => Label.max c.maxLabel acc) a

/-- Maximum label occurring anywhere in a hydra (defaulting to `0` for empty). -/
def Hydra.maxLabel (H : Hydra) : Label :=
  H.foldr (fun t acc => Label.max t.maxLabel acc) (.fin 0)

theorem tree_allLabelsLe_of_maxLabel_le {m : Label} :
    ∀ (t : Tree), t.maxLabel ≤ m → t.allLabelsLe m := by
  intro t
  induction t using Tree.induction with
  | hnode a cs ih =>
    intro hle
    have fold_ge : ∀ (xs : List Tree) (init : Label),
        init ≤ xs.foldr (fun c acc => Label.max c.maxLabel acc) init ∧
        ∀ x ∈ xs, x.maxLabel ≤ xs.foldr (fun c acc => Label.max c.maxLabel acc) init := by
      intro xs init
      induction xs with
      | nil => exact ⟨Label.le_refl init, fun _ hx => by cases hx⟩
      | cons x xs ihxs =>
        have htail := ihxs
        refine ⟨Label.le_trans htail.1 (Label.le_max_right _ _), ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact Label.le_max_left _ _
        · exact Label.le_trans (htail.2 y hmem) (Label.le_max_right _ _)
    have ⟨hinit, hmem⟩ := fold_ge cs a
    rw [Tree.maxLabel] at hle
    rw [Tree.allLabelsLe]
    exact ⟨Label.le_trans hinit hle, fun c hc => ih c hc (Label.le_trans (hmem c hc) hle)⟩

theorem allLabelsLe_maxLabel (H : Hydra) : AllLabelsLe H.maxLabel H := by
  have fold_mem : ∀ (xs : List Tree) (init : Label) (x : Tree),
      x ∈ xs → x.maxLabel ≤ xs.foldr (fun t acc => Label.max t.maxLabel acc) init := by
    intro xs init x hx
    induction xs with
    | nil => cases hx
    | cons y ys ihys =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Label.le_max_left _ _
      · exact Label.le_trans (ihys hmem) (Label.le_max_right _ _)
  intro t ht
  exact tree_allLabelsLe_of_maxLabel_le t (fold_mem H (.fin 0) t ht)

theorem replaceImproperHead_allLabelsLe {m : Label} {b : ℕ} {s t t' : Tree}
    (hs : s.allLabelsLe m) (ht : t.allLabelsLe m) (h : ReplaceImproperHead b s t t') :
    t'.allLabelsLe m := by
  induction h with
  | here => exact hs
  | step a cl cr c c' _ _ ih =>
    simp only [Tree.allLabelsLe] at ht ⊢
    rcases ht with ⟨ha, hch⟩
    refine ⟨ha, ?_⟩
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact hch x (by simp [hx])
    · exact ih (hch c (by simp))
    · exact hch x (by simp [hx])

theorem kpChop_allLabelsLe {m : Label} {t : Tree} {ts' : List Tree}
    (ht : t.allLabelsLe m) (h : KPChop t ts') :
    ∀ t' ∈ ts', t'.allLabelsLe m := by
  induction h with
  | here a cl cr n =>
    intro t' ht'
    have := List.eq_of_mem_replicate ht'
    subst this
    simp only [Tree.allLabelsLe] at ht ⊢
    rcases ht with ⟨ha, hch⟩
    exact ⟨ha, fun x hx => hch x (by
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      exact hx.elim Or.inl (fun hr => Or.inr (Or.inr hr)))⟩
  | step a cl cr c cs' _ ih =>
    intro t' ht'
    simp only [List.mem_singleton] at ht'
    subst ht'
    simp only [Tree.allLabelsLe] at ht ⊢
    rcases ht with ⟨ha, hch⟩
    refine ⟨ha, ?_⟩
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hch x (by simp [hx])
    · exact ih (hch c (by simp)) x hx
    · exact hch x (by simp [hx])

theorem omegaChop_allLabelsLe {m : Label} {t t' : Tree}
    (ht : t.allLabelsLe m) (h : OmegaChop t t') : t'.allLabelsLe m := by
  induction h with
  | here n =>
    -- `t = .node .omega []` had `.omega ≤ m`, so `m = .omega` and `.fin n ≤ .omega`.
    simp only [Tree.allLabelsLe] at ht ⊢
    exact ⟨Label.le_trans Label.fin_le_omega ht.1, fun _ hx => by cases hx⟩
  | step a cl cr c c' _ ih =>
    simp only [Tree.allLabelsLe] at ht ⊢
    rcases ht with ⟨ha, hch⟩
    refine ⟨ha, ?_⟩
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact hch x (by simp [hx])
    · exact ih (hch c (by simp))
    · exact hch x (by simp [hx])

theorem buchholzPosChop_allLabelsLe {m : Label} {t t' : Tree}
    (ht : t.allLabelsLe m) (h : BuchholzPosChop t t') : t'.allLabelsLe m := by
  induction h with
  | here b a cl cr ctx hlt hctx =>
    simp only [Tree.allLabelsLe] at ht ⊢
    rcases ht with ⟨ha, hch⟩
    let c := ctx (.node (.fin (b + 1)) [])
    let cStar := ctx (.node (.fin 0) [])
    let cDouble := ctx (.node (.fin b) (cl ++ cStar :: cr))
    have h1 : ReplaceImproperHead b (.node (.fin 0) []) c cStar :=
      improperHeadCtx_replace hctx (.node (.fin 0) [])
    have h2 : ReplaceImproperHead b (.node (.fin b) (cl ++ cStar :: cr)) c cDouble :=
      improperHeadCtx_replace hctx (.node (.fin b) (cl ++ cStar :: cr))
    have h0le : Label.fin 0 ≤ m :=
      Label.le_trans (by cases a <;> simp : Label.fin 0 ≤ a) ha
    have h0tree : (Tree.node (.fin 0) []).allLabelsLe m := by
      simp only [Tree.allLabelsLe]
      exact ⟨h0le, fun _ hx => by cases hx⟩
    have hStar : cStar.allLabelsLe m :=
      replaceImproperHead_allLabelsLe h0tree (hch c (by simp [c])) h1
    have hble : Label.fin b ≤ m :=
      Label.le_trans (Label.fin_le_fin.mpr (Nat.le_succ b)) (by
        have hfind : ∀ (u u' : Tree), ReplaceImproperHead b (.node (.fin 0) []) u u' →
            u.allLabelsLe m → Label.fin (b + 1) ≤ m := by
          intro u u' hr hu
          induction hr with
          | here => simp only [Tree.allLabelsLe] at hu; exact hu.1
          | step ra _ _ _ _ hle _ _ =>
            simp only [Tree.allLabelsLe] at hu
            exact Label.le_trans hle hu.1
        exact hfind c cStar h1 (hch c (by simp [c])))
    have hT' : (Tree.node (.fin b) (cl ++ cStar :: cr)).allLabelsLe m := by
      simp only [Tree.allLabelsLe]
      refine ⟨hble, ?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hch x (by simp [hx])
      · exact hStar
      · exact hch x (by simp [hx])
    have hDouble : cDouble.allLabelsLe m :=
      replaceImproperHead_allLabelsLe hT' (hch c (by simp [c])) h2
    refine ⟨ha, ?_⟩
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact hch x (by simp [hx])
    · exact hDouble
    · exact hch x (by simp [hx])
  | step a cl cr c c' _ ih =>
    simp only [Tree.allLabelsLe] at ht ⊢
    rcases ht with ⟨ha, hch⟩
    refine ⟨ha, ?_⟩
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact hch x (by simp [hx])
    · exact ih (hch c (by simp))
    · exact hch x (by simp [hx])

theorem buchholzStep_allLabelsLe {m : Label} {H H' : Hydra}
    (hH : AllLabelsLe m H) (hstep : BuchholzStep H H') : AllLabelsLe m H' := by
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
    · exact kpChop_allLabelsLe (hH t (by simp)) hkp x hx
    · exact hH x (by simp [hx])
  | omega l r t t' hom =>
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact hH x (by simp [hx])
    · exact omegaChop_allLabelsLe (hH t (by simp)) hom
    · exact hH x (by simp [hx])
  | pos l r t t' hp =>
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact hH x (by simp [hx])
    · exact buchholzPosChop_allLabelsLe (hH t (by simp)) hp
    · exact hH x (by simp [hx])

theorem okadaPosChop_label {t t' : Tree} (h : OkadaPosChop t t') :
    t'.label = t.label := by
  cases h <;> rfl

theorem okadaStep_proper {a : Label} {H H' : Hydra}
    (hH : ProperHydra a H) (hstep : OkadaStep H H') : ProperHydra a H' := by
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
    · rw [okadaPosChop_label hp]
      exact hH t (by simp)
    · exact hH x (by simp [hx])

theorem okadaStep_reflTransGen_proper {a : Label} {H H' : Hydra}
    (hH : ProperHydra a H) (h : Relation.ReflTransGen OkadaStep H H') : ProperHydra a H' := by
  induction h with
  | refl => exact hH
  | tail _ hstep ih => exact okadaStep_proper ih hstep

theorem acc_okada_of_reflTransGen {H H' : Hydra}
    (hacc : Acc (fun x y => OkadaStep y x) H) (h : Relation.ReflTransGen OkadaStep H H') :
    Acc (fun x y => OkadaStep y x) H' := by
  induction h with
  | refl => exact hacc
  | tail _ hstep ih => exact Acc.inv ih hstep

theorem acc_transGen {R : Hydra → Hydra → Prop} {H : Hydra}
    (hacc : Acc (fun x y => R y x) H) :
    Acc (fun x y => Relation.TransGen R y x) H := by
  induction hacc with
  | intro x _ ih =>
    refine Acc.intro x (fun y hy => ?_)
    have aux : ∀ a b, Relation.TransGen R a b →
        (∀ z, R a z → Acc (fun u v => Relation.TransGen R v u) z) →
        Acc (fun u v => Relation.TransGen R v u) b := by
      intro a b htr
      induction htr with
      | single hstep => exact fun f => f _ hstep
      | tail _ hlast ihstep =>
        intro f
        exact Acc.inv (ihstep f) (Relation.TransGen.single hlast)
    exact aux x y hy ih

/-! ### Trunks and `lem_trunk` -/

mutual
/-- `TreeTrunk r t`: `r` is a downwards-closed subtree of `t` with matching labels. -/
inductive TreeTrunk : Tree → Tree → Prop
  | node (a : Label) {rs ts : List Tree} : ForestTrunk rs ts → TreeTrunk (.node a rs) (.node a ts)

/-- `ForestTrunk R H`: `R` is a downwards-closed subforest (trunk) of `H`. -/
inductive ForestTrunk : Hydra → Hydra → Prop
  | nil : ForestTrunk [] []
  | skip {rs ts : Hydra} (t : Tree) : ForestTrunk rs ts → ForestTrunk rs (t :: ts)
  | cons {r t : Tree} {rs ts : Hydra} :
      TreeTrunk r t → ForestTrunk rs ts → ForestTrunk (r :: rs) (t :: ts)
end

theorem treeTrunk_refl : ∀ t : Tree, TreeTrunk t t := by
  intro t
  induction t using Tree.induction with
  | hnode a cs ih =>
    refine TreeTrunk.node a ?_
    induction cs with
    | nil => exact ForestTrunk.nil
    | cons c cs ihcs =>
      exact ForestTrunk.cons (ih c (by simp)) (ihcs (fun x hx => ih x (by simp [hx])))

theorem forestTrunk_refl : ∀ H : Hydra, ForestTrunk H H
  | [] => ForestTrunk.nil
  | t :: ts => ForestTrunk.cons (treeTrunk_refl t) (forestTrunk_refl ts)

theorem forestTrunk_skip_list (xs : List Tree) {rs ts : Hydra} (h : ForestTrunk rs ts) :
    ForestTrunk rs (xs ++ ts) := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact ForestTrunk.skip x ih

theorem forestTrunk_append {R₁ H₁ R₂ H₂ : Hydra}
    (h1 : ForestTrunk R₁ H₁) (h2 : ForestTrunk R₂ H₂) :
    ForestTrunk (R₁ ++ R₂) (H₁ ++ H₂) :=
  match h1 with
  | .nil => by simpa using h2
  | .skip t rest => by simpa using ForestTrunk.skip t (forestTrunk_append rest h2)
  | .cons ht rest => by simpa using ForestTrunk.cons ht (forestTrunk_append rest h2)

/-- Wrapper bundling the three non-root move kinds inside a single tree `t`. -/
inductive ChopInTree : Tree → List Tree → Prop
  | kp {t : Tree} {ts' : List Tree} : KPChop t ts' → ChopInTree t ts'
  | omega {t t' : Tree} : OmegaChop t t' → ChopInTree t [t']
  | pos {t t' : Tree} : OkadaPosChop t t' → ChopInTree t [t']

theorem chopInTree_lift (a : Label) (cl cr : List Tree) {c : Tree} {cs' : List Tree}
    (h : ChopInTree c cs') : ChopInTree (.node a (cl ++ c :: cr)) [.node a (cl ++ cs' ++ cr)] := by
  cases h with
  | kp hkp => exact ChopInTree.kp (KPChop.step a cl cr c cs' hkp)
  | omega hom => exact ChopInTree.omega (by
      simpa [List.append_assoc] using OmegaChop.step a cl cr c _ hom)
  | pos hp => exact ChopInTree.pos (by
      simpa [List.append_assoc] using OkadaPosChop.step a cl cr c _ hp)

theorem okadaStep_of_chopInTree {t : Tree} {ts' : List Tree}
    (h : ChopInTree t ts') (l r : Hydra) :
    OkadaStep (l ++ t :: r) (l ++ ts' ++ r) := by
  cases h with
  | kp hkp => exact OkadaStep.kp l r t ts' hkp
  | omega hom => simpa using OkadaStep.omega l r t _ hom
  | pos hp => simpa using OkadaStep.pos l r t _ hp

/-- Inside any tree `t`, either `t` is a `0`-leaf, or `t` has an internal Okada move,
    or `t` has an improper positive finite head `fin (b + 1)` (with `fin (b + 1) ≤ t.label`). -/
theorem classify_leaf_move : ∀ t : Tree,
    t = .node (.fin 0) [] ∨
    (∃ ts' : List Tree, ChopInTree t ts') ∨
    (∃ (b : ℕ) (ctx : Tree → Tree),
      t = ctx (.node (.fin (b + 1)) []) ∧
      Label.fin (b + 1) ≤ t.label ∧
      ImproperHeadCtx b ctx) := by
  intro t
  induction t using Tree.induction with
  | hnode a cs ih =>
    match cs with
    | [] =>
      cases a with
      | fin k =>
        cases k with
        | zero => exact Or.inl rfl
        | succ b =>
          exact Or.inr (Or.inr ⟨b, id, rfl, Label.le_refl _, ImproperHeadCtx.hole⟩)
      | omega =>
        exact Or.inr (Or.inl ⟨[.node (.fin 0) []], ChopInTree.omega (OmegaChop.here 0)⟩)
    | c :: cr =>
      rcases ih c (by simp) with rfl | ⟨cs', hc⟩ | ⟨b, ctx, hceq, _, hctx⟩
      · exact Or.inr (Or.inl ⟨List.replicate 1 (.node a ([] ++ cr)),
          ChopInTree.kp (KPChop.here a [] cr 0)⟩)
      · exact Or.inr (Or.inl ⟨[.node a ([] ++ cs' ++ cr)], chopInTree_lift a [] cr hc⟩)
      · rcases Label.lt_or_le a (Label.fin (b + 1)) with hlt | hle
        · subst hceq
          exact Or.inr (Or.inl ⟨
            [.node a ([] ++ ctx (.node (.fin b) [ctx (.node (.fin 0) [])]) :: cr)],
            ChopInTree.pos (OkadaPosChop.here b a [] cr ctx hlt hctx)⟩)
        · exact Or.inr (Or.inr ⟨b, fun s => .node a ([] ++ ctx s :: cr),
            by simp [hceq], hle, ImproperHeadCtx.step a [] cr ctx hle hctx⟩)

/- Clean mutual recursion for finding a trunk-preserving Okada step outside `r`/`rs`. -/
mutual
theorem find_step_tree {r t : Tree} (ht : TreeTrunk r t) (hne : r ≠ t) :
    (∃ ts' : List Tree, ChopInTree t ts' ∧ ForestTrunk [r] ts') ∨
    (∃ (b : ℕ) (ctx : Tree → Tree),
      t = ctx (.node (.fin (b + 1)) []) ∧
      Label.fin (b + 1) ≤ t.label ∧
      ImproperHeadCtx b ctx ∧
      ∀ s, TreeTrunk r (ctx s)) := by
  cases ht with
  | @node a rs ts hfs =>
    have hfsne : rs ≠ ts := fun heq => hne (by rw [heq])
    rcases find_step_forest hfs hfsne with
      ⟨l, r', u, us', hts, hu, htr⟩ |
      ⟨l, r', u, b, ctx, hts, hueq, hule, hctx, htr⟩
    · subst hts
      rcases hu with ⟨rfl, rfl⟩ | hchop
      · refine Or.inl ⟨List.replicate 1 (.node a (l ++ r')),
          ChopInTree.kp (KPChop.here a l r' 0), ?_⟩
        simpa using ForestTrunk.cons (TreeTrunk.node a htr) ForestTrunk.nil
      · refine Or.inl ⟨[.node a (l ++ us' ++ r')], chopInTree_lift a l r' hchop, ?_⟩
        exact ForestTrunk.cons (TreeTrunk.node a htr) ForestTrunk.nil
    · subst hts
      rcases Label.lt_or_le a (Label.fin (b + 1)) with hlt | hle
      · subst hueq
        refine Or.inl ⟨
          [.node a (l ++ ctx (.node (.fin b) [ctx (.node (.fin 0) [])]) :: r')],
          ChopInTree.pos (OkadaPosChop.here b a l r' ctx hlt hctx), ?_⟩
        exact ForestTrunk.cons
          (TreeTrunk.node a (htr (.node (.fin b) [ctx (.node (.fin 0) [])])))
          ForestTrunk.nil
      · exact Or.inr ⟨b, fun s => .node a (l ++ ctx s :: r'),
          by simp [hueq], hle, ImproperHeadCtx.step a l r' ctx hle hctx,
          fun s => TreeTrunk.node a (htr s)⟩

theorem find_step_forest {rs ts : Hydra} (hfs : ForestTrunk rs ts) (hne : rs ≠ ts) :
    (∃ (l r : Hydra) (u : Tree) (us' : List Tree),
      ts = l ++ u :: r ∧
      (u = .node (.fin 0) [] ∧ us' = [] ∨ ChopInTree u us') ∧
      ForestTrunk rs (l ++ us' ++ r)) ∨
    (∃ (l r : Hydra) (u : Tree) (b : ℕ) (ctx : Tree → Tree),
      ts = l ++ u :: r ∧
      u = ctx (.node (.fin (b + 1)) []) ∧
      Label.fin (b + 1) ≤ u.label ∧
      ImproperHeadCtx b ctx ∧
      ∀ s, ForestTrunk rs (l ++ ctx s :: r)) := by
  cases hfs with
  | nil => exact absurd rfl hne
  | @skip rs' ts' u hrest =>
    rcases classify_leaf_move u with rfl | ⟨us', hchop⟩ | ⟨b, ctx, hueq, hule, hctx⟩
    · exact Or.inl ⟨[], ts', .node (.fin 0) [], [], rfl, Or.inl ⟨rfl, rfl⟩, by simpa using hrest⟩
    · exact Or.inl ⟨[], ts', u, us', rfl, Or.inr hchop, by
        simpa using forestTrunk_skip_list us' hrest⟩
    · exact Or.inr ⟨[], ts', u, b, ctx, rfl, hueq, hule, hctx, fun s =>
        by simpa using ForestTrunk.skip (ctx s) hrest⟩
  | @cons r0 t0 rs' ts' ht0 hrest =>
    by_cases heq0 : r0 = t0
    · subst heq0
      have hrestne : rs' ≠ ts' := fun h => hne (by rw [h])
      rcases find_step_forest hrest hrestne with
        ⟨l, r', u, us', hts, hu, htr⟩ |
        ⟨l, r', u, b, ctx, hts, hueq, hule, hctx, htr⟩
      · subst hts
        exact Or.inl ⟨r0 :: l, r', u, us', rfl, hu, ForestTrunk.cons (treeTrunk_refl r0) htr⟩
      · subst hts
        exact Or.inr ⟨r0 :: l, r', u, b, ctx, rfl, hueq, hule, hctx, fun s =>
          ForestTrunk.cons (treeTrunk_refl r0) (htr s)⟩
    · rcases find_step_tree ht0 heq0 with
        ⟨t0s', hchop, htr'⟩ |
        ⟨b, ctx, ht0eq, hle, hctx, htr'⟩
      · exact Or.inl ⟨[], ts', t0, t0s', rfl, Or.inr hchop,
          by simpa using forestTrunk_append htr' hrest⟩
      · exact Or.inr ⟨[], ts', t0, b, ctx, rfl, ht0eq, hle, hctx, fun s =>
          by simpa using ForestTrunk.cons (htr' s) hrest⟩
end

/-- Lemma `lem_trunk` (arXiv:2612.29269v1):
    If `H ∈ ℋ_0` is terminating under Okada's rule and `R` is a trunk of `H`,
    then there exists an Okada battle sequence transforming `H` into `R`. -/
theorem lem_trunk {R H : Hydra} (hH : ProperHydra (Label.fin 0) H)
    (hacc : Acc (fun x y => OkadaStep y x) H) (htr : ForestTrunk R H) :
    Relation.ReflTransGen OkadaStep H R := by
  induction hacc with
  | intro H _ ih =>
    by_cases heq : R = H
    · subst heq; exact Relation.ReflTransGen.refl
    · rcases find_step_forest htr heq with
        ⟨l, r, u, us', hsplit, hu, htr'⟩ |
        ⟨l, r, u, b, _, hsplit, _, hule, _, _⟩
      · subst hsplit
        have hstep : OkadaStep (l ++ u :: r) (l ++ us' ++ r) := by
          rcases hu with ⟨rfl, rfl⟩ | hchop
          · simpa using OkadaStep.zeroRoot l r
          · exact okadaStep_of_chopInTree hchop l r
        exact Relation.ReflTransGen.head hstep
          (ih (l ++ us' ++ r) hstep (okadaStep_proper hH hstep) htr')
      · subst hsplit
        have hu0 : u.label ≤ Label.fin 0 := hH u (by simp)
        have hbad : Label.fin (b + 1) ≤ Label.fin 0 := Label.le_trans hule hu0
        simp only [Label.fin_le_fin] at hbad
        omega

/-! ### `lem_lower_to_0` -/

/-- A one-hole tree context for locating a head inside a rooted tree. -/
inductive OkadaTreeCtx : (Tree → Tree) → Prop
  | hole : OkadaTreeCtx id
  | node (a : Label) (cl cr : List Tree) (ctx : Tree → Tree) :
      OkadaTreeCtx ctx →
      OkadaTreeCtx (fun s => .node a (cl ++ ctx s :: cr))

/-- A one-hole forest context whose outer root has label `fin 0` (so every positive
    finite label placed in the hole has a strictly smaller ancestor). -/
inductive OkadaForestCtx : (Tree → Hydra) → Prop
  | root (l r : Hydra) (cl cr : List Tree) (ctx : Tree → Tree) :
      OkadaTreeCtx ctx →
      OkadaForestCtx (fun s => l ++ .node (.fin 0) (cl ++ ctx s :: cr) :: r)

theorem okadaTreeCtx_trunk {ctx : Tree → Tree} (h : OkadaTreeCtx ctx)
    {r t : Tree} (ht : TreeTrunk r t) : TreeTrunk (ctx r) (ctx t) := by
  induction h with
  | hole => exact ht
  | node a cl cr ctx _ ih =>
    refine TreeTrunk.node a ?_
    have hcl := forestTrunk_refl cl
    have hcr := forestTrunk_refl cr
    simpa [List.append_assoc] using forestTrunk_append hcl (ForestTrunk.cons ih hcr)

theorem okadaForestCtx_trunk {ctx : Tree → Hydra} (h : OkadaForestCtx ctx)
    {r t : Tree} (ht : TreeTrunk r t) : ForestTrunk (ctx r) (ctx t) := by
  cases h with
  | root l r' cl cr ctx' hctx' =>
    have hmid : TreeTrunk (.node (.fin 0) (cl ++ ctx' r :: cr))
                          (.node (.fin 0) (cl ++ ctx' t :: cr)) :=
      TreeTrunk.node (.fin 0)
        (forestTrunk_append (forestTrunk_refl cl)
          (ForestTrunk.cons (okadaTreeCtx_trunk hctx' ht) (forestTrunk_refl cr)))
    exact forestTrunk_append (forestTrunk_refl l) (ForestTrunk.cons hmid (forestTrunk_refl r'))

theorem okadaTreeCtx_omega {ctx : Tree → Tree} (h : OkadaTreeCtx ctx) {t t' : Tree}
    (hom : OmegaChop t t') : OmegaChop (ctx t) (ctx t') := by
  induction h with
  | hole => exact hom
  | node a cl cr ctx _ ih => exact OmegaChop.step a cl cr (ctx t) (ctx t') ih

theorem okadaForestCtx_omega {ctx : Tree → Hydra} (h : OkadaForestCtx ctx) {t t' : Tree}
    (hom : OmegaChop t t') : OkadaStep (ctx t) (ctx t') := by
  cases h with
  | root l r cl cr ctx' hctx' =>
    exact OkadaStep.omega l r _ _
      (OmegaChop.step (.fin 0) cl cr (ctx' t) (ctx' t') (okadaTreeCtx_omega hctx' hom))

/-- Given an `OkadaTreeCtx` holding `.node (fin (b + 1)) []`, either there is an ancestor
    strictly below `fin (b + 1)` (giving an `OkadaPosChop` replacing the leaf by
    `.node (fin b) [sub]`), or every node along the context has label `≥ fin (b + 1)`. -/
theorem okadaTreeCtx_pos_step (b : ℕ) {ctx : Tree → Tree} (h : OkadaTreeCtx ctx) :
    (∃ sub : Tree, OkadaPosChop (ctx (.node (.fin (b + 1)) []))
                                (ctx (.node (.fin b) [sub]))) ∨
    ImproperHeadCtx b ctx := by
  induction h with
  | hole =>
    exact Or.inr ImproperHeadCtx.hole
  | node a cl cr ctx' _ ih =>
    rcases ih with ⟨sub, hpos⟩ | himp
    · exact Or.inl ⟨sub, OkadaPosChop.step a cl cr _ _ hpos⟩
    · rcases Label.lt_or_le a (Label.fin (b + 1)) with hlt | hle
      · exact Or.inl ⟨ctx' (.node (.fin 0) []), OkadaPosChop.here b a cl cr ctx' hlt himp⟩
      · exact Or.inr (ImproperHeadCtx.step a cl cr ctx' hle himp)

/-- Lemma `lem_lower_to_0` (arXiv:2612.29269v1):
    In a terminating Okada hydra, any head in `ctx` can be lowered to label `0`
    while leaving the rest of the hydra unchanged. -/
theorem lem_lower_to_0 (ctx : Tree → Hydra) (hctx : OkadaForestCtx ctx)
    (m : Label) (hP : ProperHydra (.fin 0) (ctx (.node m [])))
    (hacc : Acc (fun x y => OkadaStep y x) (ctx (.node m []))) :
    Relation.ReflTransGen OkadaStep (ctx (.node m [])) (ctx (.node (.fin 0) [])) := by
  cases m with
  | omega =>
    exact Relation.ReflTransGen.single (okadaForestCtx_omega hctx (OmegaChop.here 0))
  | fin k =>
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ b ih =>
      -- Perform one `OkadaPosChop` step on `.node (fin (b + 1)) []` → `.node (fin b) [sub]`.
      have hstep_ex : ∃ sub : Tree,
          OkadaStep (ctx (.node (.fin (b + 1)) [])) (ctx (.node (.fin b) [sub])) := by
        cases hctx with
        | root l r cl cr ctx' hctx' =>
          rcases okadaTreeCtx_pos_step b hctx' with ⟨sub, hpos⟩ | himp
          · exact ⟨sub, OkadaStep.pos l r _ _ (OkadaPosChop.step (.fin 0) cl cr _ _ hpos)⟩
          · exact ⟨ctx' (.node (.fin 0) []),
              OkadaStep.pos l r _ _ (OkadaPosChop.here b (.fin 0) cl cr ctx' (by simp) himp)⟩
      rcases hstep_ex with ⟨sub, hstep1⟩
      have hacc1 := Acc.inv hacc hstep1
      have hP1 := okadaStep_proper hP hstep1
      have htr : ForestTrunk (ctx (.node (.fin b) [])) (ctx (.node (.fin b) [sub])) :=
        okadaForestCtx_trunk hctx (TreeTrunk.node (.fin b) (ForestTrunk.skip sub ForestTrunk.nil))
      have hprune : Relation.ReflTransGen OkadaStep
          (ctx (.node (.fin b) [sub])) (ctx (.node (.fin b) [])) :=
        lem_trunk hP1 hacc1 htr
      have hrest : Relation.ReflTransGen OkadaStep
          (ctx (.node (.fin b) [])) (ctx (.node (.fin 0) [])) :=
        ih (okadaStep_reflTransGen_proper hP1 hprune)
           (acc_okada_of_reflTransGen hacc1 hprune)
      exact Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.trans hprune hrest)

/-! ### The `H ↦ Ĥ` translation and simulation lemmas -/

mutual
/-- Translate a tree `t` into `t̂` by inserting an `m`-labeled node between every
    non-leaf vertex and its children. -/
def hatTree (m : Label) : Tree → Tree
  | .node a [] => .node a []
  | .node a (c :: cs) => .node a [.node m (hatForest m (c :: cs))]

/-- Elementwise `hatTree m` on a list of trees. -/
def hatForest (m : Label) : List Tree → List Tree
  | [] => []
  | t :: ts => hatTree m t :: hatForest m ts
end

theorem hatForest_eq_map (m : Label) (ts : List Tree) :
    hatForest m ts = ts.map (hatTree m) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [hatForest, ih]

/-- Translate a forest `H` into `Ĥ`. -/
def hatHydra (m : Label) (H : Hydra) : Hydra := H.map (hatTree m)

@[simp] theorem hatTree_nil (m a : Label) : hatTree m (.node a []) = .node a [] := by
  simp [hatTree]

theorem hatTree_cons (m a : Label) (c : Tree) (cs : List Tree) :
    hatTree m (.node a (c :: cs)) = .node a [.node m ((c :: cs).map (hatTree m))] := by
  simp [hatTree, hatForest_eq_map]

theorem hatTree_append_cons (m a : Label) (cl cr : List Tree) (c : Tree) :
    hatTree m (.node a (cl ++ c :: cr)) =
      .node a [.node m (cl.map (hatTree m) ++ hatTree m c :: cr.map (hatTree m))] := by
  cases cl with
  | nil => simp [hatTree_cons]
  | cons x xs => simp [hatTree_cons, List.map_append]

theorem hatTree_label (m : Label) (t : Tree) : (hatTree m t).label = t.label := by
  cases t with
  | node a cs =>
    cases cs with
    | nil => simp [hatTree_nil, Tree.label]
    | cons c cs => simp [hatTree_cons, Tree.label]

theorem hatHydra_proper {m a : Label} {H : Hydra} (h : ProperHydra a H) :
    ProperHydra a (hatHydra m H) := by
  intro x hx
  simp only [hatHydra, List.mem_map] at hx
  rcases hx with ⟨t, ht, rfl⟩
  rw [hatTree_label]
  exact h t ht

theorem replaceImproperHead_hat {m : Label} {b : ℕ} {s t t' : Tree}
    (hbm : Label.fin (b + 1) ≤ m) (h : ReplaceImproperHead b s t t') :
    ReplaceImproperHead b (hatTree m s) (hatTree m t) (hatTree m t') := by
  induction h with
  | here => simp only [hatTree_nil]; exact ReplaceImproperHead.here
  | step a cl cr c c' ha _ ih =>
    rw [hatTree_append_cons, hatTree_append_cons]
    exact ReplaceImproperHead.step a [] [] _ _ ha
      (ReplaceImproperHead.step m (cl.map (hatTree m)) (cr.map (hatTree m))
        (hatTree m c) (hatTree m c') hbm ih)

theorem improperHeadCtx_hat {m : Label} {b : ℕ} {ctx : Tree → Tree}
    (hbm : Label.fin (b + 1) ≤ m) (hctx : ImproperHeadCtx b ctx) :
    ∃ ctxHat : Tree → Tree,
      ImproperHeadCtx b ctxHat ∧
      ∀ s : Tree, hatTree m (ctx s) = ctxHat (hatTree m s) := by
  induction hctx with
  | hole =>
    exact ⟨id, ImproperHeadCtx.hole, fun _ => rfl⟩
  | step a cl cr ctx' ha _ ih =>
    rcases ih with ⟨ctxHat, hHat, hEq⟩
    refine ⟨fun s => .node a [.node m (cl.map (hatTree m) ++ ctxHat s :: cr.map (hatTree m))],
      ImproperHeadCtx.step a [] [] _ ha
        (ImproperHeadCtx.step m (cl.map (hatTree m)) (cr.map (hatTree m)) ctxHat hbm hHat), ?_⟩
    intro s
    rw [hatTree_append_cons, hEq s]

theorem buchholzPosChop_hat {m : Label} {t t' : Tree}
    (ht : t.allLabelsLe m) (h : BuchholzPosChop t t') :
    OkadaPosChop (hatTree m t) (hatTree m t') := by
  induction h with
  | here b a cl cr ctx hlt hctx =>
    simp only [Tree.allLabelsLe] at ht
    rcases ht with ⟨_, hch⟩
    let c := ctx (.node (.fin (b + 1)) [])
    have h1 : ReplaceImproperHead b (.node (.fin 0) []) c (ctx (.node (.fin 0) [])) :=
      improperHeadCtx_replace hctx (.node (.fin 0) [])
    have hbm : Label.fin (b + 1) ≤ m := by
      have aux : ∀ (u u' : Tree), ReplaceImproperHead b (.node (.fin 0) []) u u' →
          u.allLabelsLe m → Label.fin (b + 1) ≤ m := by
        intro u u' hr hu
        induction hr with
        | here => simp only [Tree.allLabelsLe] at hu; exact hu.1
        | step ra _ _ _ _ hle _ _ =>
          simp only [Tree.allLabelsLe] at hu
          exact Label.le_trans hle hu.1
      exact aux c (ctx (.node (.fin 0) [])) h1 (hch c (by simp [c]))
    rcases improperHeadCtx_hat hbm hctx with ⟨ctxHat, hHat, hEq⟩
    let outerCtx : Tree → Tree :=
      fun s => .node m (cl.map (hatTree m) ++ ctxHat s :: cr.map (hatTree m))
    have hOuter : ImproperHeadCtx b outerCtx :=
      ImproperHeadCtx.step m (cl.map (hatTree m)) (cr.map (hatTree m)) ctxHat hbm hHat
    have hStep := OkadaPosChop.here b a [] [] outerCtx hlt hOuter
    have hLhs :
        hatTree m (.node a (cl ++ ctx (.node (.fin (b + 1)) []) :: cr)) =
        .node a ([] ++ outerCtx (.node (.fin (b + 1)) []) :: []) := by
      rw [hatTree_append_cons, hEq (.node (.fin (b + 1)) []), hatTree_nil]
      rfl
    have hRhs :
        hatTree m (.node a
          (cl ++ ctx (.node (.fin b) (cl ++ ctx (.node (.fin 0) []) :: cr)) :: cr)) =
        .node a ([] ++ outerCtx (.node (.fin b) [outerCtx (.node (.fin 0) [])]) :: []) := by
      rw [hatTree_append_cons, hEq]
      simp only [outerCtx, hatTree_append_cons, hEq (.node (.fin 0) []), hatTree_nil,
        List.nil_append]
    rwa [hLhs, hRhs]
  | step a cl cr c c' _ ih =>
    simp only [Tree.allLabelsLe] at ht
    rcases ht with ⟨_, hch⟩
    rw [hatTree_append_cons, hatTree_append_cons]
    exact OkadaPosChop.step a [] [] _ _
      (OkadaPosChop.step m (cl.map (hatTree m)) (cr.map (hatTree m))
        (hatTree m c) (hatTree m c') (ih (hch c (by simp))))

theorem omegaChop_hat {m : Label} {t t' : Tree} (h : OmegaChop t t') :
    OmegaChop (hatTree m t) (hatTree m t') := by
  induction h with
  | here n => simp only [hatTree_nil]; exact OmegaChop.here n
  | step a cl cr c c' _ ih =>
    rw [hatTree_append_cons, hatTree_append_cons]
    exact OmegaChop.step a [] [] _ _
      (OmegaChop.step m (cl.map (hatTree m)) (cr.map (hatTree m))
        (hatTree m c) (hatTree m c') ih)

/-- Observation `obs_sim_nonzero` (arXiv:2612.29269v1):
    Chopping a nonzero head in `H` under Buchholz's rule is simulated by a
    single Okada step on `hatHydra m H`. -/
theorem obs_sim_nonzero_pos {m : Label} {l r : Hydra} {t t' : Tree}
    (ht : t.allLabelsLe m) (hp : BuchholzPosChop t t') :
    OkadaStep (hatHydra m (l ++ t :: r)) (hatHydra m (l ++ t' :: r)) := by
  simpa [hatHydra, List.map_append] using
    OkadaStep.pos (l.map (hatTree m)) (r.map (hatTree m))
      (hatTree m t) (hatTree m t') (buchholzPosChop_hat ht hp)

theorem obs_sim_nonzero_omega {m : Label} {l r : Hydra} {t t' : Tree}
    (hom : OmegaChop t t') :
    OkadaStep (hatHydra m (l ++ t :: r)) (hatHydra m (l ++ t' :: r)) := by
  simpa [hatHydra, List.map_append] using
    OkadaStep.omega (l.map (hatTree m)) (r.map (hatTree m))
      (hatTree m t) (hatTree m t') (omegaChop_hat hom)

/-- A tree context taking a list of sibling subtrees (for lifting `KPChop`). -/
inductive ListCtxTree : (List Tree → Tree) → Prop
  | here (a : Label) (cl cr : List Tree) :
      ListCtxTree (fun xs => .node a (cl ++ xs ++ cr))
  | step (a : Label) (cl cr : List Tree) (ctx : List Tree → Tree) :
      ListCtxTree ctx →
      ListCtxTree (fun xs => .node a (cl ++ ctx xs :: cr))

/-- Forest context taking a list of sibling subtrees, exposing the `fin 0` outer root label. -/
inductive KPZeroCtx : (List Tree → Hydra) → Prop
  | root (l r : Hydra) : KPZeroCtx (fun xs => l ++ xs ++ r)
  | inRoot (l r : Hydra) (cl cr : List Tree) (ctx : List Tree → Tree) :
      ListCtxTree ctx →
      KPZeroCtx (fun xs => l ++ .node (.fin 0) (cl ++ ctx xs :: cr) :: r)

theorem kpZeroCtx_to_okadaForestCtx {ctx : List Tree → Hydra} (hctx : KPZeroCtx ctx)
    {a : Label} (ha : ∀ l r, ctx = (fun xs => l ++ xs ++ r) → a = Label.fin 0)
    (leftSib rightSib : List Tree) :
    OkadaForestCtx (fun s => ctx [.node a (leftSib ++ s :: rightSib)]) := by
  cases hctx with
  | root l r =>
    have := ha l r rfl; subst this
    simpa [List.append_assoc] using
      OkadaForestCtx.root l r leftSib rightSib id OkadaTreeCtx.hole
  | inRoot l r cl cr ctxT hT =>
    have build : ∀ {cT : List Tree → Tree}, ListCtxTree cT →
        OkadaTreeCtx (fun s => cT [.node a (leftSib ++ s :: rightSib)]) := by
      intro cT hcT
      induction hcT with
      | here p pl pr =>
        have h1 := OkadaTreeCtx.node a leftSib rightSib id OkadaTreeCtx.hole
        simpa [List.append_assoc] using OkadaTreeCtx.node p pl pr _ h1
      | step p pl pr c' _ ih =>
        simpa [List.append_assoc] using OkadaTreeCtx.node p pl pr _ ih
    exact OkadaForestCtx.root l r cl cr _ (build hT)

theorem kpZeroCtx_kp {ctx : List Tree → Hydra} (hctx : KPZeroCtx ctx)
    {t : Tree} {ts' : List Tree} (hkp : KPChop t ts') :
    OkadaStep (ctx [t]) (ctx ts') := by
  cases hctx with
  | root l r =>
    simpa [List.append_assoc] using OkadaStep.kp l r t ts' hkp
  | inRoot l r cl cr ctxT hT =>
    have lift : ∀ {cT : List Tree → Tree}, ListCtxTree cT → KPChop (cT [t]) [cT ts'] := by
      intro cT hcT
      induction hcT with
      | here a pl pr =>
        simpa [List.append_assoc] using KPChop.step a pl pr t ts' hkp
      | step a pl pr c' _ ih =>
        simpa [List.append_assoc] using KPChop.step a pl pr (c' [t]) [c' ts'] ih
    simpa [List.append_assoc] using
      OkadaStep.kp l r (.node (.fin 0) (cl ++ ctxT [t] :: cr))
        [.node (.fin 0) (cl ++ ctxT ts' :: cr)]
        (by simpa [List.append_assoc] using
          KPChop.step (.fin 0) cl cr (ctxT [t]) [ctxT ts'] (lift hT))

theorem kpZeroCtx_trunk_single {ctx : List Tree → Hydra} (hctx : KPZeroCtx ctx)
    {r t : Tree} (ht : TreeTrunk r t) : ForestTrunk (ctx [r]) (ctx [t]) := by
  cases hctx with
  | root l r' =>
    simpa [List.append_assoc] using
      forestTrunk_append (forestTrunk_refl l) (ForestTrunk.cons ht (forestTrunk_refl r'))
  | inRoot l r' cl cr ctxT hT =>
    have lift : ∀ {cT : List Tree → Tree}, ListCtxTree cT → TreeTrunk (cT [r]) (cT [t]) := by
      intro cT hcT
      induction hcT with
      | here a pl pr =>
        exact TreeTrunk.node a (by
          simpa [List.append_assoc] using
            forestTrunk_append (forestTrunk_refl pl) (ForestTrunk.cons ht (forestTrunk_refl pr)))
      | step a pl pr c' _ ih =>
        exact TreeTrunk.node a
          (forestTrunk_append (forestTrunk_refl pl) (ForestTrunk.cons ih (forestTrunk_refl pr)))
    exact forestTrunk_append (forestTrunk_refl l)
      (ForestTrunk.cons
        (TreeTrunk.node (.fin 0)
          (forestTrunk_append (forestTrunk_refl cl)
            (ForestTrunk.cons (lift hT) (forestTrunk_refl cr))))
        (forestTrunk_refl r'))

/-- Simulate `KPChop t ts'` inside any `KPZeroCtx` using `TransGen OkadaStep`! -/
theorem lem_sim_kp_ctx {m : Label} {t : Tree} {ts' : List Tree} (hkp : KPChop t ts') :
    ∀ {ctx : List Tree → Hydra}, KPZeroCtx ctx →
      (∀ l r, ctx = (fun xs => l ++ xs ++ r) → t.label = Label.fin 0) →
      ProperHydra (.fin 0) (ctx [hatTree m t]) →
      Acc (fun x y => OkadaStep y x) (ctx [hatTree m t]) →
      Relation.TransGen OkadaStep (ctx [hatTree m t]) (ctx (ts'.map (hatTree m))) := by
  induction hkp with
  | here a cl cr n =>
    intro ctx hctx ha0 hP hacc
    rw [hatTree_append_cons] at hP hacc ⊢
    let rest := cl.map (hatTree m) ++ cr.map (hatTree m)
    by_cases hrest : rest = []
    · -- `u` was the only child of `v`: 3 steps!
      have hcl : cl = [] := by
        have := congrArg List.isEmpty hrest
        cases cl <;> cases cr <;> simp [rest] at hrest
        rfl
      have hcr : cr = [] := by
        cases cl <;> cases cr <;> simp [rest] at hrest
        rfl
      subst hcl hcr
      simp only [List.map_nil, List.nil_append, List.append_nil, hatTree_nil] at hP hacc ⊢
      -- Step 1: chop `u` (param 0) -> `ctx [.node a [.node m []]]`.
      have hs1 : OkadaStep (ctx [.node a [.node m [.node (.fin 0) []]]])
                           (ctx [.node a [.node m []]]) :=
        kpZeroCtx_kp hctx
          (KPChop.step a [] [] (.node m [.node (.fin 0) []]) [.node m []]
            (KPChop.here m [] [] 0))
      have hP1 := okadaStep_proper hP hs1
      have hacc1 := Acc.inv hacc hs1
      -- Step 2: lower `.node m []` to `.node (.fin 0) []`.
      have hof : OkadaForestCtx (fun s => ctx [.node a ([] ++ s :: [])]) :=
        kpZeroCtx_to_okadaForestCtx hctx ha0 [] []
      have hs2 : Relation.ReflTransGen OkadaStep
          (ctx [.node a [.node m []]]) (ctx [.node a [.node (.fin 0) []]]) := by
        simpa using lem_lower_to_0 (fun s => ctx [.node a ([] ++ s :: [])]) hof m
          (by simpa using hP1) (by simpa using hacc1)
      -- Step 3: chop `.node (.fin 0) []` (param n) -> `ctx (List.replicate (n + 1) (.node a []))`.
      have hs3 : OkadaStep (ctx [.node a [.node (.fin 0) []]])
                           (ctx (List.replicate (n + 1) (.node a []))) := by
        simpa using kpZeroCtx_kp hctx (KPChop.here a [] [] n)
      have hmap : (List.replicate (n + 1) (Tree.node a [])).map (hatTree m) =
          List.replicate (n + 1) (Tree.node a []) := by
        simp [List.map_replicate]
      rw [hmap]
      exact Relation.TransGen.head' hs1 (Relation.ReflTransGen.tail hs2 hs3)
    · -- `v` has other children besides `u`: 4 steps!
      have hrest_nonempty : ∃ x xs, rest = x :: xs := by
        cases h : rest with
        | nil => exact absurd h hrest
        | cons x xs => exact ⟨x, xs, rfl⟩
      rcases hrest_nonempty with ⟨rx, rxs, hreq⟩
      -- Step 1: chop `u` (param 1) -> `ctx [.node a [.node m rest, .node m rest]]`.
      have hs1 : OkadaStep
          (ctx [.node a [.node m (cl.map (hatTree m) ++ .node (.fin 0) [] :: cr.map (hatTree m))]])
          (ctx [.node a [.node m rest, .node m rest]]) := by
        simpa [rest, List.replicate_succ] using kpZeroCtx_kp hctx
          (KPChop.step a [] []
            (.node m (cl.map (hatTree m) ++ .node (.fin 0) [] :: cr.map (hatTree m)))
            (List.replicate 2 (.node m rest))
            (KPChop.here m (cl.map (hatTree m)) (cr.map (hatTree m)) 1))
      have hP1 := okadaStep_proper hP hs1
      have hacc1 := Acc.inv hacc hs1
      -- Step 2: prune children of the second `.node m rest` via `lem_trunk`.
      have htr : ForestTrunk
          (ctx [.node a [.node m rest, .node m []]])
          (ctx [.node a [.node m rest, .node m rest]]) :=
        kpZeroCtx_trunk_single hctx
          (TreeTrunk.node a
            (ForestTrunk.cons (treeTrunk_refl (.node m rest))
              (ForestTrunk.cons (TreeTrunk.node m
                (by simpa using forestTrunk_skip_list rest ForestTrunk.nil))
                ForestTrunk.nil)))
      have hs2 : Relation.ReflTransGen OkadaStep
          (ctx [.node a [.node m rest, .node m rest]])
          (ctx [.node a [.node m rest, .node m []]]) :=
        lem_trunk hP1 hacc1 htr
      have hP2 := okadaStep_reflTransGen_proper hP1 hs2
      have hacc2 := acc_okada_of_reflTransGen hacc1 hs2
      -- Step 3: lower the second leaf `.node m []` to `.node (.fin 0) []`.
      have hof : OkadaForestCtx (fun s => ctx [.node a ([.node m rest] ++ s :: [])]) :=
        kpZeroCtx_to_okadaForestCtx hctx ha0 [.node m rest] []
      have hs3 : Relation.ReflTransGen OkadaStep
          (ctx [.node a [.node m rest, .node m []]])
          (ctx [.node a [.node m rest, .node (.fin 0) []]]) :=
        lem_lower_to_0 (fun s => ctx [.node a ([.node m rest] ++ s :: [])]) hof m hP2 hacc2
      -- Step 4: chop `.node (.fin 0) []` (param n).
      have hs4 : OkadaStep
          (ctx [.node a [.node m rest, .node (.fin 0) []]])
          (ctx (List.replicate (n + 1) (.node a [.node m rest]))) := by
        simpa using kpZeroCtx_kp hctx (KPChop.here a [.node m rest] [] n)
      have hhat_eq : hatTree m (.node a (cl ++ cr)) = .node a [.node m rest] := by
        have hmap_cc : (cl ++ cr).map (hatTree m) = rest := by simp [rest, List.map_append]
        cases hcc : cl ++ cr with
        | nil =>
          rw [hcc] at hmap_cc
          exact absurd hmap_cc.symm hrest
        | cons y ys =>
          rw [hatTree_cons, ← hcc, hmap_cc]
      have hmap_rep : (List.replicate (n + 1) (.node a (cl ++ cr))).map (hatTree m) =
          List.replicate (n + 1) (.node a [.node m rest]) := by
        rw [List.map_replicate, hhat_eq]
      rw [hmap_rep]
      exact Relation.TransGen.head' hs1
        (Relation.ReflTransGen.tail (Relation.ReflTransGen.trans hs2 hs3) hs4)
  | step a cl cr c cs' hinner ih =>
    intro ctx hctx ha0 hP hacc
    rw [hatTree_append_cons] at hP hacc ⊢
    let ctx' : List Tree → Hydra :=
      fun xs => ctx [.node a [.node m (cl.map (hatTree m) ++ xs ++ cr.map (hatTree m))]]
    have hctx' : KPZeroCtx ctx' := by
      cases hctx with
      | root l r =>
        have ha : a = Label.fin 0 := ha0 l r rfl
        subst ha
        let inner : List Tree → Tree :=
          fun xs => .node m (cl.map (hatTree m) ++ xs ++ cr.map (hatTree m))
        have hinnerCtx : ListCtxTree inner :=
          ListCtxTree.here m (cl.map (hatTree m)) (cr.map (hatTree m))
        simpa [ctx', inner, List.append_assoc] using
          KPZeroCtx.inRoot l r [] [] inner hinnerCtx
      | inRoot l r pl pr ctxT hT =>
        let inner : List Tree → Tree :=
          fun xs => .node a [.node m (cl.map (hatTree m) ++ xs ++ cr.map (hatTree m))]
        have hinner1 : ListCtxTree
            (fun xs => .node m (cl.map (hatTree m) ++ xs ++ cr.map (hatTree m))) :=
          ListCtxTree.here m (cl.map (hatTree m)) (cr.map (hatTree m))
        have hinner2 : ListCtxTree inner := ListCtxTree.step a [] [] _ hinner1
        have hcompose : ∀ {cT : List Tree → Tree}, ListCtxTree cT →
            ListCtxTree (fun xs => cT [inner xs]) := by
          intro cT hcT
          induction hcT with
          | here p ql qr =>
            simpa [List.append_assoc] using ListCtxTree.step p ql qr inner hinner2
          | step p ql qr c' _ ihc =>
            simpa [List.append_assoc] using ListCtxTree.step p ql qr _ ihc
        simpa [ctx', inner, List.append_assoc] using
          KPZeroCtx.inRoot l r pl pr _ (hcompose hT)
    have hlen_const : (ctx' []).length = (ctx' [.node (.fin 0) []]).length := by
      cases hctx <;> simp [ctx']
    have hres := ih hctx' (by
      intro l r heq
      rw [heq] at hlen_const
      simp at hlen_const) (by simpa [ctx'] using hP) (by simpa [ctx'] using hacc)
    have hhat_rhs : hatTree m (.node a (cl ++ cs' ++ cr)) =
        .node a [.node m (cl.map (hatTree m) ++ cs'.map (hatTree m) ++ cr.map (hatTree m))] := by
      have hne : cl ++ cs' ++ cr ≠ [] := by
        cases hinner with
        | here _ _ _ n => simp [List.replicate_succ]
        | step _ _ _ _ _ _ => simp
      cases hcc : cl ++ cs' ++ cr with
      | nil => exact absurd hcc hne
      | cons y ys =>
        rw [hatTree_cons, ← hcc]
        simp [List.map_append, List.append_assoc]
    simp only [List.map_cons, List.map_nil, hhat_rhs]
    simpa only [ctx', List.singleton_append, List.append_assoc] using hres

/-- Lemma `lem_sim_zero` (arXiv:2612.29269v1):
    A zero-label Buchholz step `H → H'` is simulated by a nonempty finite sequence
    of Okada steps transforming `hatHydra m H` into `hatHydra m H'`. -/
theorem lem_sim_zero_kp {m : Label} {l r : Hydra} {t : Tree} {ts' : List Tree}
    (hkp : KPChop t ts') (ht0 : t.label = Label.fin 0)
    (hP : ProperHydra (.fin 0) (hatHydra m (l ++ t :: r)))
    (hacc : Acc (fun x y => OkadaStep y x) (hatHydra m (l ++ t :: r))) :
    Relation.TransGen OkadaStep (hatHydra m (l ++ t :: r)) (hatHydra m (l ++ ts' ++ r)) := by
  have hctx : KPZeroCtx (fun xs => l.map (hatTree m) ++ xs ++ r.map (hatTree m)) :=
    KPZeroCtx.root (l.map (hatTree m)) (r.map (hatTree m))
  have hres := lem_sim_kp_ctx hkp hctx (fun _ _ _ => ht0)
    (by simpa [hatHydra, List.map_append] using hP)
    (by simpa [hatHydra, List.map_append] using hacc)
  simpa [hatHydra, List.map_append, List.append_assoc] using hres

theorem lem_sim_zero_root {m : Label} {l r : Hydra} :
    Relation.TransGen OkadaStep
      (hatHydra m (l ++ .node (.fin 0) [] :: r)) (hatHydra m (l ++ r)) := by
  exact Relation.TransGen.single (by
    simpa [hatHydra, List.map_append] using
      OkadaStep.zeroRoot (l.map (hatTree m)) (r.map (hatTree m)))

/-- Simulate any single Buchholz step on a proper hydra bounded by `m` via a nonempty
    sequence of Okada steps on its `hatHydra m` image. -/
theorem lem_sim_buchholz_step {m : Label} {H H' : Hydra}
    (hH : ProperHydra (Label.fin 0) H) (hAll : AllLabelsLe m H)
    (hOk : Acc (fun x y => OkadaStep y x) (hatHydra m H))
    (hstep : BuchholzStep H H') :
    Relation.TransGen OkadaStep (hatHydra m H) (hatHydra m H') := by
  cases hstep with
  | zeroRoot l r => exact lem_sim_zero_root
  | kp l r t ts' hkp =>
    have ht0 : t.label = Label.fin 0 := by
      have hle := hH t (by simp)
      cases htl : t.label with
      | fin k =>
        rw [htl] at hle
        simp only [Label.fin_le_fin] at hle
        simp [Nat.le_zero.mp hle]
      | omega => rw [htl] at hle; exact absurd hle Label.not_omega_le_fin
    exact lem_sim_zero_kp hkp ht0 (hatHydra_proper hH) hOk
  | omega l r t t' hom =>
    exact Relation.TransGen.single (obs_sim_nonzero_omega hom)
  | pos l r t t' hp =>
    have htLe : t.allLabelsLe m := hAll t (by simp)
    exact Relation.TransGen.single (obs_sim_nonzero_pos htLe hp)

/-- Lemma `lem_o_to_b` (arXiv:2612.29269v1):
    If there exists no infinite battle under Okada's rule (for proper hydras `ℋ_0`),
    then there exists no infinite battle under Buchholz's original rule. -/
theorem lem_o_to_b
    (hOkada : ∀ H : Hydra, ProperHydra (Label.fin 0) H → NoInfiniteBattle OkadaStep H) :
    ∀ H : Hydra, ProperHydra (Label.fin 0) H → NoInfiniteBattle BuchholzStep H := by
  intro H hH ⟨f, hf0, hstep⟩
  let m : Label := H.maxLabel
  have hAll : ∀ i : ℕ, AllLabelsLe m (f i) := by
    intro i
    induction i with
    | zero => rw [hf0]; exact allLabelsLe_maxLabel H
    | succ i ih => exact buchholzStep_allLabelsLe ih (hstep i)
  have hProp : ∀ i : ℕ, ProperHydra (Label.fin 0) (f i) := by
    intro i
    induction i with
    | zero => rw [hf0]; exact hH
    | succ i ih => exact levelStep_proper (n := 0) ih (hstep i)
  have hOkAcc : ∀ i : ℕ, Acc (fun x y => OkadaStep y x) (hatHydra m (f i)) :=
    fun i => acc_of_noInfiniteBattle (hOkada (hatHydra m (f i)) (hatHydra_proper (hProp i)))
  have hSim : ∀ i : ℕ,
      Relation.TransGen OkadaStep (hatHydra m (f i)) (hatHydra m (f (i + 1))) :=
    fun i => lem_sim_buchholz_step (hProp i) (hAll i) (hOkAcc i) (hstep i)
  have hTrAcc : Acc (fun x y => Relation.TransGen OkadaStep y x) (hatHydra m H) :=
    acc_transGen (hf0 ▸ hOkAcc 0)
  exact noInfiniteBattle_of_acc hTrAcc ⟨fun i => hatHydra m (f i), by simp [hf0], hSim⟩

end

end Papers.arxiv_2612_29269
