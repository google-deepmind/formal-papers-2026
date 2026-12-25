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
# Ordinal-Free Termination Proof (Section 2 of arXiv:2612.29269v1)

Released under Apache 2.0 license as described in the file LICENSE.

Formalization of Section 2 from:
  Gabriel Nivasch and Lior Shiboli,
  "A simple and full proof of termination of Buchholz hydras" (2026),
  arXiv:2612.29269v1, licensed under CC-BY-4.0
  (https://creativecommons.org/licenses/by/4.0/).

Proves:
- `lem_termin_components`: a forest is terminating iff every component is.
- `lem_add_root`: if `H` is terminating, then `(H)_a` is terminating for all `a ≤ ω`.
- `all_hydras_terminating`: every hydra `H ∈ ℋ_ω` is terminating under special moves.
- `thm_main`: no infinite battle exists in the Buchholz hydra game.
-/

namespace Papers.arxiv_2612_29269

@[expose] public section

/-- A `LevelStep` inside a single component lifts to any surrounding forest `l ++ · ++ r`. -/
theorem levelStep_context {n : ℕ} {l r H H' : Hydra} (h : LevelStep n H H') :
    LevelStep n (l ++ H ++ r) (l ++ H' ++ r) := by
  induction n generalizing H H' with
  | zero =>
    dsimp [LevelStep] at h ⊢
    cases h with
    | zeroRoot l' r' =>
      simpa [List.append_assoc] using BuchholzStep.zeroRoot (l ++ l') (r' ++ r)
    | kp l' r' t ts' hkp =>
      simpa [List.append_assoc] using BuchholzStep.kp (l ++ l') (r' ++ r) t ts' hkp
    | omega l' r' t t' hom =>
      simpa [List.append_assoc] using BuchholzStep.omega (l ++ l') (r' ++ r) t t' hom
    | pos l' r' t t' hp =>
      simpa [List.append_assoc] using BuchholzStep.pos (l ++ l') (r' ++ r) t t' hp
  | succ n ih =>
    rcases h with hprev | ⟨l', r', t, t', s, rfl, rfl, hsle, hsacc, hrep⟩
    · exact Or.inl (ih hprev)
    · refine Or.inr ⟨l ++ l', r' ++ r, t, t', s, ?_, ?_, hsle, hsacc, hrep⟩
      · simp [List.append_assoc]
      · simp [List.append_assoc]

theorem specialStep_context {l r H H' : Hydra} (h : SpecialStep H H') :
    SpecialStep (l ++ H ++ r) (l ++ H' ++ r) := by
  rcases h with ⟨n, hn⟩
  exact ⟨n, levelStep_context hn⟩

/-- Decompose `l ++ x :: r = H₁ ++ H₂` into whether `x` lies in `H₁` or `H₂`. -/
theorem list_append_elem_split {α : Type*} {l r H₁ H₂ : List α} {x : α}
    (h : l ++ x :: r = H₁ ++ H₂) :
    (∃ l₁ r₁, H₁ = l₁ ++ x :: r₁ ∧ l = l₁ ∧ r = r₁ ++ H₂) ∨
    (∃ l₂ r₂, H₂ = l₂ ++ x :: r₂ ∧ l = H₁ ++ l₂ ∧ r = r₂) := by
  induction H₁ generalizing l with
  | nil =>
    right
    exact ⟨l, r, h.symm, by simp, rfl⟩
  | cons a H₁ ih =>
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      left
      exact ⟨[], H₁, by simp [h.1], rfl, h.2⟩
    | cons b l' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨l₁, r₁, h1, hl, hr⟩ | ⟨l₂, r₂, h2, hl, hr⟩
      · left
        exact ⟨b :: l₁, r₁, by simp [h.1, h1], by simp [hl], hr⟩
      · right
        exact ⟨l₂, r₂, h2, by simp [h.1, hl], hr⟩

/-- If `[x] = l ++ y :: r`, then `l = []`, `x = y`, and `r = []`. -/
theorem list_singleton_eq_append_cons {α : Type*} {x y : α} {l r : List α}
    (h : [x] = l ++ y :: r) : l = [] ∧ x = y ∧ r = [] := by
  cases l with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.1, h.2.symm⟩
  | cons _ l' =>
    simp only [List.cons_append, List.cons.injEq] at h
    have hnil : l' ++ y :: r = [] := h.2.symm
    have hlen := congrArg List.length hnil
    simp at hlen

/-- No `BuchholzStep` can be taken from the empty hydra `[]`. -/
theorem buchholzStep_nil {H' : Hydra} (h : BuchholzStep [] H') : False := by
  generalize heq : ([] : Hydra) = H₀ at h
  cases h with
  | zeroRoot l r =>
    have := congrArg List.length heq; simp at this
  | kp l r t ts' _ =>
    have := congrArg List.length heq; simp at this
  | omega l r t t' _ =>
    have := congrArg List.length heq; simp at this
  | pos l r t t' _ =>
    have := congrArg List.length heq; simp at this

/-- Classify a single `BuchholzStep` out of a one-component hydra `[t]`. -/
theorem buchholzStep_single {t : Tree} {H' : Hydra} (h : BuchholzStep [t] H') :
    (t = .node (.fin 0) [] ∧ H' = []) ∨
    (∃ ts', KPChop t ts' ∧ H' = ts') ∨
    (∃ t', OmegaChop t t' ∧ H' = [t']) ∨
    (∃ t', BuchholzPosChop t t' ∧ H' = [t']) := by
  generalize heq : ([t] : Hydra) = H₀ at h
  cases h with
  | zeroRoot l r =>
    rcases list_singleton_eq_append_cons heq with ⟨rfl, ht, rfl⟩
    exact Or.inl ⟨ht, rfl⟩
  | kp l r u us' hkp =>
    rcases list_singleton_eq_append_cons heq with ⟨rfl, ht, rfl⟩
    subst ht
    exact Or.inr (Or.inl ⟨us', hkp, by simp⟩)
  | omega l r u u' hom =>
    rcases list_singleton_eq_append_cons heq with ⟨rfl, ht, rfl⟩
    subst ht
    exact Or.inr (Or.inr (Or.inl ⟨u', hom, rfl⟩))
  | pos l r u u' hp =>
    rcases list_singleton_eq_append_cons heq with ⟨rfl, ht, rfl⟩
    subst ht
    exact Or.inr (Or.inr (Or.inr ⟨u', hp, rfl⟩))

/-- Classify a `SpecialReplace` step out of a one-component hydra `[t]`. -/
theorem specialReplace_single {n : ℕ} {P : Tree → Prop} {t : Tree} {H' : Hydra}
    (h : SpecialReplace n P [t] H') :
    ∃ t' s, s.label ≤ Label.fin n ∧ P s ∧ ReplaceImproperHead n s t t' ∧ H' = [t'] := by
  rcases h with ⟨l, r, u, u', s, hsplit, hH', hsle, hPs, hrep⟩
  rcases list_singleton_eq_append_cons hsplit with ⟨rfl, ht, rfl⟩
  subst ht
  exact ⟨u', s, hsle, hPs, hrep, hH'⟩

theorem levelStep_append_cases {n : ℕ} {H₁ H₂ H' : Hydra}
    (h : LevelStep n (H₁ ++ H₂) H') :
    (∃ H₁', LevelStep n H₁ H₁' ∧ H' = H₁' ++ H₂) ∨
    (∃ H₂', LevelStep n H₂ H₂' ∧ H' = H₁ ++ H₂') := by
  induction n generalizing H₁ H₂ H' with
  | zero =>
    dsimp [LevelStep] at h ⊢
    generalize heq : H₁ ++ H₂ = H₀ at h
    cases h with
    | zeroRoot l r =>
      rcases list_append_elem_split heq.symm with
        ⟨l₁, r₁, h1, hl, hr⟩ | ⟨l₂, r₂, h2, hl, hr⟩
      · left
        exact ⟨l₁ ++ r₁, h1 ▸ BuchholzStep.zeroRoot l₁ r₁, by simp [hl, hr, List.append_assoc]⟩
      · right
        exact ⟨l₂ ++ r₂, h2 ▸ BuchholzStep.zeroRoot l₂ r₂, by simp [hl, hr, List.append_assoc]⟩
    | kp l r t ts' hkp =>
      rcases list_append_elem_split heq.symm with
        ⟨l₁, r₁, h1, hl, hr⟩ | ⟨l₂, r₂, h2, hl, hr⟩
      · left
        exact ⟨l₁ ++ ts' ++ r₁, h1 ▸ BuchholzStep.kp l₁ r₁ t ts' hkp,
          by simp [hl, hr, List.append_assoc]⟩
      · right
        exact ⟨l₂ ++ ts' ++ r₂, h2 ▸ BuchholzStep.kp l₂ r₂ t ts' hkp,
          by simp [hl, hr, List.append_assoc]⟩
    | omega l r t t' hom =>
      rcases list_append_elem_split heq.symm with
        ⟨l₁, r₁, h1, hl, hr⟩ | ⟨l₂, r₂, h2, hl, hr⟩
      · left
        exact ⟨l₁ ++ t' :: r₁, h1 ▸ BuchholzStep.omega l₁ r₁ t t' hom,
          by simp [hl, hr, List.append_assoc]⟩
      · right
        exact ⟨l₂ ++ t' :: r₂, h2 ▸ BuchholzStep.omega l₂ r₂ t t' hom,
          by simp [hl, hr, List.append_assoc]⟩
    | pos l r t t' hp =>
      rcases list_append_elem_split heq.symm with
        ⟨l₁, r₁, h1, hl, hr⟩ | ⟨l₂, r₂, h2, hl, hr⟩
      · left
        exact ⟨l₁ ++ t' :: r₁, h1 ▸ BuchholzStep.pos l₁ r₁ t t' hp,
          by simp [hl, hr, List.append_assoc]⟩
      · right
        exact ⟨l₂ ++ t' :: r₂, h2 ▸ BuchholzStep.pos l₂ r₂ t t' hp,
          by simp [hl, hr, List.append_assoc]⟩
  | succ n ih =>
    rcases h with hprev | ⟨l, r, t, t', s, hsplit, rfl, hsle, hsacc, hrep⟩
    · rcases ih hprev with ⟨H₁', h1, rfl⟩ | ⟨H₂', h2, rfl⟩
      · exact Or.inl ⟨H₁', Or.inl h1, rfl⟩
      · exact Or.inr ⟨H₂', Or.inl h2, rfl⟩
    · rcases list_append_elem_split hsplit.symm with
        ⟨l₁, r₁, h1, hl, hr⟩ | ⟨l₂, r₂, h2, hl, hr⟩
      · left
        exact ⟨l₁ ++ t' :: r₁, Or.inr ⟨l₁, r₁, t, t', s, h1, rfl, hsle, hsacc, hrep⟩,
          by simp [hl, hr, List.append_assoc]⟩
      · right
        exact ⟨l₂ ++ t' :: r₂, Or.inr ⟨l₂, r₂, t, t', s, h2, rfl, hsle, hsacc, hrep⟩,
          by simp [hl, hr, List.append_assoc]⟩

theorem specialStep_append_cases {H₁ H₂ H' : Hydra} (h : SpecialStep (H₁ ++ H₂) H') :
    (∃ H₁', SpecialStep H₁ H₁' ∧ H' = H₁' ++ H₂) ∨
    (∃ H₂', SpecialStep H₂ H₂' ∧ H' = H₁ ++ H₂') := by
  rcases h with ⟨n, hn⟩
  rcases levelStep_append_cases hn with ⟨H₁', h1, rfl⟩ | ⟨H₂', h2, rfl⟩
  · exact Or.inl ⟨H₁', ⟨n, h1⟩, rfl⟩
  · exact Or.inr ⟨H₂', ⟨n, h2⟩, rfl⟩

theorem terminating_of_append_left {H₁ H₂ : Hydra} (h : Terminating (H₁ ++ H₂)) :
    Terminating H₁ := by
  have aux : ∀ H, Terminating H → ∀ A B, H = A ++ B → Terminating A := by
    intro H hacc
    induction hacc with
    | intro H _ ih =>
      intro A B heq
      subst heq
      refine Acc.intro A (fun A' hstep => ?_)
      have hlift : SpecialStep (A ++ B) (A' ++ B) := by
        simpa [List.append_assoc] using (specialStep_context (l := []) (r := B) hstep)
      exact ih (A' ++ B) hlift A' B rfl
  exact aux (H₁ ++ H₂) h H₁ H₂ rfl

theorem terminating_of_append_right {H₁ H₂ : Hydra} (h : Terminating (H₁ ++ H₂)) :
    Terminating H₂ := by
  have aux : ∀ H, Terminating H → ∀ A B, H = A ++ B → Terminating B := by
    intro H hacc
    induction hacc with
    | intro H _ ih =>
      intro A B heq
      subst heq
      refine Acc.intro B (fun B' hstep => ?_)
      have hlift : SpecialStep (A ++ B) (A ++ B') := by
        simpa [List.append_assoc] using (specialStep_context (l := A) (r := []) hstep)
      exact ih (A ++ B') hlift A B' rfl
  exact aux (H₁ ++ H₂) h H₁ H₂ rfl

theorem terminating_append {H₁ H₂ : Hydra}
    (h1 : Terminating H₁) (h2 : Terminating H₂) : Terminating (H₁ ++ H₂) := by
  induction h1 generalizing H₂ with
  | intro H₁ _ ih1 =>
    induction h2 with
    | intro H₂ _ ih2 =>
      refine Acc.intro (H₁ ++ H₂) (fun H' hstep => ?_)
      rcases specialStep_append_cases hstep with ⟨H₁', hs1, rfl⟩ | ⟨H₂', hs2, rfl⟩
      · exact ih1 H₁' hs1 (Acc.intro H₂ (fun y hy => terminating_of_append_right (ih2 y hy)))
      · exact ih2 H₂' hs2

theorem terminating_nil : Terminating [] := by
  refine Acc.intro [] (fun H' hstep => ?_)
  rcases hstep with ⟨n, hn⟩
  induction n with
  | zero => exact (buchholzStep_nil hn).elim
  | succ n ih =>
    rcases hn with hprev | ⟨l, r, t, _, _, hsplit, _, _, _, _⟩
    · exact ih hprev
    · have := congrArg List.length hsplit; simp at this

theorem terminating_replicate {t : Tree} (k : ℕ) (ht : Terminating [t]) :
    Terminating (List.replicate k t) := by
  induction k with
  | zero => exact terminating_nil
  | succ k ih =>
    simpa [List.replicate_succ] using terminating_append ht ih

/-- Lemma `lem_termin_components`: a hydra `H` is terminating iff every component is. -/
theorem lem_termin_components (H : Hydra) :
    Terminating H ↔ ∀ t ∈ H, Terminating [t] := by
  induction H with
  | nil =>
    exact Iff.intro (fun _ _ ht => nomatch ht) (fun _ => terminating_nil)
  | cons t ts ih =>
    constructor
    · intro h x hx
      rcases List.mem_cons.mp hx with rfl | hxts
      · exact terminating_of_append_left (H₁ := [x]) (H₂ := ts) h
      · exact (ih.mp (terminating_of_append_right (H₁ := [t]) (H₂ := ts) h)) x hxts
    · intro hall
      have ht : Terminating [t] := hall t List.mem_cons_self
      have hts : Terminating ts := ih.mpr (fun x hx => hall x (List.mem_cons_of_mem t hx))
      simpa using terminating_append ht hts

/-- On hydras in `ℋ_n`, every `SpecialStep` is already a `LevelStep n`. -/
theorem levelStep_eq_on_proper {n m : ℕ} {H H' : Hydra}
    (hH : ProperHydra (Label.fin n) H) (h : LevelStep m H H') : LevelStep n H H' := by
  induction m generalizing H H' with
  | zero => exact levelStep_mono (Nat.zero_le n) h
  | succ m ih =>
    by_cases hmn : m + 1 ≤ n
    · exact levelStep_mono hmn h
    · rcases h with hprev | ⟨l, r, t, t', s, rfl, rfl, _, _, hrep⟩
      · exact ih hH hprev
      · have ht : t.label ≤ Label.fin n := hH t (by simp)
        cases hrep with
        | here =>
          simp only [Tree.label, Label.fin_le_fin] at ht
          omega
        | step a cl cr c c' ha _ =>
          simp only [Tree.label] at ht
          have hle : Label.fin (m + 1) ≤ Label.fin n := Label.le_trans ha ht
          simp only [Label.fin_le_fin] at hle
          omega

theorem acc_levelStep_of_terminating {n : ℕ} {H : Hydra}
    (hH : ProperHydra (Label.fin n) H) (ht : Terminating H) :
    Acc (fun x y => LevelStep n y x) H := by
  induction ht with
  | intro H _ ih =>
    refine Acc.intro H (fun H' hstep => ?_)
    have hsp : SpecialStep H H' := ⟨n, hstep⟩
    exact ih H' hsp (levelStep_proper hH hstep)

/-- Helper converting `Acc (LevelStep n)` on a hydra in `ℋ_n` back to `Terminating`. -/
theorem terminating_of_acc_levelStep {n : ℕ} {H : Hydra}
    (hH : ProperHydra (Label.fin n) H) (hacc : Acc (fun x y => LevelStep n y x) H) :
    Terminating H := by
  induction hacc with
  | intro H _ ih =>
    refine Acc.intro H (fun H' hstep => ?_)
    rcases hstep with ⟨m, hm⟩
    have hn : LevelStep n H H' := levelStep_eq_on_proper hH hm
    exact ih H' hn (levelStep_proper hH hn)

theorem specialStep_replaceImproperHead {b : ℕ} {s : Tree} {l r : Hydra} {t t' : Tree}
    (hsle : s.label ≤ Label.fin b) (hst : Terminating [s])
    (hrep : ReplaceImproperHead b s t t') :
    SpecialStep (l ++ t :: r) (l ++ t' :: r) := by
  have hps : ProperHydra (Label.fin b) [s] := fun x hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact hsle
  have hacc : Acc (fun x y => LevelStep b y x) [s] :=
    acc_levelStep_of_terminating hps hst
  exact ⟨b + 1, Or.inr ⟨l, r, t, t', s, rfl, rfl, hsle, hacc, hrep⟩⟩

private theorem no_chop_on_leaf {a : Label} {ts' : List Tree} (h : KPChop (.node a []) ts') :
    False := by
  generalize heq : Tree.node a [] = t at h
  cases h with
  | here _ cl _ _ =>
    injection heq with _ hcs
    have := congrArg List.length hcs; simp at this
  | step _ cl _ _ _ _ =>
    injection heq with _ hcs
    have := congrArg List.length hcs; simp at this

private theorem no_pos_chop_on_leaf {a : Label} {t' : Tree} (h : BuchholzPosChop (.node a []) t') :
    False := by
  generalize heq : Tree.node a [] = t at h
  cases h with
  | here _ _ cl _ _ _ _ =>
    injection heq with _ hcs
    have := congrArg List.length hcs; simp at this
  | step _ cl _ _ _ _ =>
    injection heq with _ hcs
    have := congrArg List.length hcs; simp at this

private theorem no_omega_chop_on_fin_leaf {k : ℕ} {t' : Tree}
    (h : OmegaChop (.node (.fin k) []) t') : False := by
  generalize heq : Tree.node (.fin k) [] = t at h
  cases h with
  | here _ => cases heq
  | step _ cl _ _ _ _ =>
    injection heq with _ hcs
    have := congrArg List.length hcs; simp at this

private theorem omega_chop_on_omega_leaf {t' : Tree}
    (h : OmegaChop (.node .omega []) t') : ∃ k : ℕ, t' = .node (.fin k) [] := by
  generalize heq : Tree.node .omega [] = t at h
  cases h with
  | here k => exact ⟨k, rfl⟩
  | step _ cl _ _ _ _ =>
    injection heq with _ hcs
    have := congrArg List.length hcs; simp at this

private theorem replace_on_leaf {b : ℕ} {s t' : Tree} {a : Label}
    (h : ReplaceImproperHead b s (.node a []) t') :
    a = .fin (b + 1) ∧ t' = s := by
  generalize heq : Tree.node a [] = t at h
  cases h with
  | here =>
    injection heq with ha _
    exact ⟨ha, rfl⟩
  | step _ cl _ _ _ _ _ =>
    injection heq with _ hcs
    have := congrArg List.length hcs; simp at this

theorem terminating_leaf_zero : Terminating [.node (.fin 0) []] := by
  refine Acc.intro _ (fun H' hstep => ?_)
  rcases hstep with ⟨n, hn⟩
  have hz : H' = [] := by
    induction n with
    | zero =>
      rcases buchholzStep_single hn with
        ⟨_, rfl⟩ | ⟨_, hkp, _⟩ | ⟨_, hom, _⟩ | ⟨_, hp, _⟩
      · rfl
      · exact (no_chop_on_leaf hkp).elim
      · exact (no_omega_chop_on_fin_leaf hom).elim
      · exact (no_pos_chop_on_leaf hp).elim
    | succ n ih =>
      rcases hn with hprev | hsr
      · exact ih hprev
      · rcases specialReplace_single hsr with ⟨_, _, _, _, hrep, _⟩
        have ⟨ha, _⟩ := replace_on_leaf hrep
        cases ha
  subst hz
  exact terminating_nil

/-- Every single-node leaf `[.node a []]` is terminating under special moves. -/
theorem specialStep_single_leaf (a : Label) : Terminating [.node a []] := by
  refine Acc.intro _ (fun H' hstep => ?_)
  rcases hstep with ⟨n, hn⟩
  have hcases :
      (a = .fin 0 ∧ H' = []) ∨
      (∃ k : ℕ, a = .omega ∧ H' = [.node (.fin k) []]) ∨
      (∃ s : Tree, Terminating [s] ∧ H' = [s]) := by
    induction n with
    | zero =>
      rcases buchholzStep_single hn with
        ⟨ht, rfl⟩ | ⟨_, hkp, _⟩ | ⟨_, hom, rfl⟩ | ⟨_, hp, _⟩
      · left; exact ⟨by simpa [Tree.label] using congrArg Tree.label ht, rfl⟩
      · exact (no_chop_on_leaf hkp).elim
      · cases a with
        | fin k => exact (no_omega_chop_on_fin_leaf hom).elim
        | omega =>
          rcases omega_chop_on_omega_leaf hom with ⟨k, rfl⟩
          right; left; exact ⟨k, rfl, rfl⟩
      · exact (no_pos_chop_on_leaf hp).elim
    | succ n ih =>
      rcases hn with hprev | hsr
      · exact ih hprev
      · rcases specialReplace_single hsr with ⟨t', s, hsle, hsacc, hrep, rfl⟩
        rcases replace_on_leaf hrep with ⟨_, ht'⟩
        subst ht'
        right; right
        have hps : ProperHydra (Label.fin n) [t'] := fun x hx => by
          simp only [List.mem_singleton] at hx
          subst hx
          exact hsle
        exact ⟨t', terminating_of_acc_levelStep hps hsacc, rfl⟩
  rcases hcases with ⟨_, rfl⟩ | ⟨k, _, rfl⟩ | ⟨s, hs, rfl⟩
  · exact terminating_nil
  · cases k with
    | zero => exact terminating_leaf_zero
    | succ k' =>
      refine Acc.intro _ (fun H'' hstep2 => ?_)
      rcases hstep2 with ⟨m, hm⟩
      have hsr : ∃ s : Tree, Terminating [s] ∧ H'' = [s] := by
        induction m with
        | zero =>
          rcases buchholzStep_single hm with
            ⟨ht, _⟩ | ⟨_, hkp, _⟩ | ⟨_, hom, _⟩ | ⟨_, hp, _⟩
          · cases ht
          · exact (no_chop_on_leaf hkp).elim
          · exact (no_omega_chop_on_fin_leaf hom).elim
          · exact (no_pos_chop_on_leaf hp).elim
        | succ m ih =>
          rcases hm with hprev | hsr'
          · exact ih hprev
          · rcases specialReplace_single hsr' with ⟨t', s, hsle, hsacc, hrep, rfl⟩
            rcases replace_on_leaf hrep with ⟨_, ht'⟩
            subst ht'
            have hps : ProperHydra (Label.fin m) [t'] := fun x hx => by
              simp only [List.mem_singleton] at hx
              subst hx
              exact hsle
            exact ⟨t', terminating_of_acc_levelStep hps hsacc, rfl⟩
      rcases hsr with ⟨s, hs, rfl⟩
      exact hs
  · exact hs

/-- Lemma `lem_add_root`: if `H` is terminating, then `[addRoot a H]` is terminating
    for every label `a ≤ ω`. -/
theorem lem_add_root {H : Hydra} (hH : Terminating H) :
    ∀ a : Label, Terminating [addRoot a H] := by
  induction hH with
  | intro H _ ih =>
    intro a
    refine Acc.intro [addRoot a H] (fun H' hstep => ?_)
    rcases hstep with ⟨n, hn⟩
    have hclassified :
        (H = [] ∧ Terminating H') ∨
        (∃ (l r : Hydra) (k : ℕ), H = l ++ .node (.fin 0) [] :: r ∧
          H' = List.replicate (k + 1) (addRoot a (l ++ r))) ∨
        (∃ H1 : Hydra, SpecialStep H H1 ∧ H' = [addRoot a H1]) ∨
        (∃ (b : ℕ) (l r : Hydra) (c cStar cDouble : Tree),
          H = l ++ c :: r ∧
          a < Label.fin (b + 1) ∧
          ReplaceImproperHead b (.node (.fin 0) []) c cStar ∧
          ReplaceImproperHead b (.node (.fin b) (l ++ cStar :: r)) c cDouble ∧
          H' = [addRoot a (l ++ cDouble :: r)]) := by
      induction n with
      | zero =>
        rcases buchholzStep_single hn with
          ⟨ht, rfl⟩ | ⟨_, hkp, rfl⟩ | ⟨_, hom, rfl⟩ | ⟨_, hp, rfl⟩
        · simp only [addRoot, Tree.node.injEq] at ht
          left
          refine ⟨ht.2, ?_⟩
          have hleaf : Terminating [addRoot a []] := specialStep_single_leaf a
          cases hleaf with
          | intro _ hf =>
            exact hf [] ⟨0, ht.1 ▸ BuchholzStep.zeroRoot [] []⟩
        · cases hkp with
          | here _ cl cr k =>
            right; left
            exact ⟨cl, cr, k, rfl, rfl⟩
          | step _ cl cr c cs' hinner =>
            right; right; left
            exact ⟨cl ++ cs' ++ cr, ⟨0, BuchholzStep.kp cl cr c cs' hinner⟩, rfl⟩
        · cases hom with
          | here k =>
            left
            refine ⟨rfl, ?_⟩
            have hleaf : Terminating [addRoot .omega []] := specialStep_single_leaf .omega
            cases hleaf with
            | intro _ hf =>
              exact hf [.node (.fin k) []] ⟨0, BuchholzStep.omega [] [] _ _ (OmegaChop.here k)⟩
          | step _ cl cr c c' hinner =>
            right; right; left
            exact ⟨cl ++ c' :: cr, ⟨0, BuchholzStep.omega cl cr c c' hinner⟩, rfl⟩
        · cases hp with
          | here b _ cl cr ctx hlt hctx =>
            right; right; right
            exact ⟨b, cl, cr, ctx (.node (.fin (b + 1)) []), ctx (.node (.fin 0) []),
              ctx (.node (.fin b) (cl ++ ctx (.node (.fin 0) []) :: cr)), rfl, hlt,
              improperHeadCtx_replace hctx (.node (.fin 0) []),
              improperHeadCtx_replace hctx (.node (.fin b) (cl ++ ctx (.node (.fin 0) []) :: cr)),
              rfl⟩
          | step _ cl cr c c' hinner =>
            right; right; left
            exact ⟨cl ++ c' :: cr, ⟨0, BuchholzStep.pos cl cr c c' hinner⟩, rfl⟩
      | succ n ihn =>
        rcases hn with hprev | hsr
        · exact ihn hprev
        · rcases specialReplace_single hsr with ⟨_, s, hsle, hsacc, hrep, rfl⟩
          have hps : ProperHydra (Label.fin n) [s] := fun x hx => by
            simp only [List.mem_singleton] at hx
            subst hx
            exact hsle
          have hsTerm : Terminating [s] := terminating_of_acc_levelStep hps hsacc
          cases hrep with
          | here =>
            left
            exact ⟨rfl, hsTerm⟩
          | step _ cl cr c c' _ hinner =>
            right; right; left
            exact ⟨cl ++ c' :: cr, specialStep_replaceImproperHead hsle hsTerm hinner, rfl⟩
    rcases hclassified with
      ⟨_, hterm⟩ |
      ⟨l, r, k, hHeq, rfl⟩ |
      ⟨H1, hH1, rfl⟩ |
      ⟨b, l, r, c, cStar, cDouble, hHeq, _, h1, h2, rfl⟩
    · exact hterm
    · -- Case 1: `u` is a 0-root in `H`.
      have hstep' : SpecialStep H (l ++ r) := hHeq ▸ ⟨0, BuchholzStep.zeroRoot l r⟩
      exact terminating_replicate (k + 1) (ih (l ++ r) hstep' a)
    · -- Case 2: move stays inside `H`.
      exact ih H1 hH1 a
    · -- Case 3: `u` is an improper head of `H` labeled `fin (b + 1) > a`.
      have h0 : Terminating [.node (.fin 0) []] := specialStep_single_leaf (.fin 0)
      have h0le : (Tree.node (.fin 0) []).label ≤ Label.fin b :=
        Label.fin_le_fin.mpr (Nat.zero_le b)
      have hStarStep : SpecialStep H (l ++ cStar :: r) :=
        hHeq ▸ specialStep_replaceImproperHead (s := .node (.fin 0) []) h0le h0 h1
      have hT' : Terminating [addRoot (.fin b) (l ++ cStar :: r)] :=
        ih (l ++ cStar :: r) hStarStep (.fin b)
      have hDoubleStep : SpecialStep H (l ++ cDouble :: r) :=
        hHeq ▸ specialStep_replaceImproperHead
          (s := addRoot (.fin b) (l ++ cStar :: r)) (Label.le_refl (.fin b)) hT' h2
      exact ih (l ++ cDouble :: r) hDoubleStep a

/-- Every hydra in `ℋ_ω` is terminating under special moves. -/
theorem all_hydras_terminating : ∀ H : Hydra, Terminating H := by
  have tree_termin : ∀ t : Tree, Terminating [t] := by
    intro t
    induction t using Tree.induction with
    | hnode a cs ih =>
      have hcs : Terminating cs := (lem_termin_components cs).mpr ih
      exact lem_add_root hcs a
  intro H
  exact (lem_termin_components H).mpr (fun t _ => tree_termin t)

/-- Theorem `thm_main` (arXiv:2612.29269v1): There exists no infinite battle
    in the Buchholz hydra game. `_hH` is preserved to match Theorem 3's `ℋ_0`
    domain; `all_hydras_terminating` holds unconditionally for all `H : Hydra`. -/
theorem thm_main (H : Hydra) (_hH : ProperHydra (Label.fin 0) H) :
    NoInfiniteBattle BuchholzStep H := by
  refine fun ⟨f, hf0, hstep⟩ =>
    noInfiniteBattle_of_acc (all_hydras_terminating H) ⟨f, hf0, fun i => ?_⟩
  exact buchholzStep_imp_specialStep (hstep i)

end

end Papers.arxiv_2612_29269
