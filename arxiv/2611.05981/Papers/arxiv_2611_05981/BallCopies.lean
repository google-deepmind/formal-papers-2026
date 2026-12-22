module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/


public import Papers.arxiv_2611_05981.BallOccurrences

/-!
# Disjoint labelled copies of the pending trees
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset GraphLaw Augmentation TreeUpdate PoissonTree Ordinary ConnectEvents

variable {n l m N d r : ℕ} {F : FormulaDraw n (d + 1) m} {I J : Finset (Fin m)}

/-- Restoring rows that miss the tree preserves its certificate. -/
@[expose] def Chart.extend (c : Chart F J r) (h : J ⊆ I)
    (hm : ∀ a ∈ ball c.ω r, ∀ j ∈ I, c.lab a ∈ (F j).1.val → j ∈ J) :
    Chart F I r where
  ω := c.ω
  lab := c.lab
  row := c.row
  inj := c.inj
  distinct := c.distinct
  active i := h (c.active i)
  incidence := c.incidence
  marks := c.marks
  closed a ha hl j hj hu := c.closed a ha hl j (hm a ha j hj hu) hu

/-- A radius-zero copy needs no clauses. -/
@[expose] def point (F : FormulaDraw n (d + 1) m) (I : Finset (Fin m)) (v : Fin n) :
    Chart F I 0 := by
  let w : Sample d (Signs d) := fun _ ↦ (0, fun _ ↦ (false, fun _ ↦ false))
  have he (c : ↥(clauses w 0)) : False := Nat.not_lt_zero _ (mem_clauses.mp c.2).2.1
  exact {
    ω := w
    lab := fun _ ↦ v
    row := fun c ↦ (he c).elim
    inj := fun _ ha _ hb _ ↦ (ball_zero.mp ha).trans (ball_zero.mp hb).symm
    distinct := fun c ↦ (he c).elim
    active := fun c ↦ (he c).elim
    incidence := fun c ↦ (he c).elim
    marks := fun c ↦ (he c).elim
    closed := fun _ _ hl ↦ (Nat.not_lt_zero _ hl).elim }

/-- A copy with its depth. -/
structure Placed (F : FormulaDraw n (d + 1) m) (I : Finset (Fin m)) where
  /-- Requested depth. -/
  depth : ℕ
  /-- Labelled tree. -/
  c : Chart F I depth

/-- Variable at the root. -/
@[expose] def Placed.root (t : Placed F I) := t.c.lab []

/-- Ordered observations with the spins of the original formula. -/
@[expose] def Placed.view (x : Assignment n) (t : Placed F I) :=
  code t.depth (x ∘ t.c.lab) t.c.ω

/-- The original variable is used somewhere in the copy. -/
@[expose] def Placed.uses (t : Placed F I) (u : Fin n) :=
  ∃ a ∈ ball t.c.ω t.depth, t.c.lab a = u

theorem Placed.uses_root (t : Placed F I) : t.uses t.root :=
  ⟨[], nil_ball _ _, rfl⟩

/-- The copies avoid the reserved labels and have no variables in common when their
roots are different. -/
structure Apart (L : List (Placed F I)) (e : Fin l ↪ Fin n) (B : List (Fin l)) : Prop where
  inside : ∀ t ∈ L, ∀ u, t.uses u → ∃ i, i ∉ B ∧ e i = u
  sep : ∀ t ∈ L, ∀ t' ∈ L, ∀ u, t.uses u → t'.uses u → t.root = t'.root

/-- Read off the first block of equal depths as an indexed family of charts. -/
theorem copies_split {L : List (Placed F J)} {rs : List ℕ} {vs : List (Fin n)}
    {w : Fin N → Fin n}
    (hr : L.map Placed.depth = List.replicate N r ++ rs)
    (hv : L.map Placed.root = List.ofFn w ++ vs) :
    ∃ (t : Fin N → Chart F J r) (R : List (Placed F J)),
      L = List.ofFn (fun i ↦ Placed.mk r (t i)) ++ R ∧
      R.map Placed.depth = rs ∧ R.map Placed.root = vs ∧ ∀ i, (t i).lab [] = w i := by
  obtain ⟨A, R, rfl, ha, hrem⟩ := List.map_eq_append_iff.mp hr
  have hl : A.length = N := by simpa using congrArg List.length ha
  have hform : ∃ t : Fin N → Chart F J r, A = List.ofFn (fun i ↦ Placed.mk r (t i)) := by
    subst N
    have he := List.map_eq_replicate_iff.mp ha
    have hb (i : Fin A.length) : ∃ c : Chart F J r, A.get i = Placed.mk r c := by
      have hd := he _ (List.get_mem A i)
      generalize A.get i = a at hd ⊢
      obtain ⟨s, c⟩ := a
      change s = r at hd
      subst s
      exact ⟨c, rfl⟩
    choose t ht using hb
    exact ⟨t, (List.ofFn_get A).symm.trans (congrArg List.ofFn (funext ht))⟩
  obtain ⟨t, rfl⟩ := hform
  rw [List.map_append, List.map_ofFn] at hv
  have he := List.append_inj hv (by simp)
  exact ⟨t, R, rfl, hrem, he.2, fun i ↦ congrFun (List.ofFn_injective he.1) i⟩

end

end

end Papers.arxiv_2611_05981.BallLimit
