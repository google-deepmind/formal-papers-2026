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

public import Papers.arxiv_2611_05981.BallWitness

/-!
# Grafting disjoint charts at a new root

The last step of an address identifies the child chart containing that vertex. The
clause occurrences split into the new root rows and the disjoint union of all child
occurrences. This gives a chart on the enlarged set of active rows.
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset GraphLaw Augmentation TreeUpdate PoissonTree

namespace Graft

variable {n m d r N : ℕ} {F : FormulaDraw n (d + 1) m} {I J : Finset (Fin m)}

/-- Put a value at the root and a given family of functions below it. -/
@[expose] def joinAt {X : Type} (x : X) (f : Fin (N * d) → Node d → X) (a : Node d) : X :=
  match a.reverse with
  | [] => x
  | (j, i) :: b => if h : j < N then f (finProdFinEquiv (⟨j, h⟩, i)) b.reverse else x

theorem join_child {X : Type} (x : X) (f : Fin (N * d) → Node d → X)
    (q : Fin (N * d)) (a : Node d) : joinAt x f (a ++ [child q]) = f q a := by
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [child_eq]
  simp [joinAt, j.isLt]

variable (v : Fin n) (p : Fin N → Fin m) (s : Fin N → Signs d)
  (t : Fin (N * d) → Chart F J r)

/-- The enlarged sample. Only the first `N` marks of the root are read. -/
@[expose] def sample : Sample d (Signs d) :=
  joinAt (N, fun j ↦ if h : j < N then s ⟨j, h⟩ else (false, fun _ ↦ false))
    fun q ↦ (t q).ω

/-- Vertex labels inherited from the child charts. -/
@[expose] def label : Node d → Fin n := joinAt v fun q ↦ (t q).lab

theorem shift_sample (q : Fin (N * d)) : shift (child q) (sample s t) = (t q).ω :=
  funext fun a ↦ join_child _ (fun q ↦ (t q).ω) q a

theorem label_child (q : Fin (N * d)) (a : Node d) :
    label v t (a ++ [child q]) = (t q).lab a :=
  join_child v (fun q ↦ (t q).lab) q a

theorem label_succ (k : Fin N) (i : Fin d) :
    label v t (scope [] k i.succ) = (t (finProdFinEquiv (k, i))).lab [] := by
  have h := label_child v t (finProdFinEquiv (k, i)) []
  rw [child_eq] at h
  exact h

theorem root_mark (k : Fin N) : (sample s t []).2 k = s k := by
  simp [sample, joinAt, k.isLt]

theorem code_sample (x : Assignment n) :
    code (r + 1) (x ∘ label v t) (sample s t) =
      .node (x v) (List.ofFn s) (List.ofFn fun q ↦ code r (x ∘ (t q).lab) (t q).ω) := by
  rw [code, Tree.node.injEq]
  refine ⟨rfl, congrArg List.ofFn (funext (root_mark s t)), congrArg List.ofFn (funext ?_)⟩
  intro q
  have h : shift (child q) (x ∘ label v t) = x ∘ (t q).lab :=
    funext fun a ↦ congrArg x (label_child v t q a)
  exact congrArg₂ (code r) h (shift_sample s t q)

theorem ball_cases {a : Node d} (ha : a ∈ ball (sample s t) (r + 1)) :
    a = [] ∨ ∃ q b, b ∈ ball (t q).ω r ∧ a = b ++ [child q] := by
  rcases List.eq_nil_or_concat a with h | ⟨b, ⟨j, i⟩, rfl⟩
  · exact .inl h
  rw [List.concat_eq_append, ball_shift] at ha
  let k : Fin N := ⟨j, ha.1⟩
  refine .inr ⟨finProdFinEquiv (k, i), b, ?_, ?_⟩
  · rw [← shift_sample s t, child_eq]
    exact ha.2
  rw [child_eq, List.concat_eq_append]

theorem label_inj (hne : ∀ q a, a ∈ ball (t q).ω r → (t q).lab a ≠ v)
    (hd : ∀ q q' a a', a ∈ ball (t q).ω r → a' ∈ ball (t q').ω r →
      (t q).lab a = (t q').lab a' → q = q') :
    Set.InjOn (label v t) (ball (sample s t) (r + 1)) := by
  intro a ha a' ha' h
  rcases ball_cases s t ha with rfl | ⟨q, b, hb, rfl⟩ <;>
    rcases ball_cases s t ha' with rfl | ⟨q', b', hb', rfl⟩
  · rfl
  · rw [label_child] at h
    exact (hne _ _ hb' h.symm).elim
  · rw [label_child] at h
    exact (hne _ _ hb h).elim
  rw [label_child, label_child] at h
  obtain rfl := hd _ _ _ _ hb hb' h
  rw [(t q).inj hb hb' h]

/-- An occurrence is either a new root clause or an occurrence in one of the child charts. -/
abbrev Occurrence := Fin N ⊕ (Σ q, ↥(clauses (t q).ω r))

/-- Tree address and local number of each occurrence. -/
@[expose] def place : Occurrence t → Node d × ℕ
  | .inl k => ([], k.val)
  | .inr ⟨q, c⟩ => (c.val.1 ++ [child q], c.val.2)

theorem place_inj : Function.Injective (place t) := by
  rintro (k | ⟨q, c⟩) (k' | ⟨q', c'⟩) h
  · exact congrArg Sum.inl (Fin.ext (congrArg Prod.snd h))
  · simp [place] at h
  · simp [place] at h
  obtain ⟨ha, hj⟩ := Prod.mk.inj h
  obtain ⟨hb, hq⟩ := List.append_singleton_inj.mp ha
  obtain rfl := child_injective N d hq
  rw [show c = c' from Subtype.ext (Prod.ext hb hj)]

theorem place_mem (e : Occurrence t) : place t e ∈ clauses (sample s t) (r + 1) := by
  rcases e with k | ⟨q, c⟩
  · exact clauses_nil.mpr ⟨Nat.succ_pos r, k.isLt⟩
  rw [place, clauses_shift, shift_sample]
  exact ⟨child_lt q, c.property⟩

theorem place_surj {c : Node d × ℕ} (hc : c ∈ clauses (sample s t) (r + 1)) :
    ∃ e, place t e = c := by
  obtain ⟨a, j⟩ := c
  rcases List.eq_nil_or_concat a with rfl | ⟨b, ⟨k, i⟩, rfl⟩
  · exact ⟨.inl ⟨j, (clauses_nil.mp hc).2⟩, rfl⟩
  rw [List.concat_eq_append, clauses_shift] at hc
  let l : Fin N := ⟨k, hc.1⟩
  refine ⟨.inr ⟨finProdFinEquiv (l, i), ⟨(b, j), ?_⟩⟩, ?_⟩
  · rw [← shift_sample s t, child_eq]
    exact hc.2
  change (b ++ [child (finProdFinEquiv (l, i))], j) = _
  rw [child_eq, List.concat_eq_append]

/-- All clause occurrences of the enlarged sample, with their origin. -/
@[expose] def locations : Occurrence t ≃ ↥(clauses (sample s t) (r + 1)) :=
  Equiv.ofBijective (fun e ↦ ⟨place t e, place_mem s t e⟩)
    ⟨fun _ _ h ↦ place_inj t (congrArg Subtype.val h), fun c ↦ by
      obtain ⟨e, he⟩ := place_surj s t c.property
      exact ⟨e, Subtype.ext he⟩⟩

/-- The original row index of an occurrence. -/
@[expose] def index : Occurrence t → Fin m
  | .inl k => p k
  | .inr ⟨q, c⟩ => (t q).row c

theorem child_row_eq {q q' : Fin (N * d)} (c : ↥(clauses (t q).ω r))
    (c' : ↥(clauses (t q').ω r))
    (hd : ∀ q q' a a', a ∈ ball (t q).ω r → a' ∈ ball (t q').ω r →
      (t q).lab a = (t q').lab a' → q = q')
    (h : (t q).row c = (t q').row c') : q = q' := by
  have hu := ((t q).incidence c _).mpr ⟨0, rfl⟩
  rw [h] at hu
  obtain ⟨i, hi⟩ := ((t q').incidence c' _).mp hu
  exact hd _ _ _ _ (scope_subset c.property 0) (scope_subset c'.property i) hi.symm

theorem index_inj (hp : Function.Injective p) (hout : ∀ k, p k ∉ J)
    (hd : ∀ q q' a a', a ∈ ball (t q).ω r → a' ∈ ball (t q').ω r →
      (t q).lab a = (t q').lab a' → q = q') :
    Function.Injective (index p t) := by
  rintro (k | ⟨q, c⟩) (k' | ⟨q', c'⟩) h
  · exact congrArg Sum.inl (hp h)
  · change p k = (t q').row c' at h
    exact (hout k (h.symm ▸ (t q').active c')).elim
  · change (t q).row c = p k' at h
    exact (hout k' (h ▸ (t q).active c)).elim
  obtain rfl := child_row_eq t c c' hd h
  rw [(t q).distinct h]

theorem index_active (hI : ∀ j, j ∈ I ↔ j ∈ J ∨ ∃ k, p k = j)
    (e : Occurrence t) : index p t e ∈ I := by
  rw [hI]
  rcases e with k | ⟨q, c⟩
  · exact .inr ⟨k, rfl⟩
  exact .inl ((t q).active c)

theorem index_incidence (hi : ∀ k u, u ∈ (F (p k)).1.val ↔ u = v ∨
      ∃ i : Fin d, (t (finProdFinEquiv (k, i))).lab [] = u)
    (e : Occurrence t) (u : Fin n) :
    u ∈ (F (index p t e)).1.val ↔ ∃ i, label v t (scope (place t e).1 (place t e).2 i) = u := by
  rcases e with k | ⟨q, c⟩
  · rw [index, hi, place]
    constructor
    · rintro (rfl | ⟨i, h⟩)
      · exact ⟨0, rfl⟩
      exact ⟨i.succ, (label_succ v t k i).trans h⟩
    rintro ⟨i, h⟩
    cases i using Fin.cases with
    | zero => exact .inl h.symm
    | succ i => exact .inr ⟨i, (label_succ v t k i).symm.trans h⟩
  rw [index, (t q).incidence, place]
  exact exists_congr fun i ↦ by simp only [scope_shift, label_child]

theorem index_marks (hm : ∀ k, wrong (F (p k)) v = (s k).1)
    (hc : ∀ k i, wrong (F (p k)) ((t (finProdFinEquiv (k, i))).lab []) = (s k).2 i)
    (e : Occurrence t) (i : Fin (d + 1)) :
    wrong (F (index p t e)) (label v t (scope (place t e).1 (place t e).2 i)) =
      flatten d ((sample s t (place t e).1).2 (place t e).2) i := by
  rcases e with k | ⟨q, c⟩
  · change wrong (F (p k)) (label v t (scope [] k i)) = flatten d ((sample s t []).2 k) i
    rw [root_mark]
    cases i using Fin.cases with
    | zero => exact hm k
    | succ i =>
      rw [label_succ]
      exact hc k i
  have hs : sample s t (c.val.1 ++ [child q]) = (t q).ω c.val.1 :=
    congrFun (shift_sample s t q) c.val.1
  simp only [index, place, scope_shift, label_child, hs]
  exact (t q).marks c i

theorem index_closed (hI : ∀ j, j ∈ I ↔ j ∈ J ∨ ∃ k, p k = j)
    (hv : ∀ j ∈ J, v ∉ (F j).1.val)
    (a : Node d) (ha : a ∈ ball (sample s t) (r + 1)) (hl : a.length < r + 1)
    (j : Fin m) (hj : j ∈ I) (hu : label v t a ∈ (F j).1.val) :
    ∃ e, index p t e = j := by
  rcases (hI j).mp hj with hJ | ⟨k, rfl⟩
  · rcases ball_cases s t ha with rfl | ⟨q, b, hb, rfl⟩
    · exact (hv j hJ hu).elim
    rw [List.length_append, List.length_singleton, Nat.succ_lt_succ_iff] at hl
    rw [label_child] at hu
    obtain ⟨c, h⟩ := (t q).closed b hb hl j hJ hu
    exact ⟨.inr ⟨q, c⟩, h⟩
  exact ⟨.inl k, rfl⟩

end Graft

open Graft

/-- Join a family of disjoint charts along a fresh star of the prescribed marks. -/
theorem graft_chart {n m d r N : ℕ} {F : FormulaDraw n (d + 1) m}
    {I J : Finset (Fin m)} (v : Fin n) (p : Fin N → Fin m) (s : Fin N → Signs d)
    (t : Fin (N * d) → Chart F J r)
    (hI : ∀ j, j ∈ I ↔ j ∈ J ∨ ∃ k, p k = j)
    (hp : Function.Injective p) (hout : ∀ k, p k ∉ J)
    (hv : ∀ j ∈ J, v ∉ (F j).1.val)
    (hne : ∀ q a, a ∈ ball (t q).ω r → (t q).lab a ≠ v)
    (hd : ∀ q q' a a', a ∈ ball (t q).ω r → a' ∈ ball (t q').ω r →
      (t q).lab a = (t q').lab a' → q = q')
    (hi : ∀ k u, u ∈ (F (p k)).1.val ↔ u = v ∨
      ∃ i : Fin d, (t (finProdFinEquiv (k, i))).lab [] = u)
    (hm : ∀ k, wrong (F (p k)) v = (s k).1)
    (hc : ∀ k i, wrong (F (p k)) ((t (finProdFinEquiv (k, i))).lab []) = (s k).2 i) :
    ∃ c : Chart F I (r + 1), c.lab [] = v ∧
      (∀ x : Assignment n, code (r + 1) (x ∘ c.lab) c.ω =
        .node (x v) (List.ofFn s) (List.ofFn fun q ↦ code r (x ∘ (t q).lab) (t q).ω)) ∧
      ∀ a ∈ ball c.ω (r + 1), c.lab a = v ∨ ∃ q b, b ∈ ball (t q).ω r ∧ (t q).lab b = c.lab a := by
  let e := locations s t
  let row := index p t ∘ e.symm
  have he (b : Occurrence t) : row (e b) = index p t b :=
    congrArg (index p t) (e.symm_apply_apply b)
  refine ⟨⟨sample s t, label v t, row, label_inj v s t hne hd,
    (index_inj p t hp hout hd).comp e.symm.injective, fun c ↦ index_active p t hI (e.symm c),
    ?_, ?_, ?_⟩, rfl, code_sample v s t, ?_⟩
  · intro c u
    obtain ⟨b, rfl⟩ := e.surjective c
    rw [he]
    exact index_incidence v p t hi b u
  · intro c i
    obtain ⟨b, rfl⟩ := e.surjective c
    rw [he]
    exact index_marks v p s t hm hc b i
  · intro a ha hl j hj hu
    obtain ⟨b, hb⟩ := index_closed v p s t hI hv a ha hl j hj hu
    exact ⟨e b, (he b).trans hb⟩
  intro a ha
  rcases ball_cases s t ha with rfl | ⟨q, b, hb, rfl⟩
  · exact .inl rfl
  exact .inr ⟨q, b, hb, (label_child v t q b).symm⟩

end

end

end Papers.arxiv_2611_05981.BallLimit
