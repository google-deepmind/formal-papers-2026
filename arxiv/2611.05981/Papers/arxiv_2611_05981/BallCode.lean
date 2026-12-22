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

public import Papers.arxiv_2611_05981.BallShape

/-!
# Codes of sampled trees

The subtree below a child of the root reads the addresses ending in that child. A code
lists the finite truncation in the order used by the recursive tree functional, and it
determines the marked ball up to isomorphism.
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset GraphLaw Augmentation TreeUpdate PoissonTree

variable {d r : ℕ} {M X T : Type}

/-- Data on the subtree rooted at the child `p` of the root. -/
@[expose] def shift (p : ℕ × Fin d) (f : Node d → X) : Node d → X := fun a ↦ f (a ++ [p])

theorem nil_ball (ω : Sample d M) (r : ℕ) : [] ∈ ball ω r :=
  mem_ball.mpr ⟨mem_singleton_self _, Nat.zero_le _⟩

theorem ball_zero {ω : Sample d M} {a : Node d} : a ∈ ball ω 0 ↔ a = [] := by
  constructor
  · intro h
    exact List.length_eq_zero_iff.mp (Nat.le_zero.mp (mem_ball.mp h).2)
  rintro rfl
  exact nil_ball ω 0

theorem generation_shift {ω : Sample d M} {a : Node d} {p : ℕ × Fin d} :
    a ++ [p] ∈ generation ω (a.length + 1) ↔
      p.1 < (ω []).1 ∧ a ∈ generation (shift p ω) a.length := by
  induction a with
  | nil =>
    obtain ⟨j, i⟩ := p
    rw [List.nil_append, List.length_nil, mem_generation]
    simp only [generation, mem_singleton, true_and, and_true]
  | cons q a ih =>
    obtain ⟨j, i⟩ := q
    rw [List.cons_append, List.length_cons, mem_generation, mem_generation, ih, and_assoc]
    rfl

theorem ball_shift {ω : Sample d M} {a : Node d} {p : ℕ × Fin d} :
    a ++ [p] ∈ ball ω (r + 1) ↔ p.1 < (ω []).1 ∧ a ∈ ball (shift p ω) r := by
  rw [mem_ball, mem_ball, List.length_append, List.length_singleton, generation_shift,
    Nat.succ_le_succ_iff, and_assoc]

theorem clauses_nil {ω : Sample d M} {j : ℕ} :
    ([], j) ∈ clauses ω r ↔ 0 < r ∧ j < (ω []).1 := by
  rw [mem_clauses, and_iff_right (nil_ball ω r), List.length_nil]

theorem clauses_shift {ω : Sample d M} {a : Node d} {p : ℕ × Fin d} {j : ℕ} :
    (a ++ [p], j) ∈ clauses ω (r + 1) ↔
      p.1 < (ω []).1 ∧ (a, j) ∈ clauses (shift p ω) r := by
  rw [mem_clauses, mem_clauses, ball_shift, List.length_append, List.length_singleton,
    Nat.succ_lt_succ_iff, and_assoc]
  rfl

theorem scope_nil (j : ℕ) : scope ([] : Node d) j 0 = [] := rfl

theorem scope_shift (a : Node d) (p : ℕ × Fin d) (j : ℕ) (i : Fin (d + 1)) :
    scope (a ++ [p]) j i = scope a j i ++ [p] := by
  cases i using Fin.cases <;> rfl

/-- The child carrying the given position in the flattened list of children. -/
@[expose] def child {N : ℕ} (q : Fin (N * d)) : ℕ × Fin d :=
  ((finProdFinEquiv.symm q).1.val, (finProdFinEquiv.symm q).2)

theorem child_eq {N : ℕ} (j : Fin N) (i : Fin d) :
    child (finProdFinEquiv (j, i)) = (j.val, i) := by simp [child]

theorem child_lt {N : ℕ} (q : Fin (N * d)) : (child q).1 < N :=
  (finProdFinEquiv.symm q).1.isLt

theorem child_injective (N d : ℕ) : Function.Injective (child : Fin (N * d) → ℕ × Fin d) := by
  intro q q' h
  refine finProdFinEquiv.symm.injective (Prod.ext (Fin.ext ?_) ?_)
  · exact congrArg Prod.fst h
  exact congrArg (fun p : ℕ × Fin d ↦ p.2) h

/-- The ordered finite tree recording the depth-`r` truncation of a sample. -/
@[expose] def code : ℕ → (Node d → Bool) → Sample d (Signs d) → Tree d
  | 0, x, _ => .node (x []) [] []
  | r + 1, x, ω => .node (x []) (List.ofFn fun j : Fin (ω []).1 ↦ (ω []).2 j)
      (List.ofFn fun q : Fin ((ω []).1 * d) ↦ code r (shift (child q) x) (shift (child q) ω))

theorem marks_agree {N N' : ℕ} {f f' : ℕ → X}
    (h : (List.ofFn fun j : Fin N ↦ f j) = List.ofFn fun j : Fin N' ↦ f' j) :
    N = N' ∧ ∀ j < N, f j = f' j := by
  have hn := congrArg List.length h
  rw [List.length_ofFn, List.length_ofFn] at hn
  subst hn
  exact ⟨rfl, fun j hj ↦ congrFun (List.ofFn_injective h) ⟨j, hj⟩⟩

theorem children_agree {N : ℕ} {f f' : ℕ × Fin d → T}
    (h : (List.ofFn fun q : Fin (N * d) ↦ f (child q)) =
      List.ofFn fun q : Fin (N * d) ↦ f' (child q)) (p : ℕ × Fin d) (hp : p.1 < N) :
    f p = f' p := by
  have ht := congrFun (List.ofFn_injective h) (finProdFinEquiv (⟨p.1, hp⟩, p.2))
  rwa [child_eq] at ht

/-- Equal codes come from samples that agree on the whole truncation. -/
theorem code_agree {x x' : Node d → Bool} {ω ω' : Sample d (Signs d)}
    (h : code r x ω = code r x' ω') (a : Node d) :
    (a ∈ ball ω r ↔ a ∈ ball ω' r) ∧ (a ∈ ball ω r → x a = x' a ∧
      (a.length < r → (ω a).1 = (ω' a).1 ∧ ∀ j < (ω a).1, (ω a).2 j = (ω' a).2 j)) := by
  induction r generalizing x x' ω ω' a with
  | zero =>
    rw [ball_zero, ball_zero]
    refine ⟨Iff.rfl, ?_⟩
    rintro rfl
    rw [code, code, Tree.node.injEq] at h
    exact ⟨h.1, fun hl ↦ absurd hl (Nat.not_lt_zero _)⟩
  | succ r ih =>
    rw [code, code, Tree.node.injEq] at h
    obtain ⟨hx, hm, hc⟩ := h
    obtain ⟨hn, hm⟩ := marks_agree hm
    rcases List.eq_nil_or_concat a with rfl | ⟨a, p, rfl⟩
    · exact ⟨iff_of_true (nil_ball _ _) (nil_ball _ _), fun _ ↦ ⟨hx, fun _ ↦ ⟨hn, hm⟩⟩⟩
    rw [← hn] at hc
    have ht (hp : p.1 < (ω []).1) := ih (children_agree
      (f := fun p ↦ code r (shift p x) (shift p ω))
      (f' := fun p ↦ code r (shift p x') (shift p ω')) hc p hp) a
    rw [List.concat_eq_append, ball_shift, ball_shift, ← hn]
    refine ⟨and_congr_right fun hp ↦ (ht hp).1, fun hp ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := (ht hp.1).2 hp.2
    refine ⟨h₁, fun hl ↦ h₂ ?_⟩
    rwa [List.length_append, List.length_singleton, Nat.succ_lt_succ_iff] at hl

/-- The code determines the rooted marked ball up to isomorphism. -/
theorem code_kind {x x' : Node d → Bool} {ω ω' : Sample d (Signs d)}
    (h : code r x ω = code r x' ω') (b : Signs d → Fin (d + 1) → Bool) :
    kind (treeBall x b ω r) = kind (treeBall x' b ω' r) := by
  have ha := code_agree h
  have hb : ball ω r = ball ω' r := Finset.ext fun a ↦ (ha a).1
  have hd (v : Node d) (hv : v ∈ ball ω r) (hr : v.length < r) := ((ha v).2 hv).2 hr
  have hc : clauses ω r = clauses ω' r := by
    ext ⟨v, j⟩
    rw [mem_clauses, mem_clauses, ← hb]
    refine and_congr_right fun hv ↦ and_congr_right fun hr ↦ ?_
    rw [(hd v hv hr).1]
  refine kind_of_bijOn (K := clauses ω r) (K' := clauses ω' r)
    (x := x) (x' := x') (f := id) (g := id)
    (i := fun c u ↦ ∃ i, scope c.1 c.2 i = u) (i' := fun c u ↦ ∃ i, scope c.1 c.2 i = u)
    (b := fun c u ↦ decide (∃ i, scope c.1 c.2 i = u ∧ b ((ω c.1).2 c.2) i = true))
    (b' := fun c u ↦ decide (∃ i, scope c.1 c.2 i = u ∧ b ((ω' c.1).2 c.2) i = true))
    (nil_ball ω r) (nil_ball ω' r) (by rw [hb]; exact Set.bijOn_id _)
    (by rw [hc]; exact Set.bijOn_id _) rfl
    (fun u hu ↦ ((ha u).2 hu).1.symm) (fun _ _ _ _ ↦ Iff.rfl) ?_
  rintro ⟨v, j⟩ hv u _ _
  obtain ⟨h₁, h₂, h₃⟩ := mem_clauses.mp hv
  simp only [id_eq]
  rw [(hd v h₁ h₂).2 j h₃]

/-- Apply a function to every clause mark of a sample. -/
@[expose] def mapMarks (f : M → Signs d) (ω : Sample d M) : Sample d (Signs d) :=
  fun a ↦ ((ω a).1, f ∘ (ω a).2)

theorem generation_map (f : M → Signs d) (ω : Sample d M) (r : ℕ) :
    generation (mapMarks f ω) r = generation ω r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [generation, generation, ih]; rfl

theorem ball_map (f : M → Signs d) (ω : Sample d M) (r : ℕ) :
    ball (mapMarks f ω) r = ball ω r := by
  ext a
  rw [mem_ball, mem_ball, generation_map]

theorem clauses_map (f : M → Signs d) (ω : Sample d M) (r : ℕ) :
    clauses (mapMarks f ω) r = clauses ω r := by
  ext ⟨v, j⟩
  rw [mem_clauses, mem_clauses, ball_map]
  rfl

/-- Marks may be translated before or after forming the ball. -/
theorem treeBall_map (x : Node d → Bool) (f : M → Signs d) (b : Signs d → Fin (d + 1) → Bool)
    (ω : Sample d M) (r : ℕ) :
    kind (treeBall x (b ∘ f) ω r) = kind (treeBall x b (mapMarks f ω) r) :=
  kind_of_bijOn (K := clauses ω r) (K' := clauses (mapMarks f ω) r)
    (x := x) (x' := x) (f := id) (g := id)
    (i := fun c u ↦ ∃ i, scope c.1 c.2 i = u) (i' := fun c u ↦ ∃ i, scope c.1 c.2 i = u)
    (b := fun c u ↦ decide (∃ i, scope c.1 c.2 i = u ∧ (b ∘ f) ((ω c.1).2 c.2) i = true))
    (b' := fun c u ↦ decide (∃ i, scope c.1 c.2 i = u ∧
      b ((mapMarks f ω c.1).2 c.2) i = true))
    (nil_ball ω r) (nil_ball (mapMarks f ω) r) (by rw [ball_map]; exact Set.bijOn_id _)
    (by rw [clauses_map]; exact Set.bijOn_id _) rfl (fun _ _ ↦ rfl)
    (fun _ _ _ _ ↦ Iff.rfl) (fun _ _ _ _ _ ↦ rfl)

end

end

end Papers.arxiv_2611_05981.BallLimit
