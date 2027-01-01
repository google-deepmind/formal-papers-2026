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

public import Papers.arxiv_2611_05981.RepairOrder

/-!
# Stable passes for occurrence ordering
-/

namespace Papers.arxiv_2611_05981.RepairRAM

public section

section

open Finset LocalRepair

variable {A B : Type} [LinearOrder B] {l : List A} {D : List B}
  {r : A → A → Prop}

/-- Stable partition by each value, in the order specified by the digit list. -/
@[expose] def pass (D : List B) (f : A → B) (l : List A) :=
  D.flatMap fun b ↦ l.filter fun a ↦ decide (f a = b)

/-- A primary key followed by an arbitrary existing tie breaker. -/
@[expose] def before (f : A → B) (r : A → A → Prop) (a b : A) :=
  f a < f b ∨ f a = f b ∧ r a b

theorem pass_sorted (hd : D.Pairwise (· < ·)) (f : A → B) (hl : l.Pairwise r) :
    (pass D f l).Pairwise (before f r) := by
  refine List.pairwise_flatMap.mpr ⟨fun b _ ↦ ?_, hd.imp ?_⟩
  · apply (hl.filter _).imp_of_mem
    intro a c ha hc h
    exact Or.inr ⟨(of_decide_eq_true (List.mem_filter.mp ha).2).trans
      (of_decide_eq_true (List.mem_filter.mp hc).2).symm, h⟩
  · intro b c h a ha d hd
    have he : f a = b := of_decide_eq_true (List.mem_filter.mp ha).2
    have hg : f d = c := of_decide_eq_true (List.mem_filter.mp hd).2
    exact Or.inl (he.symm ▸ hg.symm ▸ h)

theorem pass_perm (hd : D.Pairwise (· < ·)) (f : A → B) (hf : ∀ a, f a ∈ D)
    (hl : l.Nodup) : (pass D f l).Perm l := by
  have hn : (pass D f l).Nodup := by
    apply (pass_sorted hd f (show l.Pairwise (· ≠ ·) from hl)).imp
    rintro a b (h | h)
    · exact fun he ↦ h.ne (congrArg f he)
    · exact h.2
  apply (List.perm_ext_iff_of_nodup hn hl).mpr
  intro a
  simp [pass, hf]

/-- The empty symbol precedes every genuine symbol. -/
@[expose] def symbols (D : List B) := [] :: D.map fun a ↦ [a]

theorem symbols_sorted (hd : D.Pairwise (· < ·)) : (symbols D).Pairwise (· < ·) := by
  rw [symbols, List.pairwise_cons, List.pairwise_map]
  refine ⟨?_, hd.imp fun h ↦ List.cons_lt_cons_iff.mpr (.inl h)⟩
  intro l hl
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
  exact List.nil_lt_cons _ _

omit [LinearOrder B] in
theorem symbols_mem (hd : ∀ b, b ∈ D) (l : List B) : l.take 1 ∈ symbols D := by
  cases l <;> simp [symbols, hd]

theorem before_cons (f : A → List B) {a b : A}
    (h : before (fun i ↦ (f i).take 1) (before (fun i ↦ (f i).tail) r) a b) :
    before f r a b := by
  unfold before at *
  dsimp only at h
  generalize f a = u, f b = v at *
  cases u <;> cases v <;> simp [List.cons_lt_cons_iff] at * <;> tauto

/-- Sort the later positions first. One pass per position suffices. -/
@[expose] def radix (D : List B) : ℕ → (A → List B) → List A → List A
  | 0, _, l => l
  | k + 1, f, l =>
      pass (symbols D) (fun i ↦ (f i).take 1) (radix D k (fun i ↦ (f i).tail) l)

theorem radix_sorted (hd : D.Pairwise (· < ·)) (k : ℕ) (f : A → List B)
    (hf : ∀ a, (f a).length ≤ k) (hl : l.Pairwise r) :
    (radix D k f l).Pairwise (before f r) := by
  induction k generalizing f with
  | zero =>
    refine hl.imp fun {a b} h ↦ Or.inr ⟨?_, h⟩
    simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hf a)),
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hf b))]
  | succ k ih =>
    rw [radix]
    have hs := ih (fun i ↦ (f i).tail) fun a ↦ by
      rw [List.length_tail]
      have := hf a
      omega
    exact (pass_sorted (symbols_sorted hd) _ hs).imp (before_cons f)

theorem radix_perm (hd : D.Pairwise (· < ·)) (hc : ∀ b, b ∈ D) (k : ℕ)
    (f : A → List B) (hl : l.Nodup) : (radix D k f l).Perm l := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [radix]
    have h := ih (fun i ↦ (f i).tail)
    exact (pass_perm (symbols_sorted hd) _ (fun a ↦ symbols_mem hc (f a))
      (h.nodup_iff.mpr hl)).trans h

end

end

end Papers.arxiv_2611_05981.RepairRAM
