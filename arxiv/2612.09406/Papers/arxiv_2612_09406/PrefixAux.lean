module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake Brukhman, "An elementary proof of Thomassé's directed path conjecture", arXiv:2612.09406
(v1), https://arxiv.org/abs/2612.09406. Original paper copyright (c) 2026 Jake Brukhman,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/
public import Papers.arxiv_2612_09406.Setting
public import Papers.arxiv_2612_09406.Endpoints

/-!
# Auxiliary construction for a return to a fixed prefix

This module contains the final, reusable construction in Section 4.  Keeping it separate avoids
making the main extremal argument exceed Lean's default heartbeat budget.
-/

public section

namespace Papers.arxiv_2612_09406

open Finset Equiv

theorem next_getElem {α : Type*} {L : List α} (hL : L.Nodup)
    {i : ℕ} (hi : i < L.length) {y : α} (hpair : [L[i], y] <:+: L) :
    ∃ h : i + 1 < L.length, L[i + 1] = y := by
  rcases List.infix_iff_getElem?.mp hpair with ⟨k, hk, hget⟩
  have hk0 := hget 0 (by simp)
  have hk1 := hget 1 (by simp)
  have hk' : 2 + k ≤ L.length := by simpa using hk
  have hk0' : L[k]? = some L[i] := by simpa using hk0
  have hk1' : L[1 + k]? = some y := by simpa using hk1
  have hki : L[k] = L[i] := by
    rw [List.getElem?_eq_getElem (by omega)] at hk0'
    exact Option.some.inj hk0'
  have hki' : k = i := hL.getElem_inj_iff.mp hki
  have hy : L[i + 1] = y := by
    rw [List.getElem?_eq_getElem (by omega)] at hk1'
    simpa [Nat.add_comm, hki'] using Option.some.inj hk1'
  exact ⟨by omega, hy⟩

/-- The endpoint assignment of a system, as a standalone function. -/
@[expose] def sysAsg {V : Type*} [DecidableEq V] (s : Sys V) : V → Option V :=
  s.asg

theorem cancel_to_base {d a w z p k : ℕ}
    (hk : k = w + a - 2 * d)
    (hcancel : 2 * d - w + z + 2 ≤ 2 * p) :
    a - k + z + 1 ≤ 2 * p := by
  omega

theorem cancel_to_base_expr {d a w z p : ℕ}
    (hcancel : 2 * d - w + z + 2 ≤ 2 * p) :
    a - (w + a - 2 * d) + z + 1 ≤ 2 * p := by
  omega

theorem empty_base_bound {a d w q z p : ℕ}
    (hw : w ≤ 2 * d)
    (hcard : w = 2 * q + 1 + z)
    (hlow : 2 * (d - q) ≤ 2 * p) :
    a - (w + a - 2 * d) + z + 1 ≤ 2 * p := by
  subst w
  by_cases h : 2 * d ≤ 2 * q + 1 + z + a
  · have hEq :
        2 * q + 1 + z + a - 2 * d + 2 * d =
          2 * q + 1 + z + a :=
      Nat.sub_add_cancel h
    omega
  · have hlt : 2 * q + 1 + z + a < 2 * d := Nat.lt_of_not_ge h
    have hzero : 2 * q + 1 + z + a - 2 * d = 0 :=
      Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    rw [hzero]
    omega

theorem eq_add_of_two_sub {a d w : ℕ}
    (h2 : 2 ≤ w + a - 2 * d) :
    (w + a - 2 * d) + 2 * d = w + a := by
  omega

theorem cancel_mul_left {i x y : ℕ} (hi : 0 < i)
    (h : i * x ≤ i * y) : x ≤ y := by
  exact Nat.le_of_mul_le_mul_left h hi

theorem normalize_mul_two {i x p : ℕ}
    (h : i * x ≤ 2 * (i * p)) : i * x ≤ i * (2 * p) := by
  calc
    i * x ≤ 2 * (i * p) := h
    _ = i * (2 * p) := by ring

theorem cancel_mul_two_bound {i x p y : ℕ} (hi : 0 < i)
    (h : i * x ≤ 2 * (i * p)) (hpy : 2 * p ≤ y) : x ≤ y := by
  apply Nat.le_of_mul_le_mul_left
  · exact (normalize_mul_two h).trans (Nat.mul_le_mul_left i hpy)
  · exact hi

theorem mem_inter_left {α : Type*} [DecidableEq α]
    {A B : Finset α} {x : α} (h : x ∈ A ∩ B) : x ∈ A :=
  (Finset.mem_inter.mp h).1

theorem mem_inter_right {α : Type*} [DecidableEq α]
    {A B : Finset α} {x : α} (h : x ∈ A ∩ B) : x ∈ B :=
  (Finset.mem_inter.mp h).2

theorem mem_left_of_inter_eq {α : Type*} [DecidableEq α]
    {I A B : Finset α} {x : α} (hI : I = A ∩ B) (hx : x ∈ I) : x ∈ A := by
  rw [hI] at hx
  exact mem_inter_left hx

theorem mem_right_of_inter_eq {α : Type*} [DecidableEq α]
    {I A B : Finset α} {x : α} (hI : I = A ∩ B) (hx : x ∈ I) : x ∈ B := by
  rw [hI] at hx
  exact mem_inter_right hx

theorem exists_isWitness_fast
    {V C : Type*} [Fintype V] [DecidableEq V]
    {asg : C → V → Option V} {fe : C → V} {Fam : Set C}
    {El : Finset V} {c₀ : C} (_hc₀ : c₀ ∈ Fam) (_hel : fe c₀ ∈ El)
    {w : V} (hw : w ∈ endR asg fe Fam El c₀) :
    ∃ c, IsWitness asg fe Fam El c₀ c w :=
  exists_isWitness _hc₀ _hel hw

theorem protect_of_no_extra
    {V : Type*} {G : Digraph V} {c : Sys V} {w : V} {k : ℕ}
    (hno : ¬ (∃ j, j < k - 1 ∧ j < c.path.length ∧
      ∃ y, c.path[j]? = some y ∧ G.Adj w y)) :
    ∀ (j : ℕ) (_hj : j < k - 1) (hjc : j < c.path.length),
      ¬ G.Adj w (c.path[j]'hjc) := by
  intro j hj hjc hadj
  apply hno
  exact ⟨j, hj, hjc, c.path[j], List.getElem?_eq_getElem hjc, hadj⟩

theorem extra_head_exists_of_bounds
    {V : Type*} {G : Digraph V} {c : Sys V} {w : V}
    {a k z p : ℕ}
    (hbase : a - k + z + 1 ≤ 2 * p) (hz : k - 1 ≤ z)
    (hbound : (∀ (_hprotect : ∀ (j : ℕ) (_hj : j < k - 1)
        (hjc : j < c.path.length), ¬ G.Adj w (c.path[j]'hjc)),
      2 * p ≤ a - 1 + (z - (k - 1)))) :
    ∃ j, j < k - 1 ∧ j < c.path.length ∧
      ∃ y, c.path[j]? = some y ∧ G.Adj w y := by
  by_contra hno
  have hprotect := protect_of_no_extra hno
  have hu := hbound hprotect
  omega

theorem window_term {a n : ℕ} (ha : 3 ≤ a) :
    n - 2 + 2 - max 1 (n - a + 1) ≤ a - 1 := by
  by_cases hn : 2 ≤ n
  · rw [Nat.sub_add_cancel hn]
    by_cases hna : a ≤ n
    · have hmax : max 1 (n - a + 1) = n - a + 1 :=
        Nat.max_eq_right (by omega)
      rw [hmax]
      omega
    · have hmax : max 1 (n - a + 1) = 1 :=
        Nat.max_eq_left (by omega)
      rw [hmax]
      omega
  · have hmax : max 1 (n - a + 1) = 1 :=
      Nat.max_eq_left (by omega)
    rw [hmax]
    omega

theorem card_sdiff_eq_sub
    {α : Type*} [DecidableEq α] {A B : Finset α} {n : ℕ}
    (hsub : B ⊆ A) (hcard : #B = n) : #(A \ B) = #A - n := by
  have h := Finset.card_sdiff_add_card_eq_card hsub
  rw [hcard] at h
  omega

theorem card_subset_le
    {α : Type*} {A B : Finset α} {n : ℕ}
    (hsub : B ⊆ A) (hcard : #B = n) : n ≤ #A := by
  rw [← hcard]
  exact Finset.card_le_card hsub

theorem prefix_finish
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] {d a : ℕ} {W : Finset V}
    {k : ℕ} {asg : Sys V → V → Option V} {fe : Sys V → V}
    {Fam : Set (Sys V)} {El R Q : Finset V} {s₀ c : Sys V} {w : V}
    (hc : IsWitness asg fe Fam El s₀ c w) (hwR : w ∈ R)
    (hcValid : c.Valid G) (hcLegal : LongCycles a c.cyc)
    (hcSupp : c.supp = W) (hlast : c.path.getLast? = some w)
    (hlen_gt : k < c.path.length)
    (hk_eq : k + 2 * d = #W + a)
    (hhextra : ∃ j, j < k - 1 ∧ j < c.path.length ∧
      ∃ y, c.path[j]? = some y ∧ G.Adj w y)
    (hs₀len : k ≤ s₀.path.length)
    (hprefix : ∀ (c' : Sys V) {w' : V},
      IsWitness asg fe Fam El s₀ c' w' →
      ∀ j, j < k → c'.path[j]? = s₀.path[j]?)
    (hnotQ : ∀ {i : ℕ} (_hi : i < k) {y : V},
      s₀.path[i]? = some y → y ∉ Q)
    (h_extra_path : ∀ {c' : Sys V} {w' y : V},
      IsWitness asg fe Fam El s₀ c' w' → w' ∈ R →
      y ∈ W \ Q → G.Adj w' y →
      ∃ j, j < c'.path.length ∧ c'.path[j]? = some y ∧
        c'.path.length - j ≤ a)
    (hpathLower : ∀ s : Sys V, s.Valid G → LongCycles a s.cyc →
      s.supp = W → k ≤ s.path.length) :
    ∃ P σ h k' b p', Prefix G d a W P σ h k' b p' := by
  obtain ⟨j₀, hj₀k, hj₀len, y₀, hj₀y, hy₀⟩ := hhextra
  let HeadPos : ℕ → Prop := fun j =>
    j < c.path.length ∧ ∃ y, c.path[j]? = some y ∧ G.Adj w y
  have hHeadExists : ∃ j, HeadPos j :=
    ⟨j₀, hj₀len, y₀, hj₀y, hy₀⟩
  let p₀ : ℕ := Nat.find hHeadExists
  have hpHead : HeadPos p₀ := by
    dsimp [p₀]
    exact Nat.find_spec hHeadExists
  have hp_le_j₀ : p₀ ≤ j₀ := by
    dsimp [p₀]
    exact Nat.find_min' hHeadExists
      (show HeadPos j₀ from ⟨hj₀len, y₀, hj₀y, hy₀⟩)
  have hp_k : p₀ < k - 1 := lt_of_le_of_lt hp_le_j₀ hj₀k
  obtain ⟨hp_len, y, hp_y, hy⟩ := hpHead
  have hp_val : c.path[p₀]'hp_len = y := by
    exact Option.some.inj ((List.getElem?_eq_getElem hp_len).symm.trans hp_y)
  have hyW : y ∈ W := by
    rw [← hcSupp]
    apply Finset.mem_union_left _
    have hmem : c.path[p₀]'hp_len ∈ c.path := List.getElem_mem hp_len
    simpa [hp_val] using hmem
  have hyQ : y ∉ Q := by
    intro hyq
    have hprefix_p := hprefix c hc p₀
      (Nat.lt_of_lt_of_le hp_k (Nat.sub_le _ _))
    have hs0opt : s₀.path[p₀]? = some y := hprefix_p.symm.trans hp_y
    have hp₀s₀ : p₀ < s₀.path.length := by
      omega
    have hs0val : s₀.path[p₀]'hp₀s₀ = y := by
      exact Option.some.inj
        ((List.getElem?_eq_getElem hp₀s₀).symm.trans hs0opt)
    exact hnotQ (Nat.lt_of_lt_of_le hp_k (Nat.sub_le _ _)) hs0opt hyq
  have hyWQ : y ∈ W \ Q := Finset.mem_sdiff.mpr ⟨hyW, hyQ⟩
  obtain ⟨j₁, hj₁len, hj₁y, hj₁suf⟩ :=
    h_extra_path hc hwR hyWQ hy
  have hj₁val : c.path[j₁] = y := by
    exact Option.some.inj ((List.getElem?_eq_getElem hj₁len).symm.trans hj₁y)
  have hpj₁ : p₀ = j₁ :=
    hcValid.isPath.nodup.getElem_inj_iff.mp
      (hp_val.trans hj₁val.symm)
  have hpsuf : c.path.length - p₀ ≤ a := by
    simpa [hpj₁] using hj₁suf
  have hheadsJ : ∀ (j : ℕ) (hj : j < c.path.length),
      G.Adj w c.path[j] → p₀ ≤ j := by
    intro j hj hadj
    by_contra hlt
    have hj_lt_p : j < p₀ := Nat.lt_of_not_ge hlt
    have hmin := Nat.find_min hHeadExists (m := j) hj_lt_p
    apply hmin
    exact ⟨hj, c.path[j]'hj, List.getElem?_eq_getElem hj, hadj⟩
  let b : ℕ := c.path.length - k
  have hb : 1 ≤ b := by
    dsimp [b]
    omega
  have hlen : c.path.length = k + b := by
    dsimp [b]
    omega
  have hpadd : p₀ + 2 ≤ k := by
    omega
  have hf : k + b ≤ a + p₀ := by
    dsimp [b]
    omega
  have hret : ∃ y, c.path[p₀]? = some y ∧ G.Adj w y :=
    ⟨y, hp_y, hy⟩
  refine ⟨c.path, c.cyc, w, k, b, p₀, ?_⟩
  exact
    { valid := hcValid
      legal := hcLegal
      supp := hcSupp
      last := hlast
      k_eq := hk_eq
      len := hlen
      one_le_b := hb
      p_add_two_le := hpadd
      f_le := hf
      ret := hret
      headsJ := hheadsJ
      pathLower := hpathLower }

end Papers.arxiv_2612_09406
