module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Why Thirds Cost More Than Quarters in Search on a Circle",
Hexagon 2612.05288v1 (2026), https://hexagonmath.org/2612.05288v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/circle-search/tree/c328901d24a212e05a3e06dbf5cebd93ecfb167e
-/

public import Mathlib
public import Papers.circle_search.PairedCover
public import Papers.circle_search.CircleSearch

/-!
# CircleMultiRound1

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

open Finset
open CircleSearch

namespace CircleMultiRound

/-! ## Private Modular, Finset, and Flip Helpers (from `CircleSearch.lean`) -/

lemma mod_add_left_eq (a b n : ℕ) : (a % n + b) % n = (a + b) % n := by
  rw [Nat.add_mod (a % n) b n, Nat.mod_mod, ← Nat.add_mod]

lemma add_mod_right_eq (a b n : ℕ) : (a + b % n) % n = (a + b) % n := by
  rw [Nat.add_mod a (b % n) n, Nat.mod_mod, ← Nat.add_mod]

lemma mod_add_cancel {N u a b : ℕ} (ha : a < N) (hb : b < N)
    (h : (u + a) % N = (u + b) % N) : a = b := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have step : ∀ {x y : ℕ}, x ≤ y → y < N → (u + x) % N = (u + y) % N → x = y := by
    intro x y hxy hy hmod
    set r := (u + x) % N
    have hr : r < N := Nat.mod_lt _ hN
    have h1 : (r + (y - x)) % N = r := by
      calc
        (r + (y - x)) % N
            = (u + x + (y - x)) % N := mod_add_left_eq (u + x) (y - x) N
        _ = (u + y) % N := by congr 1; omega
        _ = r := hmod.symm
    by_cases hlt : r + (y - x) < N
    · rw [Nat.mod_eq_of_lt hlt] at h1
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      omega
  rcases le_total a b with hab | hba
  · exact step hab hb h
  · exact (step hba ha h.symm).symm

lemma card_le_one_of_eq {α : Type*} {s : Finset α}
    (h : ∀ a ∈ s, ∀ b ∈ s, a = b) : s.card ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · have hsub : s ⊆ {a} := by
      intro b hb
      rw [Finset.mem_singleton]
      exact h b hb a ha
    exact le_trans (Finset.card_le_card hsub) (by simp)

lemma exists_mem_not_in_of_card_lt {α : Type*} {s t : Finset α}
    (h : s.card < t.card) : ∃ x ∈ t, x ∉ s := by
  by_contra h'
  have hsub : t ⊆ s := by
    intro x hx
    by_contra hxs
    exact h' ⟨x, hx, hxs⟩
  exact Nat.not_le_of_lt h (Finset.card_le_card hsub)

lemma flip_at_most_once_diff {M : ℕ} (f : ℕ → Bool)
    (h1 : ∀ k₁ < M, ∀ k₂ < M, f k₁ ≠ f (k₁ + 1) → f k₂ ≠ f (k₂ + 1) → k₁ = k₂)
    {a k b : ℕ} (hak : a ≤ k) (hkb : k < b) (hb : b ≤ M)
    (hfk : f k ≠ f (k + 1)) : f a ≠ f b := by
  have hleft : ∀ t, a ≤ t → t ≤ k → f a = f t := by
    intro t hat htk
    induction t with
    | zero =>
      have : a = 0 := by omega
      subst this
      rfl
    | succ t ih =>
      by_cases h : a ≤ t
      · rw [ih h (by omega)]
        by_contra hne
        have heq := h1 t (by omega) k (by omega) hne hfk
        omega
      · have : a = t + 1 := by omega
        subst this
        rfl
  have hright : ∀ t, k + 1 ≤ t → t ≤ b → f (k + 1) = f t := by
    intro t hkt htb
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h : k + 1 ≤ t
      · rw [ih h (by omega)]
        by_contra hne
        have heq := h1 t (by omega) k (by omega) hne hfk
        omega
      · have hkt' : k + 1 = t + 1 := by omega
        rw [hkt']
  rw [hleft k hak (le_refl k), ← hright b (by omega) (le_refl b)]
  exact hfk

/-! ## General `r`-Round Adaptive Strategy Model -/

/-- An adaptive deterministic search strategy on `Fin N` using allowed boolean tests,
    taking at most `r` rounds and asking at most `s` total questions along every branch. -/
inductive Strategy (N : ℕ) (Allowed : (Fin N → Bool) → Prop) : ℕ → ℕ → Type
  | done (r s : ℕ) : Strategy N Allowed r s
  | ask {r s : ℕ} (k : ℕ) (hk : k ≤ s)
      (queries : Fin k → Fin N → Bool)
      (hvalid : ∀ i : Fin k, Allowed (queries i))
      (next : (Fin k → Bool) → Strategy N Allowed r (s - k)) :
      Strategy N Allowed (r + 1) s

/-- Two hidden vertices `x, y : Fin N` are distinguished by strategy `S` iff their adaptive
    answer transcripts differ in some round. -/
def distinguishes {N : ℕ} {Allowed : (Fin N → Bool) → Prop} :
    ∀ {r s : ℕ}, Strategy N Allowed r s → Fin N → Fin N → Prop
  | _, _, .done _ _, _, _ => False
  | _, _, .ask _ _ qs _ next, x, y =>
      (∃ i, qs i x ≠ qs i y) ∨
      ((∀ i, qs i x = qs i y) ∧ distinguishes (next (fun i => qs i x)) x y)

/-- A strategy separates `Fin N` iff it distinguishes every pair of distinct vertices. -/
def Separates {N : ℕ} {Allowed : (Fin N → Bool) → Prop} {r s : ℕ}
    (S : Strategy N Allowed r s) : Prop :=
  ∀ x y : Fin N, x ≠ y → distinguishes S x y

/-- Budget weakening preserves every distinguished pair. -/
def Strategy.weakenBudget {N : ℕ} {Allowed : (Fin N → Bool) → Prop} :
    ∀ {r s₁ s₂ : ℕ}, s₁ ≤ s₂ → Strategy N Allowed r s₁ → Strategy N Allowed r s₂
  | _, _, s₂, _, .done r _ => .done r s₂
  | _, _, _, hle, .ask k hk qs hvalid next =>
      .ask k (le_trans hk hle) qs hvalid
        (fun pat => (next pat).weakenBudget (Nat.sub_le_sub_right hle k))

lemma distinguishes_weakenBudget {N : ℕ} {Allowed : (Fin N → Bool) → Prop} :
    ∀ {r s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) (S : Strategy N Allowed r s₁) (x y : Fin N),
      distinguishes S x y → distinguishes (S.weakenBudget hle) x y
  | _, _, _, _, .done _ _, _, _, h => False.elim h
  | _, _, _, hle, .ask k _ _ _ next, x, y, h => by
      rcases h with hdiff | ⟨hsame, hnext⟩
      · exact Or.inl hdiff
      · exact Or.inr ⟨hsame, distinguishes_weakenBudget (Nat.sub_le_sub_right hle k) _ x y hnext⟩

/-- Allowed tests for the single-width polygon problem: all cyclic arcs of width `a`. -/
def ArcAllowed (N a : ℕ) (f : Fin N → Bool) : Prop :=
  ∃ u : Fin N, f = inArc N a u

/-- Embedding of `TwoRoundProtocol` into `Strategy` with `r = 2` rounds and budget `b + s`. -/
def toStrategy {N a b s : ℕ} (P : TwoRoundProtocol N a b s) :
    Strategy N (ArcAllowed N a) 2 (b + s) :=
  Strategy.ask b (Nat.le_add_right b s) (fun i => inArc N a (P.first i))
    (fun i => ⟨P.first i, rfl⟩)
    (fun pat =>
      Strategy.ask (P.secondLen pat)
        (by have := P.secondLen_le pat; omega)
        (fun j => inArc N a (P.second pat j))
        (fun j => ⟨P.second pat j, rfl⟩)
        (fun _ => Strategy.done 0 _))

theorem separates_toStrategy_iff {N a b s : ℕ} (P : TwoRoundProtocol N a b s) :
    Separates (toStrategy P) ↔ Function.Injective P.transcript := by
  constructor
  · intro hsep x y htr
    by_contra hne
    have hd := hsep x y hne
    have hpat : P.firstAns x = P.firstAns y := congrArg Sigma.fst htr
    rcases hd with ⟨i, hi⟩ | ⟨_, hd2⟩
    · exact hi (congrFun hpat i)
    · rcases hd2 with ⟨j, hj⟩ | ⟨_, hfalse⟩
      · have haux : ∀ {p₁ p₂ : Fin b → Bool} {f₁ : Fin (P.secondLen p₁) → Bool}
            {f₂ : Fin (P.secondLen p₂) → Bool},
            (⟨p₁, f₁⟩ : Sigma (fun pat => Fin (P.secondLen pat) → Bool)) = ⟨p₂, f₂⟩ →
            ∀ (hp : p₁ = p₂) (j : Fin (P.secondLen p₁)), f₁ j = f₂ (hp ▸ j) := by
          intro p₁ p₂ f₁ f₂ heq hp j
          subst hp
          cases heq
          rfl
        have hsec := haux htr hpat j
        have harg : inArc N a (P.second (P.firstAns y) (hpat ▸ j)) y =
            inArc N a (P.second (P.firstAns x) j) y := by
          have hgen : ∀ (p₁ p₂ : Fin b → Bool) (hp : p₁ = p₂) (k : Fin (P.secondLen p₁)),
              P.second p₂ (hp ▸ k) = P.second p₁ k := by
            intro p₁ p₂ hp k
            subst hp
            rfl
          rw [hgen (P.firstAns x) (P.firstAns y) hpat j]
        rw [harg] at hsec
        exact hj hsec
      · exact hfalse
  · intro hinj x y hne
    by_cases hpat : P.firstAns x = P.firstAns y
    · right
      refine ⟨fun i => congrFun hpat i, ?_⟩
      left
      by_contra hall
      apply hne
      apply hinj
      have hsec : ∀ j : Fin (P.secondLen (P.firstAns x)),
          inArc N a (P.second (P.firstAns x) j) x = inArc N a (P.second (P.firstAns x) j) y := by
        intro j
        by_contra hj
        exact hall ⟨j, hj⟩
      have haux : ∀ (p : Fin b → Bool) (z : Fin N), P.firstAns z = p →
          P.transcript z = ⟨p, fun j => inArc N a (P.second p j) z⟩ := by
        intro p z hz
        unfold TwoRoundProtocol.transcript
        cases hz
        rfl
      rw [haux (P.firstAns x) x rfl, haux (P.firstAns x) y hpat.symm]
      congr 1
      funext j
      exact hsec j
    · left
      by_contra hall
      apply hpat
      funext i
      by_contra hi
      exact hall ⟨i, hi⟩

/-! ## Capacity Function `F_u(s)` & Elementary AM-GM / `e < 3` Inequalities -/

/-- Maximum of `f 0, f 1, ..., f n`. -/
def maxUpTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n + 1 => max (maxUpTo f n) (f (n + 1))

lemma le_maxUpTo (f : ℕ → ℕ) : ∀ {n k : ℕ}, k ≤ n → f k ≤ maxUpTo f n
  | 0, k, hk => by
      have : k = 0 := by omega
      subst this
      exact le_refl _
  | n + 1, k, hk => by
      by_cases h : k ≤ n
      · exact le_trans (le_maxUpTo f h) (le_max_left _ _)
      · have : k = n + 1 := by omega
        subst this
        exact le_max_right _ _

lemma exists_eq_maxUpTo (f : ℕ → ℕ) : ∀ n : ℕ, ∃ k ≤ n, maxUpTo f n = f k
  | 0 => ⟨0, le_refl 0, rfl⟩
  | n + 1 => by
      rcases le_total (maxUpTo f n) (f (n + 1)) with hle | hle
      · refine ⟨n + 1, le_refl _, ?_⟩
        exact max_eq_right hle
      · rcases exists_eq_maxUpTo f n with ⟨k, hkn, hkeq⟩
        refine ⟨k, by omega, ?_⟩
        rw [maxUpTo, max_eq_left hle, hkeq]

lemma maxUpTo_le (f : ℕ → ℕ) {n B : ℕ} (h : ∀ k ≤ n, f k ≤ B) : maxUpTo f n ≤ B := by
  rcases exists_eq_maxUpTo f n with ⟨k, hk, heq⟩
  rw [heq]
  exact h k hk

/-- Multi-round run-splitting capacity `F_u(s) = max_{k_1 + ... + k_u ≤ s} ∏ (k_j + 1)`. -/
def capF : ℕ → ℕ → ℕ
  | 0, _ => 1
  | u + 1, s => maxUpTo (fun k => (k + 1) * capF u (s - k)) s

lemma capF_zero (s : ℕ) : capF 0 s = 1 := rfl

lemma le_capF_succ {u s k : ℕ} (hk : k ≤ s) :
    (k + 1) * capF u (s - k) ≤ capF (u + 1) s :=
  le_maxUpTo (fun j => (j + 1) * capF u (s - j)) hk

lemma exists_capF_succ (u s : ℕ) :
    ∃ k ≤ s, capF (u + 1) s = (k + 1) * capF u (s - k) :=
  exists_eq_maxUpTo (fun j => (j + 1) * capF u (s - j)) s

lemma capF_one (s : ℕ) : capF 1 s = s + 1 := by
  apply le_antisymm
  · apply maxUpTo_le
    intro k hk
    simp only [capF_zero, mul_one]
    omega
  · simpa [capF_zero] using le_capF_succ (u := 0) (s := s) (k := s) (le_refl s)

lemma capF_pos : ∀ u s : ℕ, 1 ≤ capF u s
  | 0, _ => le_refl 1
  | u + 1, s => by
      have h0 := le_capF_succ (u := u) (s := s) (k := 0) (Nat.zero_le s)
      have ih := capF_pos u s
      simp only [Nat.zero_add, one_mul, Nat.sub_zero] at h0
      exact le_trans ih h0

lemma capF_mono_s : ∀ {u s₁ s₂ : ℕ}, s₁ ≤ s₂ → capF u s₁ ≤ capF u s₂
  | 0, _, _, _ => le_refl 1
  | u + 1, s₁, s₂, hle => by
      apply maxUpTo_le
      intro k hk
      have ih := capF_mono_s (u := u) (s₁ := s₁ - k) (s₂ := s₂ - k) (by omega)
      exact le_trans (Nat.mul_le_mul_left (k + 1) ih) (le_capF_succ (by omega))

lemma capF_mono_u {u₁ u₂ s : ℕ} (h : u₁ ≤ u₂) : capF u₁ s ≤ capF u₂ s := by
  induction u₂ with
  | zero =>
    have : u₁ = 0 := by omega
    subst this
    exact le_refl _
  | succ u ih =>
    by_cases hle : u₁ ≤ u
    · have hstep := le_capF_succ (u := u) (s := s) (k := 0) (Nat.zero_le s)
      simp only [Nat.zero_add, one_mul, Nat.sub_zero] at hstep
      exact le_trans (ih hle) hstep
    · have : u₁ = u + 1 := by omega
      subst this
      exact le_refl _

lemma pow_le_pow_nn {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := pow_le_pow_nn ha hab n
      have hbn : 0 ≤ b ^ n := pow_nonneg (le_trans ha hab) n
      calc
        a ^ (n + 1) = a ^ n * a := pow_succ a n
        _ ≤ b ^ n * a := mul_le_mul_of_nonneg_right ih ha
        _ ≤ b ^ n * b := mul_le_mul_of_nonneg_left hab hbn
        _ = b ^ (n + 1) := (pow_succ b n).symm

lemma le_of_pow_le_pow_nn {a b : ℝ} {n : ℕ} (hn : 1 ≤ n) (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hlt
  have hba : b < a := not_le.mp hlt
  have hpow : ∀ k, 1 ≤ k → b ^ k < a ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hba
      | succ m =>
        have hkm : b ^ (m + 1) < a ^ (m + 1) := ih (by omega)
        have hbpow : 0 ≤ b ^ (m + 1) := pow_nonneg hb _
        have ha0 : 0 < a := lt_of_le_of_lt hb hba
        calc
          b ^ (m + 2) = b ^ (m + 1) * b := pow_succ _ _
          _ ≤ b ^ (m + 1) * a := mul_le_mul_of_nonneg_left (le_of_lt hba) hbpow
          _ < a ^ (m + 1) * a := mul_lt_mul_of_pos_right hkm ha0
          _ = a ^ (m + 2) := (pow_succ _ _).symm
  have hpow_n := hpow n hn
  linarith

lemma bernoulli_ineq {z : ℝ} (hz : -1 ≤ z) : ∀ n : ℕ, 1 + (n : ℝ) * z ≤ (1 + z) ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := bernoulli_ineq hz n
      have h1z : 0 ≤ 1 + z := by linarith
      have hmul : (1 + (n : ℝ) * z) * (1 + z) ≤ (1 + z) ^ n * (1 + z) :=
        mul_le_mul_of_nonneg_right ih h1z
      have hsq : 0 ≤ (n : ℝ) * z ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg z)
      rw [pow_succ]
      push_cast
      nlinarith

lemma am_gm_step_real {u : ℕ} (hu : 1 ≤ u) {S x : ℝ} (hS : 0 ≤ S) (hx : 0 ≤ x) :
    ((u + 1 : ℕ) : ℝ) ^ (u + 1) * S ^ u * x ≤ (u : ℝ) ^ u * (S + x) ^ (u + 1) := by
  by_cases hS0 : S = 0
  · subst hS0
    have h0 : (0 : ℝ) ^ u = 0 := zero_pow (by omega)
    rw [h0]
    simp only [mul_zero, zero_mul]
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg u) u) (pow_nonneg (by linarith) (u + 1))
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
    set U : ℝ := (u : ℝ)
    have hUpos : 0 < U := by
      dsimp only [U]
      exact_mod_cast (show 0 < u by omega)
    have hU1pos : 0 < U + 1 := by linarith
    have hden : 0 < (U + 1) * S := mul_pos hU1pos hSpos
    set z : ℝ := (U * x - S) / ((U + 1) * S)
    have h1z_eq : 1 + z = (U * (S + x)) / ((U + 1) * S) := by
      dsimp only [z]
      field_simp [ne_of_gt hU1pos, ne_of_gt hSpos]
      ring
    have hz : -1 ≤ z := by
      have hnn : 0 ≤ 1 + z := by
        rw [h1z_eq]
        exact div_nonneg (mul_nonneg (le_of_lt hUpos) (by linarith)) (le_of_lt hden)
      linarith
    have hbern := bernoulli_ineq hz (u + 1)
    have hU1 : ((u + 1 : ℕ) : ℝ) = U + 1 := by dsimp only [U]; push_cast; ring
    have hlin_eq : 1 + ((u + 1 : ℕ) : ℝ) * z = U * x / S := by
      rw [hU1]
      dsimp only [z]
      field_simp [ne_of_gt hU1pos, ne_of_gt hSpos]
      ring
    rw [hlin_eq, h1z_eq, div_pow, mul_pow, mul_pow] at hbern
    have hden_pow : 0 < (U + 1) ^ (u + 1) * S ^ (u + 1) :=
      mul_pos (pow_pos hU1pos (u + 1)) (pow_pos hSpos (u + 1))
    have hmul := mul_le_mul_of_nonneg_right hbern (le_of_lt hden_pow)
    have hlhs : U * x / S * ((U + 1) ^ (u + 1) * S ^ (u + 1)) =
        U * ((U + 1) ^ (u + 1) * S ^ u * x) := by
      rw [pow_succ S u]
      field_simp [ne_of_gt hSpos]
    have hrhs : U ^ (u + 1) * (S + x) ^ (u + 1) / ((U + 1) ^ (u + 1) * S ^ (u + 1)) *
        ((U + 1) ^ (u + 1) * S ^ (u + 1)) = U * (U ^ u * (S + x) ^ (u + 1)) := by
      have hcancel : U ^ (u + 1) * (S + x) ^ (u + 1) / ((U + 1) ^ (u + 1) * S ^ (u + 1)) *
          ((U + 1) ^ (u + 1) * S ^ (u + 1)) = U ^ (u + 1) * (S + x) ^ (u + 1) := by
        field_simp [ne_of_gt hden_pow]
      rw [hcancel, pow_succ U u]
      ring
    rw [hlhs, hrhs] at hmul
    have hfin : (U + 1) ^ (u + 1) * S ^ u * x ≤ U ^ u * (S + x) ^ (u + 1) :=
      le_of_mul_le_mul_left hmul hUpos
    simpa [U] using hfin

lemma am_gm_step_nat {u S x : ℕ} (hu : 1 ≤ u) :
    (u + 1) ^ (u + 1) * S ^ u * x ≤ u ^ u * (S + x) ^ (u + 1) := by
  have h := am_gm_step_real hu (Nat.cast_nonneg S) (Nat.cast_nonneg x)
  exact_mod_cast h

/-- Pure integer AM-GM bound on the run capacity: `u^u * F_u(s) ≤ (u + s)^u`. -/
theorem capF_pow_le {u : ℕ} (hu : 1 ≤ u) (s : ℕ) :
    u ^ u * capF u s ≤ (u + s) ^ u := by
  induction u generalizing s with
  | zero => omega
  | succ u ih =>
    cases u with
    | zero =>
      simp [capF_one]
    | succ m =>
      set v := m + 1
      have hv : 1 ≤ v := by omega
      rcases exists_capF_succ v s with ⟨k, hks, hcap⟩
      rw [hcap]
      have hvp : 0 < v ^ v := Nat.pow_pos (by omega)
      apply Nat.le_of_mul_le_mul_left _ hvp
      have hih : v ^ v * capF v (s - k) ≤ (v + (s - k)) ^ v := ih (by omega) (s - k)
      have hstep := am_gm_step_nat hv (S := v + (s - k)) (x := k + 1)
      have hsum : v + (s - k) + (k + 1) = v + 1 + s := by omega
      rw [hsum] at hstep
      calc
        v ^ v * ((v + 1) ^ (v + 1) * ((k + 1) * capF v (s - k)))
            = (v + 1) ^ (v + 1) * (v ^ v * capF v (s - k)) * (k + 1) := by ring
        _ ≤ (v + 1) ^ (v + 1) * (v + (s - k)) ^ v * (k + 1) := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_left _ hih
        _ ≤ v ^ v * (v + 1 + s) ^ (v + 1) := hstep

/-- Exact integer `r`-round AM-GM inequality:
    `r^r * (b * F_{r - 1}(s)) ≤ (b + s + r - 1)^r`. -/
theorem r_round_am_gm_nat {r : ℕ} (hr : 2 ≤ r) (b s : ℕ) :
    r ^ r * (b * capF (r - 1) s) ≤ (b + s + r - 1) ^ r := by
  set u := r - 1
  have hu : 1 ≤ u := by omega
  have hru : r = u + 1 := by omega
  rw [hru]
  have hup : 0 < u ^ u := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ hup
  have hcap := capF_pow_le hu s
  have hstep := am_gm_step_nat hu (S := u + s) (x := b)
  have hsum : u + s + b = b + s + (u + 1) - 1 := by omega
  rw [hsum] at hstep
  calc
    u ^ u * ((u + 1) ^ (u + 1) * (b * capF u s))
        = (u + 1) ^ (u + 1) * (u ^ u * capF u s) * b := by ring
    _ ≤ (u + 1) ^ (u + 1) * (u + s) ^ u * b := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_left _ hcap
    _ ≤ u ^ u * (b + s + (u + 1) - 1) ^ (u + 1) := hstep

/-- Real `r`-round AM-GM lower bound: if `X ≤ b * F_{r - 1}(s)` (`X ≥ 0`), then
    `r * X^(1/r) - (r - 1) ≤ b + s`. -/
theorem r_round_am_gm_real {r : ℕ} (hr : 2 ≤ r) {b s : ℕ} {X : ℝ}
    (hX0 : 0 ≤ X) (hX : X ≤ (b : ℝ) * (capF (r - 1) s : ℝ)) :
    (r : ℝ) * X ^ (1 / (r : ℝ)) - ((r - 1 : ℕ) : ℝ) ≤ (b + s : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hnat : ((r ^ r * (b * capF (r - 1) s) : ℕ) : ℝ) ≤ ((b + s + r - 1 : ℕ) : ℝ) ^ r := by
    exact_mod_cast r_round_am_gm_nat hr b s
  have hpow_lhs : ((r : ℝ) * X ^ (1 / (r : ℝ))) ^ r = (r : ℝ) ^ r * X := by
    have hXpow : (X ^ (1 / (r : ℝ))) ^ r = X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0, one_div_mul_cancel (ne_of_gt hrpos),
          Real.rpow_one]
    rw [mul_pow, hXpow]
  have hpow_le : ((r : ℝ) * X ^ (1 / (r : ℝ))) ^ r ≤ ((b + s + r - 1 : ℕ) : ℝ) ^ r := by
    rw [hpow_lhs]
    have h1 : (r : ℝ) ^ r * X ≤ (r : ℝ) ^ r * ((b : ℝ) * (capF (r - 1) s : ℝ)) :=
      mul_le_mul_of_nonneg_left hX (pow_nonneg (le_of_lt hrpos) r)
    have h2 : (r : ℝ) ^ r * ((b : ℝ) * (capF (r - 1) s : ℝ)) =
        ((r ^ r * (b * capF (r - 1) s) : ℕ) : ℝ) := by
      push_cast
      ring
    linarith
  have hle := le_of_pow_le_pow_nn (by omega : 1 ≤ r)
    (mul_nonneg (le_of_lt hrpos) (Real.rpow_nonneg hX0 _))
    (Nat.cast_nonneg _) hpow_le
  have hcast : ((b + s + r - 1 : ℕ) : ℝ) = (b + s : ℝ) + ((r - 1 : ℕ) : ℝ) := by
    have : b + s + r - 1 = b + s + (r - 1) := by omega
    rw [this]
    push_cast
    ring
  linarith

lemma choose_mul_succ_eq : ∀ (n k : ℕ),
    Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k)
  | 0, k => by simp
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
      by_cases hkn : k + 1 ≤ n
      · have ih1 := choose_mul_succ_eq n k
        have ih2 := choose_mul_succ_eq n (k + 1)
        have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = n - k := by omega
        rw [Nat.choose_succ_succ n (k + 1), Nat.choose_succ_succ n k, hsub2]
        calc
          (Nat.choose n (k + 1) + Nat.choose n (k + 2)) * (k + 2)
              = Nat.choose n (k + 1) * (k + 1) + Nat.choose n (k + 1) +
                Nat.choose n (k + 2) * (k + 2) := by ring
          _ = Nat.choose n k * (n - k) + Nat.choose n (k + 1) +
                Nat.choose n (k + 1) * (n - (k + 1)) := by rw [ih1, ih2]
          _ = Nat.choose n k * (n - k) + Nat.choose n (k + 1) * ((n - (k + 1)) + 1) := by ring
          _ = (Nat.choose n k + Nat.choose n (k + 1)) * (n - k) := by rw [← hsub1]; ring
      · have h0 : n + 1 < k + 2 := by omega
        have hsub : n + 1 - (k + 1) = 0 := by omega
        rw [Nat.choose_eq_zero_of_lt h0, hsub]
        simp

lemma two_pow_mul_choose_le (n : ℕ) : ∀ {k : ℕ}, 1 ≤ k →
    2 ^ (k - 1) * Nat.choose n k ≤ n ^ k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := two_pow_mul_choose_le n (k := k + 1) (by omega)
      have hch := choose_mul_succ_eq n (k + 1)
      have h2 : 2 * Nat.choose n (k + 2) ≤ Nat.choose n (k + 1) * n := by
        have hle1 : 2 * Nat.choose n (k + 2) ≤ Nat.choose n (k + 2) * (k + 2) := by
          have : 2 ≤ k + 2 := by omega
          calc
            2 * Nat.choose n (k + 2) = Nat.choose n (k + 2) * 2 := Nat.mul_comm _ _
            _ ≤ Nat.choose n (k + 2) * (k + 2) := Nat.mul_le_mul_left _ this
        have hle2 : Nat.choose n (k + 1) * (n - (k + 1)) ≤ Nat.choose n (k + 1) * n :=
          Nat.mul_le_mul_left _ (Nat.sub_le n (k + 1))
        calc
          2 * Nat.choose n (k + 2) ≤ Nat.choose n (k + 2) * (k + 2) := hle1
          _ = Nat.choose n (k + 1) * (n - (k + 1)) := hch
          _ ≤ Nat.choose n (k + 1) * n := hle2
      calc
        2 ^ (k + 1) * Nat.choose n (k + 2)
            = 2 ^ k * (2 * Nat.choose n (k + 2)) := by rw [pow_succ]; ring
        _ ≤ 2 ^ k * (Nat.choose n (k + 1) * n) := Nat.mul_le_mul_left _ h2
        _ = (2 ^ k * Nat.choose n (k + 1)) * n := by ring
        _ ≤ n ^ (k + 1) * n := Nat.mul_le_mul_right n ih
        _ = n ^ (k + 2) := (pow_succ n (k + 1)).symm

lemma sum_inv_two_pow : ∀ {n : ℕ}, 1 ≤ n →
    ∑ k ∈ Finset.range n, (1 / 2 : ℚ) ^ k = 2 - (1 / 2 : ℚ) ^ (n - 1)
  | 0, hn => by omega
  | 1, _ => by simp; norm_num
  | n + 2, _ => by
      rw [Finset.sum_range_succ, sum_inv_two_pow (n := n + 1) (by omega)]
      have : n + 1 - 1 = n := by omega
      have h2 : n + 2 - 1 = n + 1 := by omega
      rw [this, h2, pow_succ]
      ring

/-- Pure rational proof of `(n + 1)^n < 3 * n^n` for all `n ≥ 1` (the elementary `e < 3`
    bound used for the exact `r`-round polygon lower bound at small `k ≥ 3`). -/
theorem pow_succ_lt_three_mul_pow {n : ℕ} (hn : 1 ≤ n) : (n + 1) ^ n < 3 * n ^ n := by
  have hQ : ((n + 1 : ℕ) : ℚ) ^ n < 3 * (n : ℚ) ^ n := by
    have hbin : ((n + 1 : ℕ) : ℚ) ^ n =
        ∑ k ∈ Finset.range (n + 1), (n : ℚ) ^ (n - k) * (Nat.choose n k : ℚ) := by
      have hadd : ((n + 1 : ℕ) : ℚ) = 1 + (n : ℚ) := by push_cast; ring
      rw [hadd, add_pow]
      apply Finset.sum_congr rfl
      intro k _
      simp
    rw [hbin, Finset.sum_range_succ']
    have h0 : (n : ℚ) ^ (n - 0) * (Nat.choose n 0 : ℚ) = (n : ℚ) ^ n := by simp
    rw [h0]
    have hterm : ∀ k ∈ Finset.range n,
        (n : ℚ) ^ (n - (k + 1)) * (Nat.choose n (k + 1) : ℚ) ≤
        (n : ℚ) ^ n * (1 / 2 : ℚ) ^ k := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h2ch : ((2 ^ k * Nat.choose n (k + 1) : ℕ) : ℚ) ≤ ((n ^ (k + 1) : ℕ) : ℚ) := by
        exact_mod_cast two_pow_mul_choose_le n (k := k + 1) (by omega)
      have h2pos : (0 : ℚ) < (2 : ℚ) ^ k := pow_pos (by norm_num) k
      have hpow_eq : (n : ℚ) ^ (n - (k + 1)) * (n : ℚ) ^ (k + 1) = (n : ℚ) ^ n := by
        rw [← pow_add]
        congr 1
        omega
      have hmul : (2 : ℚ) ^ k * ((n : ℚ) ^ (n - (k + 1)) * (Nat.choose n (k + 1) : ℚ)) ≤
          (n : ℚ) ^ n := by
        calc
          (2 : ℚ) ^ k * ((n : ℚ) ^ (n - (k + 1)) * (Nat.choose n (k + 1) : ℚ))
              = (n : ℚ) ^ (n - (k + 1)) * ((2 ^ k * Nat.choose n (k + 1) : ℕ) : ℚ) := by
                push_cast; ring
          _ ≤ (n : ℚ) ^ (n - (k + 1)) * ((n ^ (k + 1) : ℕ) : ℚ) :=
                mul_le_mul_of_nonneg_left h2ch (pow_nonneg (Nat.cast_nonneg n) _)
          _ = (n : ℚ) ^ n := by push_cast; exact hpow_eq
      have h12 : (2 : ℚ) ^ k * ((n : ℚ) ^ n * (1 / 2 : ℚ) ^ k) = (n : ℚ) ^ n := by
        calc
          (2 : ℚ) ^ k * ((n : ℚ) ^ n * (1 / 2 : ℚ) ^ k)
              = (n : ℚ) ^ n * ((2 : ℚ) * (1 / 2 : ℚ)) ^ k := by rw [mul_pow]; ring
          _ = (n : ℚ) ^ n := by
              rw [show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, one_pow, mul_one]
      nlinarith
    have hsum_le : ∑ k ∈ Finset.range n, (n : ℚ) ^ (n - (k + 1)) * (Nat.choose n (k + 1) : ℚ) ≤
        ∑ k ∈ Finset.range n, (n : ℚ) ^ n * (1 / 2 : ℚ) ^ k :=
      Finset.sum_le_sum hterm
    rw [← Finset.mul_sum, sum_inv_two_pow hn] at hsum_le
    have hnpos : (0 : ℚ) < (n : ℚ) ^ n := pow_pos (by exact_mod_cast (show 0 < n by omega)) n
    have hrem : (0 : ℚ) < (1 / 2 : ℚ) ^ (n - 1) := pow_pos (by norm_num) (n - 1)
    nlinarith
  exact_mod_cast hQ

/-! ## Multi-Round Run-Splitting Capacity & Lower Bounds -/

lemma mul_add_div_eq {M t d : ℕ} (hd : d < M) : (M * t + d) / M = t := by
  have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le d) hd
  have h1 : M * ((M * t + d) / M) + (M * t + d) % M = M * t + d := Nat.div_add_mod (M * t + d) M
  have h2 : (M * t + d) % M < M := Nat.mod_lt _ hM
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (M * t + d) / M + 1 ≤ t := hlt
    nlinarith
  · have hmul : M * (t + 1) ≤ M * ((M * t + d) / M) := Nat.mul_le_mul_left M hgt
    have hexp : M * (t + 1) = M * t + M := by ring
    omega

/-- If every allowed test flips at most once along a contiguous run of length `L ≤ N`,
    and a `u`-round strategy with total budget `s` distinguishes all distinct vertices in
    the run, then `L ≤ capF u s`. -/
theorem run_capacity {N : ℕ} {Allowed : (Fin N → Bool) → Prop} (hN : 0 < N)
    {u s : ℕ} (S : Strategy N Allowed u s) :
    ∀ (x : Fin N) (L : ℕ), L ≤ N →
      (∀ f, Allowed f → ∀ k₁ < L - 1, ∀ k₂ < L - 1,
        f (shiftV N hN x k₁) ≠ f (shiftV N hN x (k₁ + 1)) →
        f (shiftV N hN x k₂) ≠ f (shiftV N hN x (k₂ + 1)) → k₁ = k₂) →
      (∀ k₁ < L, ∀ k₂ < L, k₁ ≠ k₂ →
        distinguishes S (shiftV N hN x k₁) (shiftV N hN x k₂)) →
      L ≤ capF u s := by
  induction S with
  | done r s =>
    intro x L hLN _ hdist
    by_contra hgt
    have h2 : 2 ≤ L := by
      have : 1 ≤ capF r s := capF_pos r s
      omega
    exact hdist 0 (by omega) 1 (by omega) (by omega)
  | @ask r s k hk qs hvalid next ih =>
    intro x L hLN hflip hdist
    set M := capF r (s - k)
    have hMpos : 1 ≤ M := capF_pos r (s - k)
    have hle_prod : L ≤ (k + 1) * M := by
      by_contra hgt
      have hLge : (k + 1) * M + 1 ≤ L := by omega
      let flips : Fin k → Finset ℕ := fun i =>
        (Finset.range (L - 1)).filter (fun t =>
          qs i (shiftV N hN x t) ≠ qs i (shiftV N hN x (t + 1)))
      have hflip1 : ∀ i : Fin k, (flips i).card ≤ 1 := by
        intro i
        apply card_le_one_of_eq
        intro t₁ ht₁ t₂ ht₂
        rw [Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
        exact hflip (qs i) (hvalid i) t₁ ht₁.1 t₂ ht₂.1 ht₁.2 ht₂.2
      let allFlips : Finset ℕ := Finset.univ.biUnion flips
      have hall_le : allFlips.card ≤ k := by
        calc
          allFlips.card ≤ ∑ i : Fin k, (flips i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum (fun i _ => hflip1 i)
          _ = k := by simp
      let bins : Finset ℕ := allFlips.image (fun t => t / M)
      have hbins_lt : bins.card < (Finset.range (k + 1)).card := by
        rw [Finset.card_range]
        have hbi : bins.card ≤ allFlips.card := Finset.card_image_le
        omega
      rcases exists_mem_not_in_of_card_lt hbins_lt with ⟨b₀, hb₀_range, hb₀_not⟩
      rw [Finset.mem_range] at hb₀_range
      have hMb_le : M * b₀ + M ≤ L - 1 := by
        have h1 : b₀ + 1 ≤ k + 1 := by omega
        have h2 : M * (b₀ + 1) ≤ M * (k + 1) := Nat.mul_le_mul_left M h1
        have h3 : M * (b₀ + 1) = M * b₀ + M := by ring
        have h4 : M * (k + 1) = (k + 1) * M := Nat.mul_comm M (k + 1)
        omega
      -- All `M + 1` vertices starting at `x' = shiftV x (M * b₀)` have identical answers to `qs`.
      let x' : Fin N := shiftV N hN x (M * b₀)
      have hno_flip : ∀ d < M, ∀ i : Fin k,
          qs i (shiftV N hN x' d) = qs i (shiftV N hN x' (d + 1)) := by
        intro d hd i
        by_contra hne
        have ht_lt : M * b₀ + d < L - 1 := by omega
        have ht_mem : M * b₀ + d ∈ allFlips := by
          rw [Finset.mem_biUnion]
          refine ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, ?_⟩⟩
          have h1 : shiftV N hN x' d = shiftV N hN x (M * b₀ + d) := shiftV_add hN x (M * b₀) d
          have h2 : shiftV N hN x' (d + 1) = shiftV N hN x (M * b₀ + d + 1) := by
            rw [shiftV_add, Nat.add_assoc]
          rw [← h1, ← h2]
          exact hne
        apply hb₀_not
        rw [Finset.mem_image]
        exact ⟨M * b₀ + d, ht_mem, mul_add_div_eq hd⟩
      have hconst : ∀ d ≤ M, ∀ i : Fin k, qs i (shiftV N hN x' d) = qs i x' := by
        intro d hd i
        induction d with
        | zero => rw [shiftV_zero]
        | succ d ihd =>
          rw [← hno_flip d (by omega) i]
          exact ihd (by omega)
      set pat : Fin k → Bool := fun i => qs i x'
      have hflip_sub : ∀ f, Allowed f → ∀ k₁ < (M + 1) - 1, ∀ k₂ < (M + 1) - 1,
          f (shiftV N hN x' k₁) ≠ f (shiftV N hN x' (k₁ + 1)) →
          f (shiftV N hN x' k₂) ≠ f (shiftV N hN x' (k₂ + 1)) → k₁ = k₂ := by
        intro f hf k₁ hk₁ k₂ hk₂ hf₁ hf₂
        have hlt1 : M * b₀ + k₁ < L - 1 := by omega
        have hlt2 : M * b₀ + k₂ < L - 1 := by omega
        have hf₁' : f (shiftV N hN x (M * b₀ + k₁)) ≠ f (shiftV N hN x (M * b₀ + k₁ + 1)) := by
          simpa [x', shiftV_add, Nat.add_assoc] using hf₁
        have hf₂' : f (shiftV N hN x (M * b₀ + k₂)) ≠ f (shiftV N hN x (M * b₀ + k₂ + 1)) := by
          simpa [x', shiftV_add, Nat.add_assoc] using hf₂
        have heq := hflip f hf (M * b₀ + k₁) hlt1 (M * b₀ + k₂) hlt2 hf₁' hf₂'
        omega
      have hdist_sub : ∀ k₁ < M + 1, ∀ k₂ < M + 1, k₁ ≠ k₂ →
          distinguishes (next pat) (shiftV N hN x' k₁) (shiftV N hN x' k₂) := by
        intro k₁ hk₁ k₂ hk₂ hne
        have hlt1 : M * b₀ + k₁ < L := by omega
        have hlt2 : M * b₀ + k₂ < L := by omega
        have hd := hdist (M * b₀ + k₁) hlt1 (M * b₀ + k₂) hlt2 (by omega)
        have h1 : shiftV N hN x (M * b₀ + k₁) = shiftV N hN x' k₁ := (shiftV_add hN x _ _).symm
        have h2 : shiftV N hN x (M * b₀ + k₂) = shiftV N hN x' k₂ := (shiftV_add hN x _ _).symm
        rw [h1, h2] at hd
        have hpat1 : (fun i => qs i (shiftV N hN x' k₁)) = pat :=
          funext (fun i => hconst k₁ (by omega) i)
        have hpat2 : (fun i => qs i (shiftV N hN x' k₂)) = pat :=
          funext (fun i => hconst k₂ (by omega) i)
        rcases hd with ⟨i, hi⟩ | ⟨_, hnext⟩
        · exfalso
          exact hi ((congrFun hpat1 i).trans (congrFun hpat2 i).symm)
        · rw [hpat1] at hnext
          exact hnext
      have hsub_le : M + 1 ≤ M := ih pat x' (M + 1) (by omega) hflip_sub hdist_sub
      omega
    exact le_trans hle_prod (le_capF_succ hk)

/-- A family of allowed tests all of which are cyclic arcs of widths in `[wMin, wMax]`. -/
def BoundedArcFamily (N wMin wMax : ℕ) (Allowed : (Fin N → Bool) → Prop) : Prop :=
  ∀ f, Allowed f → ∃ u : Fin N, ∃ w : ℕ, wMin ≤ w ∧ w ≤ wMax ∧ f = inArc N w u

/-- Extract the first non-empty round from any separating `r`-round strategy on `N ≥ 2` vertices
    (dropping any initial empty rounds). -/
theorem extract_first_nonempty {N : ℕ} {Allowed : (Fin N → Bool) → Prop} (hN2 : 2 ≤ N) :
    ∀ {r C : ℕ} (S : Strategy N Allowed r C), Separates S →
      ∃ r' b : ℕ, r' + 1 ≤ r ∧ 1 ≤ b ∧ b ≤ C ∧
        ∃ (qs : Fin b → Fin N → Bool), (∀ i, Allowed (qs i)) ∧
        ∃ (next : (Fin b → Bool) → Strategy N Allowed r' (C - b)),
          ∀ x y : Fin N, x ≠ y → (∀ i, qs i x = qs i y) →
            distinguishes (next (fun i => qs i x)) x y
  | _, _, .done _ _, hsep => by
      exfalso
      have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
        intro h
        have hval : (0 : ℕ) = 1 := congrArg Fin.val h
        omega
      exact hsep ⟨0, by omega⟩ ⟨1, by omega⟩ h01
  | _, C, .ask k hk qs hvalid next, hsep => by
      by_cases hk0 : k = 0
      · subst hk0
        have hsep' : Separates (next Fin.elim0) := by
          intro x y hne
          rcases hsep x y hne with ⟨i, _⟩ | ⟨_, hnext⟩
          · exact Fin.elim0 i
          · have hpat : (fun i : Fin 0 => qs i x) = Fin.elim0 := funext (fun i => Fin.elim0 i)
            rw [hpat] at hnext
            exact hnext
        rcases extract_first_nonempty hN2 (next Fin.elim0) hsep' with
          ⟨r', b, hr', hb1, hbC, qs', hvalid', next', hdist'⟩
        refine ⟨r', b, by omega, hb1, by omega, qs', hvalid',
          fun pat => (next' pat).weakenBudget (by omega), ?_⟩
        intro x y hne hsame
        exact distinguishes_weakenBudget (by omega) _ x y (hdist' x y hne hsame)
      · refine ⟨_, k, le_refl _, by omega, hk, qs, hvalid, next, ?_⟩
        intro x y hne hsame
        rcases hsep x y hne with ⟨i, hi⟩ | ⟨_, hnext⟩
        · exact False.elim (hi (hsame i))
        · exact hnext

/-- General multi-round window-covering theorem: from ANY separating `r`-round strategy with
    budget `C` on a `BoundedArcFamily N wMin wMax`, extracting the first non-empty batch of
    `b ≥ 1` queries (leaving budget `s = C - b` and capacity `h = capF (r - 1) s`), provided
    `h ≤ wMin` and `h ≤ N - wMax`, every vertex is covered by a length-`h` window at an endpoint
    of the first non-empty batch! -/
theorem multi_round_window_cover {N wMin wMax r C : ℕ} {Allowed : (Fin N → Bool) → Prop}
    (hw0 : 0 < wMin) (hw : wMin ≤ wMax) (hwN : wMax < N)
    (hfam : BoundedArcFamily N wMin wMax Allowed)
    (S : Strategy N Allowed r C) (hS : Separates S) :
    ∃ b s : ℕ, 1 ≤ b ∧ b + s = C ∧
      ∃ (u w : ℕ → ℕ), (∀ j < b, wMin ≤ w j ∧ w j ≤ wMax) ∧
        (capF (r - 1) s ≤ wMin → capF (r - 1) s ≤ N - wMax →
          ∀ y < N, ∃ j < b, ∃ d < capF (r - 1) s,
            y = (u j + d) % N ∨ y = (u j + w j + d) % N) := by
  have hN2 : 2 ≤ N := by omega
  have hN : 0 < N := by omega
  rcases extract_first_nonempty hN2 S hS with
    ⟨r', b, hr', hb1, hbC, qs, hvalid, next, hdist⟩
  let s : ℕ := C - b
  have hbs : b + s = C := by dsimp only [s]; omega
  have hchoose : ∀ i : Fin b, ∃ uw : Fin N × ℕ,
      wMin ≤ uw.2 ∧ uw.2 ≤ wMax ∧ qs i = inArc N uw.2 uw.1 := by
    intro i
    rcases hfam (qs i) (hvalid i) with ⟨ui, wi, hlo, hhi, heq⟩
    exact ⟨(ui, wi), hlo, hhi, heq⟩
  let u : ℕ → ℕ := fun j =>
    if hj : j < b then (Classical.choose (hchoose ⟨j, hj⟩)).1.val else 0
  let w : ℕ → ℕ := fun j =>
    if hj : j < b then (Classical.choose (hchoose ⟨j, hj⟩)).2 else wMin
  have hw_bounds : ∀ j < b, wMin ≤ w j ∧ w j ≤ wMax := by
    intro j hj
    have hspec := Classical.choose_spec (hchoose ⟨j, hj⟩)
    simp only [w, dite_eq_left hj]
    exact ⟨hspec.1, hspec.2.1⟩
  refine ⟨b, s, hb1, hbs, u, w, hw_bounds, ?_⟩
  intro hlo hhi y hy
  set h := capF (r - 1) s
  have hpos : 1 ≤ h := capF_pos (r - 1) s
  have hr'_le : r' ≤ r - 1 := by omega
  have hcap_le : capF r' s ≤ h := capF_mono_u hr'_le
  have hhN : h ≤ N := by omega
  let x : Fin N := ⟨(y + (N - h)) % N, Nat.mod_lt _ hN⟩
  -- No run of `h + 1` consecutive vertices can have constant answers on `qs`.
  have hex_step : ∃ k < h, ∃ i : Fin b,
      qs i (shiftV N hN x k) ≠ qs i (shiftV N hN x (k + 1)) := by
    by_contra hall
    have hconst : ∀ k < h + 1, ∀ i : Fin b, qs i (shiftV N hN x k) = qs i x := by
      intro k hk i
      induction k with
      | zero => rw [shiftV_zero]
      | succ k ihk =>
        have hstep : qs i (shiftV N hN x k) = qs i (shiftV N hN x (k + 1)) := by
          by_contra hne
          exact hall ⟨k, by omega, i, hne⟩
        rw [← hstep]
        exact ihk (by omega)
    have hflip_run : ∀ f, Allowed f → ∀ k₁ < (h + 1) - 1, ∀ k₂ < (h + 1) - 1,
        f (shiftV N hN x k₁) ≠ f (shiftV N hN x (k₁ + 1)) →
        f (shiftV N hN x k₂) ≠ f (shiftV N hN x (k₂ + 1)) → k₁ = k₂ := by
      intro f hf k₁ hk₁ k₂ hk₂ hf₁ hf₂
      rcases hfam f hf with ⟨uf, wf, hwf1, hwf2, rfl⟩
      exact inArc_flip_at_most_once (L := h + 1) (by omega) (by omega) (by omega) (by omega)
        uf x hk₁ hk₂ hf₁ hf₂
    have hdist_run : ∀ k₁ < h + 1, ∀ k₂ < h + 1, k₁ ≠ k₂ →
        distinguishes (next (fun i => qs i x)) (shiftV N hN x k₁) (shiftV N hN x k₂) := by
      intro k₁ hk₁ k₂ hk₂ hne
      have hveq_ne : shiftV N hN x k₁ ≠ shiftV N hN x k₂ := by
        intro hv
        have hmod : (x.val + k₁) % N = (x.val + k₂) % N := congrArg Fin.val hv
        exact hne (mod_add_cancel (by omega) (by omega) hmod)
      have hsame : ∀ i, qs i (shiftV N hN x k₁) = qs i (shiftV N hN x k₂) :=
        fun i => (hconst k₁ hk₁ i).trans (hconst k₂ hk₂ i).symm
      have hd := hdist _ _ hveq_ne hsame
      have hpat : (fun i => qs i (shiftV N hN x k₁)) = (fun i => qs i x) :=
        funext (fun i => hconst k₁ hk₁ i)
      rw [hpat] at hd
      exact hd
    have hle : h + 1 ≤ capF r' s :=
      run_capacity hN (next (fun i => qs i x)) x (h + 1) (by omega) hflip_run hdist_run
    omega
  rcases hex_step with ⟨k, hk, i, hi⟩
  have hspec := Classical.choose_spec (hchoose i)
  set ui := (Classical.choose (hchoose i)).1
  set wi := (Classical.choose (hchoose i)).2
  rw [hspec.2.2] at hi
  have hstep : shiftV N hN (shiftV N hN x k) 1 = shiftV N hN x (k + 1) := shiftV_add hN x k 1
  rw [← hstep] at hi
  have hend := (inArc_flip_iff (by omega : 0 < wi) (by omega : wi < N) ui (shiftV N hN x k)).mp hi
  rw [hstep] at hend
  set d := h - 1 - k
  have hd : d < h := by omega
  have hy_eq : ((shiftV N hN x (k + 1)).val + d) % N = y := by
    calc
      ((shiftV N hN x (k + 1)).val + d) % N
          = ((x.val + (k + 1)) % N + d) % N := rfl
      _ = (x.val + (k + 1) + d) % N := mod_add_left_eq _ _ _
      _ = ((y + (N - h)) % N + h) % N := by
            simp only [x]
            congr 1
            omega
      _ = (y + (N - h) + h) % N := mod_add_left_eq _ _ _
      _ = (y + N) % N := by congr 1; omega
      _ = y % N := Nat.add_mod_right y N
      _ = y := Nat.mod_eq_of_lt hy
  refine ⟨i.val, i.isLt, d, hd, ?_⟩
  have hui : u i.val = ui.val := by simp [u, i.isLt, ui]
  have hwi : w i.val = wi := by simp [w, i.isLt, wi]
  rw [hui, hwi]
  rcases hend with hstart | hend'
  · left
    rw [← hy_eq, hstart]
  · right
    rw [← hy_eq, hend', mod_add_left_eq]

/-- General `r`-round lower bound combining `multi_round_window_cover`, `basic_window_bound`,
    and `paired_cover_bound` (via `PairedCover.projection`). -/
theorem multi_round_lb_from_strategy {N wMin wMax q p E r C : ℕ}
    {Allowed : (Fin N → Bool) → Prop}
    (hw0 : 0 < wMin) (hw : wMin ≤ wMax) (hwN : wMax < N) (hq : 0 < q)
    (hfam : BoundedArcFamily N wMin wMax Allowed)
    (hE_fam : ∀ w, wMin ≤ w → w ≤ wMax → p * N ≤ q * w + E ∧ q * w ≤ p * N + E)
    (S : Strategy N Allowed r C) (hS : Separates S) :
    ∃ b s : ℕ, 1 ≤ b ∧ b + s = C ∧
      (capF (r - 1) s ≤ wMin → capF (r - 1) s ≤ N - wMax →
        N ≤ 2 * b * capF (r - 1) s ∧
        (q * capF (r - 1) s ≤ N → N * ((q + 1) / 2) ≤ b * (q * capF (r - 1) s + E))) := by
  rcases multi_round_window_cover hw0 hw hwN hfam S hS with ⟨b, s, hb1, hbs, u, w, hw_b, hcov⟩
  refine ⟨b, s, hb1, hbs, ?_⟩
  intro hlo hhi
  have hcov' := hcov hlo hhi
  refine ⟨basic_window_bound hcov', ?_⟩
  intro hqh
  exact paired_cover_bound (by omega) hq hqh hcov'
    (fun j hj => hE_fam (w j) (hw_b j hj).1 (hw_b j hj).2)

end CircleMultiRound

end

end Papers.circle_search
