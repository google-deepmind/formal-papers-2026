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

/-!
# CircleSearch1

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

open Finset

namespace CircleSearch

/-! ## Elementary Modular & Finset Helpers -/

lemma mod_add_left_eq (a b n : ℕ) : (a % n + b) % n = (a + b) % n := by
  rw [Nat.add_mod (a % n) b n, Nat.mod_mod, ← Nat.add_mod]

lemma add_mod_right_eq (a b n : ℕ) : (a + b % n) % n = (a + b) % n := by
  rw [Nat.add_mod a (b % n) n, Nat.mod_mod, ← Nat.add_mod]

lemma add_mul_mod_eq (x c N : ℕ) : (x + c * N) % N = x % N := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod, Nat.add_zero,
      Nat.mod_mod]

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

lemma sigma_snd_eq {α β : Type*} {a₁ a₂ : α} {b₁ b₂ : β}
    (h : (⟨a₁, b₁⟩ : Sigma (fun _ : α => β)) = ⟨a₂, b₂⟩) : b₁ = b₂ := by
  cases h
  rfl

lemma coprime_mul_surj {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q)
    (r : ℕ) (hr : r < q) : ∃ t < q, (t * p) % q = r := by
  let f : Fin q → Fin q := fun t => ⟨(t.val * p) % q, Nat.mod_lt _ hq⟩
  have hf : Function.Injective f := by
    intro t₁ t₂ heq
    have hmod : (t₁.val * p) % q = (t₂.val * p) % q := congrArg Fin.val heq
    have step : ∀ {x y : ℕ}, x ≤ y → y < q → (x * p) % q = (y * p) % q → x = y := by
      intro x y hxy hy hm
      have hx_eq : q * (x * p / q) + (x * p) % q = x * p := Nat.div_add_mod (x * p) q
      have hy_eq : q * (y * p / q) + (y * p) % q = y * p := Nat.div_add_mod (y * p) q
      have hdiv_le : x * p / q ≤ y * p / q := by
        by_contra hlt
        have h1 : y * p / q + 1 ≤ x * p / q := by omega
        have hxy_mul : x * p ≤ y * p := Nat.mul_le_mul_right p hxy
        nlinarith
      set k : ℕ := y * p / q - x * p / q
      have hmul : (y - x) * p = q * k := by
        have hsub_mul : (y - x) * p + x * p = y * p := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hxy]
        have hk_add : q * k + q * (x * p / q) = q * (y * p / q) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hdiv_le]
        omega
      have hab : (1 : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q := by
        have hg := Nat.gcd_eq_gcd_ab p q
        rw [hcop.gcd_eq_one] at hg
        simpa using hg
      have hmulZ : ((y - x : ℕ) : ℤ) * (p : ℤ) = (q : ℤ) * (k : ℤ) := by
        exact_mod_cast hmul
      set c : ℤ := (k : ℤ) * Nat.gcdA p q + ((y - x : ℕ) : ℤ) * Nat.gcdB p q
      have hdz : ((y - x : ℕ) : ℤ) = (q : ℤ) * c := by
        calc
          ((y - x : ℕ) : ℤ)
              = ((y - x : ℕ) : ℤ) * 1 := (mul_one _).symm
          _ = ((y - x : ℕ) : ℤ) * ((p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q) := by
                rw [← hab]
          _ = (((y - x : ℕ) : ℤ) * (p : ℤ)) * Nat.gcdA p q +
                (q : ℤ) * (((y - x : ℕ) : ℤ) * Nat.gcdB p q) := by ring
          _ = ((q : ℤ) * (k : ℤ)) * Nat.gcdA p q +
                (q : ℤ) * (((y - x : ℕ) : ℤ) * Nat.gcdB p q) := by rw [hmulZ]
          _ = (q : ℤ) * c := by ring
      have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      have hltZ : ((y - x : ℕ) : ℤ) < (q : ℤ) := by
        have : y - x < q := by omega
        exact_mod_cast this
      have hnnZ : (0 : ℤ) ≤ ((y - x : ℕ) : ℤ) := Int.natCast_nonneg _
      have hc0 : c = 0 := by
        by_contra hcne
        rcases lt_or_gt_of_ne hcne with hneg | hpos
        · have : c ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ c := by omega
          nlinarith
      rw [hc0, mul_zero] at hdz
      have h0 : y - x = 0 := by exact_mod_cast hdz
      omega
    apply Fin.ext
    rcases le_total t₁.val t₂.val with hle | hle
    · exact step hle t₂.isLt hmod
    · exact (step hle t₁.isLt hmod.symm).symm
  have himg : Finset.univ.image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective Finset.univ hf]
  have hmem : (⟨r, hr⟩ : Fin q) ∈ Finset.univ.image f := by
    rw [himg]
    exact Finset.mem_univ _
  rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
  exact ⟨t.val, t.isLt, congrArg Fin.val ht⟩

/-! ## Cyclic Interval Model & Flip-at-Most-Once Lemma -/

/-- Cyclic arc membership: vertex `v` lies in the length-`a` cyclic arc starting at `u`
    on `Fin N` iff the forward cyclic distance `(v - u) mod N` is strictly less than `a`. -/
def inArc (N a : ℕ) (u v : Fin N) : Bool :=
  decide ((v.val + N - u.val) % N < a)

/-- Vertex obtained by advancing `k` steps clockwise from `x` modulo `N`. -/
def shiftV (N : ℕ) (hN : 0 < N) (x : Fin N) (k : ℕ) : Fin N :=
  ⟨(x.val + k) % N, Nat.mod_lt _ hN⟩

lemma shiftV_zero {N : ℕ} (hN : 0 < N) (x : Fin N) : shiftV N hN x 0 = x := by
  apply Fin.ext
  simp [shiftV, Nat.mod_eq_of_lt x.isLt]

lemma shiftV_add {N : ℕ} (hN : 0 < N) (x : Fin N) (k₁ k₂ : ℕ) :
    shiftV N hN (shiftV N hN x k₁) k₂ = shiftV N hN x (k₁ + k₂) := by
  apply Fin.ext
  change ((x.val + k₁) % N + k₂) % N = (x.val + (k₁ + k₂)) % N
  rw [mod_add_left_eq, Nat.add_assoc]

lemma shiftV_distMod {N : ℕ} (hN : 0 < N) (u v : Fin N) :
    shiftV N hN u ((v.val + N - u.val) % N) = v := by
  apply Fin.ext
  change (u.val + (v.val + N - u.val) % N) % N = v.val
  have hu : u.val < N := u.isLt
  have hv : v.val < N := v.isLt
  rw [add_mod_right_eq]
  have heq : u.val + (v.val + N - u.val) = v.val + N := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

lemma distMod_succ {N : ℕ} (u v : Fin N) :
    (((v.val + 1) % N) + N - u.val) % N = (((v.val + N - u.val) % N) + 1) % N := by
  have hu : u.val < N := u.isLt
  have hv : v.val < N := v.isLt
  by_cases h : v.val + 1 < N
  · rw [Nat.mod_eq_of_lt h, mod_add_left_eq]
    congr 1
    omega
  · have hvN : v.val + 1 = N := by omega
    rw [hvN, Nat.mod_self, Nat.zero_add, mod_add_left_eq]
    have heq : v.val + N - u.val + 1 = (N - u.val) + N := by omega
    rw [heq, Nat.add_mod_right]

/-- Exact characterization of a transition of `inArc N a u` between `v` and `(v + 1) mod N`. -/
lemma inArc_flip_iff {N a : ℕ} (ha0 : 0 < a) (haN : a < N) (u v : Fin N) :
    inArc N a u v ≠ inArc N a u (shiftV N (by omega) v 1) ↔
      (shiftV N (by omega) v 1).val = u.val ∨
      (shiftV N (by omega) v 1).val = (u.val + a) % N := by
  have hN : 0 < N := by omega
  let v' : Fin N := shiftV N hN v 1
  set z : ℕ := (v.val + N - u.val) % N
  have hz : z < N := Nat.mod_lt _ hN
  have hz' : (v'.val + N - u.val) % N = (z + 1) % N := distMod_succ u v
  have hv'_eq_u : v'.val = u.val ↔ (v'.val + N - u.val) % N = 0 := by
    have hu : u.val < N := u.isLt
    have hv' : v'.val < N := v'.isLt
    constructor
    · intro h
      rw [h]
      have : u.val + N - u.val = N := by omega
      rw [this, Nat.mod_self]
    · intro h
      by_cases hle : u.val ≤ v'.val
      · have heq : v'.val + N - u.val = (v'.val - u.val) + N := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
  have hv'_eq_ua : v'.val = (u.val + a) % N ↔ (v'.val + N - u.val) % N = a := by
    have hu : u.val < N := u.isLt
    have hv' : v'.val < N := v'.isLt
    have hrec : (u.val + (v'.val + N - u.val) % N) % N = v'.val := by
      rw [add_mod_right_eq]
      have : u.val + (v'.val + N - u.val) = v'.val + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv']
    constructor
    · intro h
      have hmod : (u.val + (v'.val + N - u.val) % N) % N = (u.val + a) % N := by
        rw [hrec, h]
      exact mod_add_cancel (Nat.mod_lt _ hN) haN hmod
    · intro h
      rw [← hrec, h]
  rw [hv'_eq_u, hv'_eq_ua]
  change (decide (z < a) ≠ decide ((v'.val + N - u.val) % N < a)) ↔
    ((v'.val + N - u.val) % N = 0 ∨ (v'.val + N - u.val) % N = a)
  rw [hz']
  by_cases hlt : z + 1 < N
  · rw [Nat.mod_eq_of_lt hlt]
    by_cases hza : z < a <;> by_cases hz1a : z + 1 < a <;> simp [hza, hz1a] <;> omega
  · have hzN : z + 1 = N := by omega
    rw [hzN, Nat.mod_self]
    have hza : ¬ (z < a) := by omega
    simp [hza, ha0]

/-- Along any run of `L` consecutive vertices with `L - 1 ≤ a` and `L - 1 ≤ N - a`,
    a single cyclic arc of width `a` can change value at most once. -/
theorem inArc_flip_at_most_once {N a L : ℕ} (ha0 : 0 < a) (haN : a < N)
    (hLa : L - 1 ≤ a) (hLNa : L - 1 ≤ N - a)
    (u x : Fin N) {k₁ k₂ : ℕ} (hk₁ : k₁ < L - 1) (hk₂ : k₂ < L - 1)
    (hf₁ : inArc N a u (shiftV N (by omega) x k₁) ≠
           inArc N a u (shiftV N (by omega) x (k₁ + 1)))
    (hf₂ : inArc N a u (shiftV N (by omega) x k₂) ≠
           inArc N a u (shiftV N (by omega) x (k₂ + 1))) :
    k₁ = k₂ := by
  have hN : 0 < N := by omega
  have flip_end : ∀ k,
      inArc N a u (shiftV N hN x k) ≠ inArc N a u (shiftV N hN x (k + 1)) →
      (x.val + k + 1) % N = u.val ∨ (x.val + k + 1) % N = (u.val + a) % N := by
    intro k hfk
    have hstep : shiftV N hN (shiftV N hN x k) 1 = shiftV N hN x (k + 1) := shiftV_add hN x k 1
    rw [← hstep] at hfk
    have hiff := (inArc_flip_iff ha0 haN u (shiftV N hN x k)).mp hfk
    rw [hstep] at hiff
    simpa [shiftV, Nat.add_assoc] using hiff
  have h₁ := flip_end k₁ hf₁
  have h₂ := flip_end k₂ hf₂
  have step : ∀ {i j : ℕ}, i < j → j < L - 1 →
      ((x.val + i + 1) % N = u.val ∨ (x.val + i + 1) % N = (u.val + a) % N) →
      ((x.val + j + 1) % N = u.val ∨ (x.val + j + 1) % N = (u.val + a) % N) → False := by
    intro i j hij hj hi_end hj_end
    set δ : ℕ := j - i
    have hδ0 : 0 < δ := by omega
    have hδa : δ < a := by omega
    have hδNa : δ < N - a := by omega
    have hδN : δ < N := by omega
    have hshift : (x.val + j + 1) % N = ((x.val + i + 1) % N + δ) % N := by
      rw [mod_add_left_eq]
      congr 1
      omega
    have hu_mod : (u.val + 0) % N = u.val := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt u.isLt]
    rcases hi_end with hi_u | hi_ua <;> rcases hj_end with hj_u | hj_ua
    · rw [hi_u, hj_u] at hshift
      have h0 : (u.val + 0) % N = (u.val + δ) % N := hu_mod.trans hshift
      have := mod_add_cancel hN hδN h0
      omega
    · rw [hi_u, hj_ua] at hshift
      have := mod_add_cancel haN hδN hshift
      omega
    · rw [hi_ua, hj_u] at hshift
      rw [mod_add_left_eq, Nat.add_assoc] at hshift
      have h0 : (u.val + 0) % N = (u.val + (a + δ)) % N := hu_mod.trans hshift
      have := mod_add_cancel hN (by omega) h0
      omega
    · rw [hi_ua, hj_ua] at hshift
      rw [mod_add_left_eq] at hshift
      have h0 : ((u.val + a) + 0) % N = ((u.val + a) + δ) % N := by
        simpa [Nat.add_zero] using hshift
      have := mod_add_cancel hN hδN h0
      omega
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact False.elim (step hlt hk₂ h₁ h₂)
  · rfl
  · exact False.elim (step hgt hk₁ h₂ h₁)

/-! ## Two-Round Adaptive Protocols & Transcript Separation -/

/-- A deterministic two-round adaptive search protocol on `Fin N` using width-`a` cyclic arcs:
    an arbitrary first batch of `b` query starts, followed by an adaptive second batch of
    at most `s` query starts chosen as a function of the first-round answer pattern. -/
structure TwoRoundProtocol (N a b s : ℕ) where
  /-- Field `first`. -/
  first : Fin b → Fin N
  /-- Field `secondLen`. -/
  secondLen : (Fin b → Bool) → ℕ
  /-- Field `secondLen_le`. -/
  secondLen_le : ∀ pat, secondLen pat ≤ s
  /-- Field `second`. -/
  second : ∀ pat, Fin (secondLen pat) → Fin N

/-- The first-round answer pattern produced by hidden vertex `x`. -/
def TwoRoundProtocol.firstAns {N a b s : ℕ} (P : TwoRoundProtocol N a b s) (x : Fin N) :
    Fin b → Bool :=
  fun i => inArc N a (P.first i) x

/-- The full adaptive two-round transcript produced by hidden vertex `x`. -/
def TwoRoundProtocol.transcript {N a b s : ℕ} (P : TwoRoundProtocol N a b s) (x : Fin N) :
    Sigma (fun pat : Fin b → Bool => Fin (P.secondLen pat) → Bool) :=
  ⟨P.firstAns x, fun j => inArc N a (P.second (P.firstAns x) j) x⟩

lemma transcript_eq_of_pat {N a b s : ℕ} (P : TwoRoundProtocol N a b s)
    {x y : Fin N} {pat : Fin b → Bool}
    (hx : P.firstAns x = pat) (hy : P.firstAns y = pat)
    (hsec : ∀ j : Fin (P.secondLen pat),
      inArc N a (P.second pat j) x = inArc N a (P.second pat j) y) :
    P.transcript x = P.transcript y := by
  have haux : ∀ (p : Fin b → Bool) (z : Fin N), P.firstAns z = p →
      P.transcript z = ⟨p, fun j => inArc N a (P.second p j) z⟩ := by
    intro p z hz
    unfold TwoRoundProtocol.transcript
    cases hz
    rfl
  rw [haux pat x hx, haux pat y hy]
  congr 1
  funext j
  exact hsec j

/-- In any transcript-separating two-round protocol with `s + 1 ≤ a` and `s + 1 ≤ N - a`,
    no run of `s + 2` consecutive vertices can produce identical first-round answers. -/
theorem no_constant_run {N a b s : ℕ} (ha0 : 0 < a) (haN : a < N)
    (hsa : s + 1 ≤ a) (hsNa : s + 1 ≤ N - a)
    (P : TwoRoundProtocol N a b s) (hP : Function.Injective P.transcript)
    (x : Fin N) :
    ¬ (∀ k < s + 2, P.firstAns (shiftV N (by omega) x k) = P.firstAns x) := by
  intro hconst
  have hN : 0 < N := by omega
  set pat := P.firstAns x
  set m := P.secondLen pat
  let flips : Fin m → Finset ℕ := fun j =>
    (Finset.range (s + 1)).filter (fun k =>
      inArc N a (P.second pat j) (shiftV N hN x k) ≠
      inArc N a (P.second pat j) (shiftV N hN x (k + 1)))
  have hflip1 : ∀ j : Fin m, (flips j).card ≤ 1 := by
    intro j
    apply card_le_one_of_eq
    intro k₁ hk₁ k₂ hk₂
    rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    exact inArc_flip_at_most_once (L := s + 2) ha0 haN (by omega) (by omega)
      (P.second pat j) x (by omega) (by omega) hk₁.2 hk₂.2
  let allFlips : Finset ℕ := Finset.univ.biUnion flips
  have hcard : allFlips.card < (Finset.range (s + 1)).card := by
    rw [Finset.card_range]
    have hle : allFlips.card ≤ s := by
      calc
        allFlips.card
            ≤ ∑ j : Fin m, (flips j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin m, 1 := Finset.sum_le_sum (fun j _ => hflip1 j)
        _ = m := by simp
        _ ≤ s := P.secondLen_le pat
    omega
  rcases exists_mem_not_in_of_card_lt hcard with ⟨k, hk_range, hk_not⟩
  rw [Finset.mem_range] at hk_range
  have hsec : ∀ j : Fin m,
      inArc N a (P.second pat j) (shiftV N hN x k) =
      inArc N a (P.second pat j) (shiftV N hN x (k + 1)) := by
    intro j
    by_contra hne
    apply hk_not
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_range, hne⟩⟩
  have htr : P.transcript (shiftV N hN x k) = P.transcript (shiftV N hN x (k + 1)) :=
    transcript_eq_of_pat P (hconst k (by omega)) (hconst (k + 1) (by omega)) hsec
  have hveq : shiftV N hN x k = shiftV N hN x (k + 1) := hP htr
  have hval : ((x.val + k) + 0) % N = ((x.val + k) + 1) % N := by
    have := congrArg Fin.val hveq
    simpa [shiftV, Nat.add_assoc] using this
  have h01 := mod_add_cancel (by omega) (by omega) hval
  omega

/-- Every vertex `y < N` is covered by a forward window of length `s + 1` anchored at
    either the start or the end of some first-round query. -/
theorem endpoint_window_cover {N a b s : ℕ} (ha0 : 0 < a) (haN : a < N)
    (hsa : s + 1 ≤ a) (hsNa : s + 1 ≤ N - a)
    (P : TwoRoundProtocol N a b s) (hP : Function.Injective P.transcript)
    (y : ℕ) (hy : y < N) :
    ∃ i : Fin b, ∃ d < s + 1,
      y = ((P.first i).val + d) % N ∨ y = ((P.first i).val + a + d) % N := by
  have hN : 0 < N := by omega
  have hsN : s + 1 ≤ N := by omega
  let x : Fin N := ⟨(y + (N - (s + 1))) % N, Nat.mod_lt _ hN⟩
  have hex_step : ∃ k < s + 1,
      P.firstAns (shiftV N hN x k) ≠ P.firstAns (shiftV N hN x (k + 1)) := by
    by_contra hall
    apply no_constant_run ha0 haN hsa hsNa P hP x
    intro k hk
    induction k with
    | zero => rw [shiftV_zero]
    | succ k ih =>
      have heq_step : P.firstAns (shiftV N hN x k) = P.firstAns (shiftV N hN x (k + 1)) := by
        by_contra hne
        exact hall ⟨k, by omega, hne⟩
      rw [← heq_step]
      exact ih (by omega)
  rcases hex_step with ⟨k, hk, hne_pat⟩
  have hex_i : ∃ i : Fin b,
      inArc N a (P.first i) (shiftV N hN x k) ≠
      inArc N a (P.first i) (shiftV N hN x (k + 1)) := by
    by_contra hall
    apply hne_pat
    funext i
    by_contra hi
    exact hall ⟨i, hi⟩
  rcases hex_i with ⟨i, hi⟩
  have hstep : shiftV N hN (shiftV N hN x k) 1 = shiftV N hN x (k + 1) := shiftV_add hN x k 1
  rw [← hstep] at hi
  have hend := (inArc_flip_iff ha0 haN (P.first i) (shiftV N hN x k)).mp hi
  rw [hstep] at hend
  set d : ℕ := s - k
  have hd : d < s + 1 := by omega
  have hy_eq : ((shiftV N hN x (k + 1)).val + d) % N = y := by
    calc
      ((shiftV N hN x (k + 1)).val + d) % N
          = ((x.val + (k + 1)) % N + d) % N := rfl
      _ = (x.val + (k + 1) + d) % N := mod_add_left_eq _ _ _
      _ = ((y + (N - (s + 1))) % N + (s + 1)) % N := by
            simp only [x]
            congr 1
            omega
      _ = (y + (N - (s + 1)) + (s + 1)) % N := mod_add_left_eq _ _ _
      _ = (y + N) % N := by congr 1; omega
      _ = y % N := Nat.add_mod_right y N
      _ = y := Nat.mod_eq_of_lt hy
  refine ⟨i, d, hd, ?_⟩
  rcases hend with hstart | hend'
  · left
    rw [← hy_eq, hstart]
  · right
    rw [← hy_eq, hend', mod_add_left_eq]

/-! ## Connection to `PairedCover.lean` -/

/-- Projected incidence matrix on residues `r < N` for `b` queries with starts `u j`
    and widths `w j`, subdividing each cell into `q` sites and using windows of `h` cells. -/
def projHits (N q h : ℕ) (u w : ℕ → ℕ) (r j : ℕ) : ℕ :=
  (if ∃ s : Fin (q * h), (q * u j + s.val) % N = r then 1 else 0) +
  (if ∃ s : Fin (q * h), (q * (u j + w j) + s.val) % N = r then 1 else 0)

lemma projHits_pair (N q h : ℕ) (u w : ℕ → ℕ) (r j : ℕ) :
    projHits N q h u w r j ≤ 2 := by
  unfold projHits
  split <;> split <;> omega

lemma lift_site_identities {N q h e r c d : ℕ}
    (hq : 0 < q) (hr : r < N) (hc : c < q) (hd : d < h)
    (hcell : (r + c * N) / q = (e + d) % N) :
    let s := q * d + (r + c * N) % q
    s < q * h ∧ (q * e + s) % (q * N) = r + c * N ∧ (q * e + s) % N = r := by
  intro s
  have ht : (r + c * N) % q < q := Nat.mod_lt _ hq
  have hs_lt : s < q * h := by
    dsimp only [s]
    calc
      q * d + (r + c * N) % q < q * d + q := by omega
      _ = q * (d + 1) := by ring
      _ ≤ q * h := Nat.mul_le_mul_left q hd
  have hdiv_r : q * ((r + c * N) / q) + (r + c * N) % q = r + c * N :=
    Nat.div_add_mod (r + c * N) q
  have hdiv_e : N * ((e + d) / N) + (e + d) % N = e + d :=
    Nat.div_add_mod (e + d) N
  have hrc_lt : r + c * N < q * N := by
    have h1 : c + 1 ≤ q := hc
    nlinarith
  have hsum : q * e + s = (r + c * N) + ((e + d) / N) * (q * N) := by
    calc
      q * e + s = q * (e + d) + (r + c * N) % q := by dsimp only [s]; ring
      _ = q * (N * ((e + d) / N) + (e + d) % N) + (r + c * N) % q := by rw [hdiv_e]
      _ = (q * ((e + d) % N) + (r + c * N) % q) + ((e + d) / N) * (q * N) := by ring
      _ = (q * ((r + c * N) / q) + (r + c * N) % q) + ((e + d) / N) * (q * N) := by rw [hcell]
      _ = (r + c * N) + ((e + d) / N) * (q * N) := by rw [hdiv_r]
  have hmod_qN : (q * e + s) % (q * N) = r + c * N := by
    rw [hsum, add_mul_mod_eq, Nat.mod_eq_of_lt hrc_lt]
  have hmod_N : (q * e + s) % N = r := by
    have hsum2 : q * e + s = r + (c + ((e + d) / N) * q) * N := by
      rw [hsum]; ring
    rw [hsum2, add_mul_mod_eq, Nat.mod_eq_of_lt hr]
  exact ⟨hs_lt, hmod_qN, hmod_N⟩

lemma lift_window_unique {N q h e r c₁ c₂ d₁ d₂ : ℕ}
    (hN : 0 < N) (hq : 0 < q) (hqh : q * h ≤ N)
    (hr : r < N) (hc₁ : c₁ < q) (hc₂ : c₂ < q) (hd₁ : d₁ < h) (hd₂ : d₂ < h)
    (h₁ : (r + c₁ * N) / q = (e + d₁) % N)
    (h₂ : (r + c₂ * N) / q = (e + d₂) % N) : c₁ = c₂ := by
  have id₁ := lift_site_identities hq hr hc₁ hd₁ h₁
  have id₂ := lift_site_identities hq hr hc₂ hd₂ h₂
  set s₁ := q * d₁ + (r + c₁ * N) % q
  set s₂ := q * d₂ + (r + c₂ * N) % q
  have hs_eq : s₁ = s₂ :=
    mod_add_cancel (Nat.lt_of_lt_of_le id₁.1 hqh) (Nat.lt_of_lt_of_le id₂.1 hqh)
      (id₁.2.2.trans id₂.2.2.symm)
  have hrc_eq : r + c₁ * N = r + c₂ * N := by
    rw [← id₁.2.1, hs_eq, id₂.2.1]
  have hmul_eq : c₁ * N = c₂ * N := by omega
  nlinarith

lemma projHits_cover {N b q h : ℕ} {u w : ℕ → ℕ}
    (hN : 0 < N) (hq : 0 < q) (hqh : q * h ≤ N)
    (hcov : ∀ y < N, ∃ j < b, ∃ d < h, y = (u j + d) % N ∨ y = (u j + w j + d) % N) :
    ∀ r < N, q ≤ ∑ j ∈ Finset.range b, projHits N q h u w r j := by
  intro r hr
  let S0 : ℕ → Finset ℕ := fun j =>
    (Finset.range q).filter (fun c => ∃ d : Fin h, (r + c * N) / q = (u j + d.val) % N)
  let S1 : ℕ → Finset ℕ := fun j =>
    (Finset.range q).filter (fun c => ∃ d : Fin h, (r + c * N) / q = (u j + w j + d.val) % N)
  have hsub : Finset.range q ⊆ (Finset.range b).biUnion (fun j => S0 j ∪ S1 j) := by
    intro c hc
    rw [Finset.mem_range] at hc
    have hrc_lt : r + c * N < q * N := by
      have : c + 1 ≤ q := hc
      nlinarith
    have hy_lt : (r + c * N) / q < N := by
      by_contra hge
      have hle : N ≤ (r + c * N) / q := by omega
      have hcontr : q * N ≤ r + c * N := by
        calc
          q * N ≤ q * ((r + c * N) / q) := Nat.mul_le_mul_left q hle
          _ ≤ q * ((r + c * N) / q) + (r + c * N) % q := Nat.le_add_right _ _
          _ = r + c * N := Nat.div_add_mod (r + c * N) q
      exact Nat.not_le_of_lt hrc_lt hcontr
    rcases hcov ((r + c * N) / q) hy_lt with ⟨j, hj, d, hd, hcase⟩
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
    rw [Finset.mem_union]
    rcases hcase with h0 | h1
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, ⟨⟨d, hd⟩, h0⟩⟩
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, ⟨⟨d, hd⟩, h1⟩⟩
  have hbound : ∀ (e : ℕ) (S : Finset ℕ),
      (∀ c ∈ S, c < q ∧ ∃ d : Fin h, (r + c * N) / q = (e + d.val) % N) →
      S.card ≤ (if ∃ s : Fin (q * h), (q * e + s.val) % N = r then 1 else 0) := by
    intro e S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · simp
    · have hle1 : S.card ≤ 1 := by
        apply card_le_one_of_eq
        intro c₁ hc₁ c₂ hc₂
        rcases hS c₁ hc₁ with ⟨hc₁q, d₁, hd₁⟩
        rcases hS c₂ hc₂ with ⟨hc₂q, d₂, hd₂⟩
        exact lift_window_unique hN hq hqh hr hc₁q hc₂q d₁.isLt d₂.isLt hd₁ hd₂
      rcases hS c hc with ⟨hcq, d, hd⟩
      have hid := lift_site_identities hq hr hcq d.isLt hd
      have hex : ∃ s : Fin (q * h), (q * e + s.val) % N = r :=
        ⟨⟨q * d.val + (r + c * N) % q, hid.1⟩, hid.2.2⟩
      simp [hex, hle1]
  have hS0 : ∀ j, (S0 j).card ≤
      (if ∃ s : Fin (q * h), (q * u j + s.val) % N = r then 1 else 0) := by
    intro j
    apply hbound (u j) (S0 j)
    intro c hc
    rw [Finset.mem_filter, Finset.mem_range] at hc
    exact hc
  have hS1 : ∀ j, (S1 j).card ≤
      (if ∃ s : Fin (q * h), (q * (u j + w j) + s.val) % N = r then 1 else 0) := by
    intro j
    apply hbound (u j + w j) (S1 j)
    intro c hc
    rw [Finset.mem_filter, Finset.mem_range] at hc
    exact hc
  calc
    q = (Finset.range q).card := (Finset.card_range q).symm
    _ ≤ ((Finset.range b).biUnion (fun j => S0 j ∪ S1 j)).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range b, (S0 j ∪ S1 j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range b, ((S0 j).card + (S1 j).card) :=
          Finset.sum_le_sum (fun j _ => Finset.card_union_le _ _)
    _ ≤ ∑ j ∈ Finset.range b, projHits N q h u w r j :=
          Finset.sum_le_sum (fun j _ => Nat.add_le_add (hS0 j) (hS1 j))

lemma projHits_support {N b q p h E : ℕ} {u w : ℕ → ℕ}
    (hE : ∀ j < b, p * N ≤ q * w j + E ∧ q * w j ≤ p * N + E) :
    ∀ j < b, ((Finset.range N).filter (fun r => 0 < projHits N q h u w r j)).card ≤ q * h + E := by
  intro j hj
  rcases hE j hj with ⟨hE_lo, hE_hi⟩
  rcases le_total (p * N) (q * w j) with hle | hle
  · set δ := q * w j - p * N
    have hδ : δ ≤ E := by omega
    have hqw : q * w j = p * N + δ := by omega
    have hsub : (Finset.range N).filter (fun r => 0 < projHits N q h u w r j) ⊆
        (Finset.range (q * h + E)).image (fun t => (q * u j + t) % N) := by
      intro r hr
      rw [Finset.mem_filter] at hr
      have hpos : 0 < projHits N q h u w r j := hr.2
      unfold projHits at hpos
      rw [Finset.mem_image]
      by_cases h0 : ∃ s : Fin (q * h), (q * u j + s.val) % N = r
      · rcases h0 with ⟨s, hs⟩
        exact ⟨s.val, Finset.mem_range.mpr (by omega), hs⟩
      · have h1 : ∃ s : Fin (q * h), (q * (u j + w j) + s.val) % N = r := by
          by_contra h1'
          simp [h0, h1'] at hpos
        rcases h1 with ⟨s, hs⟩
        refine ⟨δ + s.val, Finset.mem_range.mpr (by omega), ?_⟩
        rw [← hs]
        have heq : q * (u j + w j) + s.val = (q * u j + (δ + s.val)) + p * N := by
          rw [Nat.mul_add, hqw]
          ring
        rw [heq, add_mul_mod_eq]
    calc
      ((Finset.range N).filter (fun r => 0 < projHits N q h u w r j)).card
          ≤ ((Finset.range (q * h + E)).image (fun t => (q * u j + t) % N)).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.range (q * h + E)).card := Finset.card_image_le
      _ = q * h + E := Finset.card_range _
  · set δ := p * N - q * w j
    have hδ : δ ≤ E := by omega
    have hqw : q * w j + δ = p * N := by omega
    have hsub : (Finset.range N).filter (fun r => 0 < projHits N q h u w r j) ⊆
        (Finset.range (q * h + E)).image (fun t => (q * (u j + w j) + t) % N) := by
      intro r hr
      rw [Finset.mem_filter] at hr
      have hpos : 0 < projHits N q h u w r j := hr.2
      unfold projHits at hpos
      rw [Finset.mem_image]
      by_cases h1 : ∃ s : Fin (q * h), (q * (u j + w j) + s.val) % N = r
      · rcases h1 with ⟨s, hs⟩
        exact ⟨s.val, Finset.mem_range.mpr (by omega), hs⟩
      · have h0 : ∃ s : Fin (q * h), (q * u j + s.val) % N = r := by
          by_contra h0'
          simp [h0', h1] at hpos
        rcases h0 with ⟨s, hs⟩
        refine ⟨δ + s.val, Finset.mem_range.mpr (by omega), ?_⟩
        rw [← hs]
        have heq : q * (u j + w j) + (δ + s.val) = (q * u j + s.val) + p * N := by
          rw [Nat.mul_add]
          omega
        rw [heq, add_mul_mod_eq]
    calc
      ((Finset.range N).filter (fun r => 0 < projHits N q h u w r j)).card
          ≤ ((Finset.range (q * h + E)).image (fun t => (q * (u j + w j) + t) % N)).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.range (q * h + E)).card := Finset.card_image_le
      _ = q * h + E := Finset.card_range _

/-- General projected paired-cover bound derived from window coverage and
    connected directly to `PairedCover.projection`. -/
theorem paired_cover_bound {N b q p h E : ℕ} {u w : ℕ → ℕ}
    (hN : 0 < N) (hq : 0 < q) (hqh : q * h ≤ N)
    (hcov : ∀ y < N, ∃ j < b, ∃ d < h, y = (u j + d) % N ∨ y = (u j + w j + d) % N)
    (hE : ∀ j < b, p * N ≤ q * w j + E ∧ q * w j ≤ p * N + E) :
    N * ((q + 1) / 2) ≤ b * (q * h + E) :=
  PairedCover.projection N b q (q * h + E) (projHits N q h u w)
    (projHits_cover hN hq hqh hcov)
    (fun r _ j _ => projHits_pair N q h u w r j)
    (projHits_support hE)

/-- Basic window-counting bound `N ≤ 2 * b * h` from window coverage alone. -/
theorem basic_window_bound {N b h : ℕ} {u w : ℕ → ℕ}
    (hcov : ∀ y < N, ∃ j < b, ∃ d < h, y = (u j + d) % N ∨ y = (u j + w j + d) % N) :
    N ≤ 2 * b * h := by
  let W0 : ℕ → Finset ℕ := fun j => (Finset.range h).image (fun d => (u j + d) % N)
  let W1 : ℕ → Finset ℕ := fun j => (Finset.range h).image (fun d => (u j + w j + d) % N)
  have hsub : Finset.range N ⊆ (Finset.range b).biUnion (fun j => W0 j ∪ W1 j) := by
    intro y hy
    rw [Finset.mem_range] at hy
    rcases hcov y hy with ⟨j, hj, d, hd, hcase⟩
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr hj, Finset.mem_union.mpr ?_⟩
    rcases hcase with h0 | h1
    · left
      exact Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hd, h0.symm⟩
    · right
      exact Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hd, h1.symm⟩
  calc
    N = (Finset.range N).card := (Finset.card_range N).symm
    _ ≤ ((Finset.range b).biUnion (fun j => W0 j ∪ W1 j)).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range b, (W0 j ∪ W1 j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range b, ((W0 j).card + (W1 j).card) :=
          Finset.sum_le_sum (fun j _ => Finset.card_union_le _ _)
    _ ≤ ∑ _j ∈ Finset.range b, (h + h) :=
          Finset.sum_le_sum (fun j _ => Nat.add_le_add
            (le_trans Finset.card_image_le (by rw [Finset.card_range]))
            (le_trans Finset.card_image_le (by rw [Finset.card_range])))
    _ = b * (h + h) := by simp
    _ = 2 * b * h := by ring

/-! ## Main Two-Round Lower Bounds (No Assumed Gap or Incidence Hypotheses) -/

/-- General two-round polygon lower bound via `PairedCover.projection`. -/
theorem two_round_polygon_lb {N p q a b s : ℕ}
    (ha0 : 0 < a) (h2a : 2 * a ≤ N) (hq : 0 < q) (hqa : q * a = p * N)
    (hsa : s + 1 ≤ a) (hqh : q * (s + 1) ≤ N)
    (P : TwoRoundProtocol N a b s) (hP : Function.Injective P.transcript) :
    N * ((q + 1) / 2) ≤ b * (q * (s + 1)) := by
  have haN : a < N := by omega
  have hsNa : s + 1 ≤ N - a := by omega
  let u : ℕ → ℕ := fun j => if hj : j < b then (P.first ⟨j, hj⟩).val else 0
  let w : ℕ → ℕ := fun _ => a
  have hcov : ∀ y < N, ∃ j < b, ∃ d < s + 1,
      y = (u j + d) % N ∨ y = (u j + w j + d) % N := by
    intro y hy
    rcases endpoint_window_cover ha0 haN hsa hsNa P hP y hy with ⟨i, d, hd, hcase⟩
    refine ⟨i.val, i.isLt, d, hd, ?_⟩
    simpa [u, w, i.isLt] using hcase
  have hE : ∀ j < b, p * N ≤ q * w j + 0 ∧ q * w j ≤ p * N + 0 := by
    intro _ _
    dsimp only [w]
    omega
  simpa using paired_cover_bound (E := 0) (u := u) (w := w) (by omega) hq hqh hcov hE

/-- Exact two-round lower bound for polygon sizes `N = q * k * H`, `H = ((q + 1) / 2) * k`,
    `k ≥ 3`, directly invoking `PairedCover.two_batches` with no assumed gap or incidence
    hypotheses. -/
theorem two_round_exact_polygon_lb {p q k b s : ℕ}
    (hp : 0 < p) (h2p : 2 * p ≤ q) (hk : 3 ≤ k)
    (P : TwoRoundProtocol (q * k * ((q + 1) / 2 * k)) (p * k * ((q + 1) / 2 * k)) b s)
    (hP : Function.Injective P.transcript) :
    2 * ((q + 1) / 2 * k) - 1 ≤ b + s := by
  let H : ℕ := (q + 1) / 2 * k
  let N : ℕ := q * k * H
  let a : ℕ := p * k * H
  change 2 * H - 1 ≤ b + s
  have hq : 0 < q := by omega
  have hm : 1 ≤ (q + 1) / 2 := by omega
  have hH : 3 ≤ H := by
    calc
      3 ≤ k := hk
      _ = 1 * k := (Nat.one_mul k).symm
      _ ≤ (q + 1) / 2 * k := Nat.mul_le_mul_right k hm
  have ha0 : 0 < a := Nat.mul_pos (Nat.mul_pos hp (by omega)) (by omega)
  have h2a : 2 * a ≤ N := by
    calc
      2 * a = (2 * p) * (k * H) := by dsimp only [a]; ring
      _ ≤ q * (k * H) := Nat.mul_le_mul_right (k * H) h2p
      _ = N := by dsimp only [N]; ring
  have haN : a < N := by omega
  by_contra hlt
  have hbs : b + s + 1 < 2 * H := by omega
  have hs1 : s + 1 < 2 * H := by omega
  have hsa : s + 1 ≤ a := by
    calc
      s + 1 ≤ 3 * H := by omega
      _ ≤ k * H := Nat.mul_le_mul_right H hk
      _ ≤ p * (k * H) := Nat.le_mul_of_pos_left (k * H) hp
      _ = a := by dsimp only [a]; ring
  have hsNa : s + 1 ≤ N - a := by omega
  have hqh : q * (s + 1) ≤ N := by
    have h1 : s + 1 ≤ k * H := by
      calc
        s + 1 ≤ 3 * H := by omega
        _ ≤ k * H := Nat.mul_le_mul_right H hk
    calc
      q * (s + 1) ≤ q * (k * H) := Nat.mul_le_mul_left q h1
      _ = N := by dsimp only [N]; ring
  let u : ℕ → ℕ := fun j => if hj : j < b then (P.first ⟨j, hj⟩).val else 0
  let w : ℕ → ℕ := fun _ => a
  have hcov : ∀ y < N, ∃ j < b, ∃ d < s + 1,
      y = (u j + d) % N ∨ y = (u j + w j + d) % N := by
    intro y hy
    rcases endpoint_window_cover ha0 haN hsa hsNa P hP y hy with ⟨i, d, hd, hcase⟩
    refine ⟨i.val, i.isLt, d, hd, ?_⟩
    simpa [u, w, i.isLt] using hcase
  have hqa : q * a = p * N := by
    dsimp only [a, N]; ring
  have hE : ∀ j < b, p * N ≤ q * w j + 0 ∧ q * w j ≤ p * N + 0 := by
    intro _ _
    dsimp only [w]
    omega
  have htb : 2 * H ≤ b + s + 1 :=
    PairedCover.two_batches q k b s hq H rfl (projHits N q (s + 1) u w)
      (projHits_cover (by omega) hq hqh hcov)
      (fun r _ j _ => projHits_pair N q (s + 1) u w r j)
      (fun j hj => by simpa using projHits_support hE j hj)
  omega

/-- Main 216-gon two-round lower bound for quarters (width 54):
    every adaptive two-round protocol distinguishing all 216 vertices requires `b + s ≥ 20`. -/
theorem lower_bound_216_54 {b s : ℕ} (P : TwoRoundProtocol 216 54 b s)
    (hP : Function.Injective P.transcript) :
    20 ≤ b + s := by
  by_contra hlt
  have h19 : b + s ≤ 19 := by omega
  have hproj : 216 * ((4 + 1) / 2) ≤ b * (4 * (s + 1)) :=
    two_round_polygon_lb (p := 1) (q := 4)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) P hP
  have hprod : 108 ≤ b * (s + 1) := by
    have hproj' : 4 * 108 ≤ 4 * (b * (s + 1)) := by
      calc
        4 * 108 = 216 * ((4 + 1) / 2) := by decide
        _ ≤ b * (4 * (s + 1)) := hproj
        _ = 4 * (b * (s + 1)) := by ring
    omega
  have hsum : b + (s + 1) ≤ 20 := by omega
  have hamgm : 4 * (b * (s + 1)) ≤ (b + (s + 1)) * (b + (s + 1)) := by
    have hz : ((b : ℤ) - (s + 1 : ℤ)) ^ 2 ≥ 0 := sq_nonneg _
    have h4 : 4 * ((b : ℤ) * (s + 1 : ℤ)) ≤ ((b : ℤ) + (s + 1 : ℤ)) ^ 2 := by nlinarith
    exact_mod_cast (by nlinarith : (4 * (b * (s + 1)) : ℤ) ≤ ((b + (s + 1)) * (b + (s + 1)) : ℤ))
  nlinarith

/-- Main 216-gon two-round lower bound for thirds (width 72):
    every adaptive two-round protocol distinguishing all 216 vertices requires `b + s ≥ 23`.
    Connects directly to `PairedCover.two_batches` at `q = 3, k = 6, H = 12`. -/
theorem lower_bound_216_72 {b s : ℕ} (P : TwoRoundProtocol 216 72 b s)
    (hP : Function.Injective P.transcript) :
    23 ≤ b + s := by
  have h := two_round_exact_polygon_lb (p := 1) (q := 3) (k := 6)
    (by omega) (by omega) (by omega) P hP
  omega

end CircleSearch

end

end Papers.circle_search
