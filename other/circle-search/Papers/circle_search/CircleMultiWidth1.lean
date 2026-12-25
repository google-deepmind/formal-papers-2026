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
public import Papers.circle_search.CircleMultiRound

/-!
# CircleMultiWidth1

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

open Finset
open CircleSearch
open CircleMultiRound

namespace CircleMultiWidth

/-! ## Elementary Modular, Division, and Power Helpers -/

lemma mod_add_left_eq (a b n : ℕ) : (a % n + b) % n = (a + b) % n := by
  rw [Nat.add_mod (a % n) b n, Nat.mod_mod, ← Nat.add_mod]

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

lemma dvd_mod_of_dvd_of_dvd {d x Q : ℕ} (hx : d ∣ x) (hQ : d ∣ Q) : d ∣ x % Q := by
  rcases hx with ⟨a, ha⟩
  rcases hQ with ⟨b, hb⟩
  by_cases hd0 : d = 0
  · subst hd0
    have hx0 : x = 0 := by simpa using ha
    rw [hx0, Nat.zero_mod]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    set q := x / Q
    have hdiv : Q * q + x % Q = x := Nat.div_add_mod x Q
    have hle : d * (b * q) ≤ d * a := by
      calc
        d * (b * q) = (d * b) * q := by ring
        _ = Q * q := by rw [← hb]
        _ ≤ Q * q + x % Q := Nat.le_add_right _ _
        _ = x := hdiv
        _ = d * a := ha
    have hsub : b * q ≤ a := Nat.le_of_mul_le_mul_left hle hd_pos
    refine ⟨a - b * q, ?_⟩
    have h1 : Q * q + x % Q = Q * q + d * (a - b * q) := by
      calc
        Q * q + x % Q = x := hdiv
        _ = d * a := ha
        _ = d * ((a - b * q) + b * q) := by rw [Nat.sub_add_cancel hsub]
        _ = (d * b) * q + d * (a - b * q) := by ring
        _ = Q * q + d * (a - b * q) := by rw [← hb]
    exact (show ∀ u v w : ℕ, u + v = u + w → v = w by intros; omega) _ _ _ h1

lemma pow_add_one_le_add_one_pow {X : ℝ} (hX : 0 ≤ X) :
    ∀ {u : ℕ}, 1 ≤ u → X ^ u + 1 ≤ (X + 1) ^ u
  | 0, hu => by omega
  | 1, _ => by simp
  | u + 2, _ => by
      have ih := pow_add_one_le_add_one_pow hX (u := u + 1) (by omega)
      have hmul : (X ^ (u + 1) + 1) * (X + 1) ≤ (X + 1) ^ (u + 1) * (X + 1) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hXpow : 0 ≤ X ^ (u + 1) := pow_nonneg hX (u + 1)
      calc
        X ^ (u + 2) + 1 = X ^ (u + 1) * X + 1 := by rw [pow_succ]
        _ ≤ X ^ (u + 1) * X + X ^ (u + 1) + X + 1 := by linarith
        _ = (X ^ (u + 1) + 1) * (X + 1) := by ring
        _ ≤ (X + 1) ^ (u + 1) * (X + 1) := hmul
        _ = (X + 1) ^ (u + 2) := (pow_succ (X + 1) (u + 1)).symm

/-! ## LCM of Denominators & Coprimality of Scaled Steps -/

/-- Least common multiple of denominators of a list of `(p, q)` pairs. -/
def denomLcm (widths : List (ℕ × ℕ)) : ℕ :=
  widths.foldr (fun w acc => Nat.lcm w.2 acc) 1

lemma denomLcm_pos : ∀ (widths : List (ℕ × ℕ)),
    (∀ w ∈ widths, 0 < w.2) → 0 < denomLcm widths
  | [], _ => by simp [denomLcm]
  | w :: ws, hw => by
      have hw0 : 0 < w.2 := hw w List.mem_cons_self
      have hws : 0 < denomLcm ws := denomLcm_pos ws (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      have hne : Nat.lcm w.2 (denomLcm ws) ≠ 0 := by
        intro h0
        have := Nat.lcm_eq_zero_iff.mp h0
        omega
      simpa [denomLcm] using Nat.pos_of_ne_zero hne

lemma dvd_denomLcm : ∀ (widths : List (ℕ × ℕ)) (w : ℕ × ℕ),
    w ∈ widths → w.2 ∣ denomLcm widths
  | [], _, h => nomatch h
  | w' :: ws, w, h => by
      simp only [denomLcm, List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Nat.dvd_lcm_left w.2 (denomLcm ws)
      · exact dvd_trans (dvd_denomLcm ws w hmem) (Nat.dvd_lcm_right w'.2 (denomLcm ws))

lemma denomLcm_dvd : ∀ (widths : List (ℕ × ℕ)) (M : ℕ),
    (∀ w ∈ widths, w.2 ∣ M) → denomLcm widths ∣ M
  | [], _, _ => by simp [denomLcm]
  | w :: ws, M, h => by
      simp only [denomLcm, List.foldr_cons]
      exact Nat.lcm_dvd (h w List.mem_cons_self)
        (denomLcm_dvd ws M (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- Scaled step lengths `s_j = p_j * (Q / q_j)` for a list of fractions `(p_j, q_j)`. -/
def scaledSteps (widths : List (ℕ × ℕ)) : List ℕ :=
  let Q := denomLcm widths
  widths.map (fun w => w.1 * (Q / w.2))

/-- Folded GCD of a list of steps with `Q`. -/
def listGcd (Q : ℕ) (steps : List ℕ) : ℕ :=
  steps.foldr Nat.gcd Q

lemma listGcd_dvd_base (Q : ℕ) : ∀ (steps : List ℕ), listGcd Q steps ∣ Q
  | [] => dvd_refl Q
  | s :: ss => dvd_trans (Nat.gcd_dvd_right s (listGcd Q ss)) (listGcd_dvd_base Q ss)

lemma listGcd_dvd_mem (Q : ℕ) : ∀ (steps : List ℕ) (s : ℕ), s ∈ steps → listGcd Q steps ∣ s
  | [], _, h => nomatch h
  | s' :: ss, s, h => by
      simp only [listGcd, List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Nat.gcd_dvd_left s (listGcd Q ss)
      · exact dvd_trans (Nat.gcd_dvd_right s' (listGcd Q ss)) (listGcd_dvd_mem Q ss s hmem)

lemma mul_div_left_eq {n m : ℕ} (hn : 0 < n) : (n * m) / n = m := by
  simpa using mul_add_div_eq (M := n) (t := m) (d := 0) hn

/-- The scaled steps `s_j = p_j * (Q / q_j)` together with `Q = lcm q_j` have GCD `1`. -/
theorem listGcd_scaledSteps_eq_one (widths : List (ℕ × ℕ))
    (hvalid : ∀ w ∈ widths, 0 < w.2 ∧ Nat.Coprime w.1 w.2) :
    listGcd (denomLcm widths) (scaledSteps widths) = 1 := by
  set Q := denomLcm widths
  set d := listGcd Q (scaledSteps widths)
  have hQpos : 0 < Q := denomLcm_pos widths (fun w hw => (hvalid w hw).1)
  have hdQ : d ∣ Q := listGcd_dvd_base Q (scaledSteps widths)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdQ hQpos
  by_contra hne1
  rcases Nat.exists_prime_and_dvd hne1 with ⟨ℓ, hℓ_prime, hℓ_dvd_d⟩
  have hℓ_dvd_Q : ℓ ∣ Q := dvd_trans hℓ_dvd_d hdQ
  have hℓ_ge2 : 2 ≤ ℓ := hℓ_prime.two_le
  -- Some `w ∈ widths` must satisfy `¬ (ℓ ∣ Q / w.2)`; otherwise `Q / ℓ` is a common multiple.
  have hex_w : ∃ w ∈ widths, ¬ (ℓ ∣ Q / w.2) := by
    by_contra hall
    have hcm : ∀ w ∈ widths, w.2 ∣ Q / ℓ := by
      intro w hw
      have hℓ_div : ℓ ∣ Q / w.2 := by
        by_contra hnd
        exact hall ⟨w, hw, hnd⟩
      rcases hℓ_div with ⟨k, hk⟩
      have hmul : w.2 * (Q / w.2) = Q := Nat.mul_div_cancel' (dvd_denomLcm widths w hw)
      have hQeq : ℓ * (w.2 * k) = Q := by
        calc
          ℓ * (w.2 * k) = w.2 * (ℓ * k) := by ring
          _ = w.2 * (Q / w.2) := by rw [← hk]
          _ = Q := hmul
      have hQdiv : Q / ℓ = w.2 * k := by
        rw [← hQeq, mul_div_left_eq (by omega)]
      exact ⟨k, hQdiv⟩
    have hQ_dvd : Q ∣ Q / ℓ := denomLcm_dvd widths (Q / ℓ) hcm
    rcases hℓ_dvd_Q with ⟨m, hm⟩
    have hm_pos : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this, Nat.mul_zero] at hm
      omega
    have hQdiv_eq : Q / ℓ = m := by
      rw [hm, mul_div_left_eq (by omega)]
    rw [hQdiv_eq] at hQ_dvd
    have hle : Q ≤ m := Nat.le_of_dvd hm_pos hQ_dvd
    nlinarith
  rcases hex_w with ⟨w, hw_mem, hℓ_ndvd_div⟩
  have hmem_s : w.1 * (Q / w.2) ∈ scaledSteps widths :=
    List.mem_map.mpr ⟨w, hw_mem, rfl⟩
  have hℓ_dvd_s : ℓ ∣ w.1 * (Q / w.2) :=
    dvd_trans hℓ_dvd_d (listGcd_dvd_mem Q (scaledSteps widths) _ hmem_s)
  have hℓ_dvd_p : ℓ ∣ w.1 := by
    rcases hℓ_prime.dvd_mul.mp hℓ_dvd_s with hp | hdiv
    · exact hp
    · exact False.elim (hℓ_ndvd_div hdiv)
  have hℓ_dvd_q : ℓ ∣ w.2 := by
    have hmul : w.2 * (Q / w.2) = Q := Nat.mul_div_cancel' (dvd_denomLcm widths w hw_mem)
    rw [← hmul] at hℓ_dvd_Q
    rcases hℓ_prime.dvd_mul.mp hℓ_dvd_Q with hq | hdiv
    · exact hq
    · exact False.elim (hℓ_ndvd_div hdiv)
  have hℓ_dvd_1 : ℓ ∣ 1 := by
    have hcop := (hvalid w hw_mem).2
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hℓ_dvd_p hℓ_dvd_q
  have hle1 : ℓ ≤ 1 := Nat.le_of_dvd (by omega) hℓ_dvd_1
  omega

/-! ## Coset-Reversing Hamiltonian Path in `ℤ / Q ℤ` -/

lemma coprime_div_gcd {d s : ℕ} (hd : 0 < d) :
    Nat.Coprime (d / Nat.gcd d s) (s / Nat.gcd d s) := by
  set g := Nat.gcd d s
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s hd
  have hgd : g ∣ d := Nat.gcd_dvd_left d s
  have hgs : g ∣ s := Nat.gcd_dvd_right d s
  have hgcd_eq : Nat.gcd (d / g) (s / g) * g = g := by
    calc
      Nat.gcd (d / g) (s / g) * g = Nat.gcd (d / g * g) (s / g * g) :=
        (Nat.gcd_mul_right (d / g) g (s / g)).symm
      _ = Nat.gcd d s := by rw [Nat.div_mul_cancel hgd, Nat.div_mul_cancel hgs]
      _ = g := rfl
  have h1 : Nat.gcd (d / g) (s / g) = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : Nat.gcd (d / g) (s / g) = 0 := by omega
      rw [this, Nat.zero_mul] at hgcd_eq
      omega
    · have : 2 ≤ Nat.gcd (d / g) (s / g) := by omega
      nlinarith
  exact h1

private def cosetPathPos (M : ℕ) (hM_pos : 0 < M) (c r : ℕ) : Fin M :=
  ⟨if c % 2 = 0 then r % M else M - 1 - r % M, by
    have hr : r % M < M := Nat.mod_lt r hM_pos
    split <;> omega⟩

private lemma cosetPath_inj {Q s d : ℕ} (hQ : 0 < Q) (hd_dvd_Q : d ∣ Q)
    (path : Fin (Q / d) → ℕ) (hpath_prop : ∀ i, path i < Q ∧ d ∣ path i)
    (hpath_inj : Function.Injective path) :
    let d' := Nat.gcd s d
    let M := Q / d
    have hM_pos : 0 < M :=
      Nat.pos_of_ne_zero (fun h0 => by
        have hM_mul : d * M = Q := Nat.mul_div_cancel' hd_dvd_Q
        rw [h0, Nat.mul_zero] at hM_mul; omega)
    Function.Injective (fun idx : Fin (Q / d') =>
      (path (cosetPathPos M hM_pos (idx.val / M) (idx.val % M)) + (idx.val / M) * s) % Q) := by
  intro d' M hM_pos idx₁ idx₂ heq
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_Q hQ
  have hd'_dvd_d : d' ∣ d := Nat.gcd_dvd_right s d
  have hd'_dvd_s : d' ∣ s := Nat.gcd_dvd_left s d
  have hd'_pos : 0 < d' := Nat.pos_of_dvd_of_pos (dvd_trans hd'_dvd_d hd_dvd_Q) hQ
  set t := d / d'
  have hM_mul : d * M = Q := Nat.mul_div_cancel' hd_dvd_Q
  have ht_mul : d' * t = d := Nat.mul_div_cancel' hd'_dvd_d
  have hM'_eq : Q / d' = t * M := by
    have h1 : d' * (t * M) = Q := by
      calc d' * (t * M) = (d' * t) * M := by ring
        _ = d * M := by rw [ht_mul]
        _ = Q := hM_mul
    rw [← h1, mul_div_left_eq hd'_pos]
  set c₁ := idx₁.val / M
  set r₁ := idx₁.val % M
  set c₂ := idx₂.val / M
  set r₂ := idx₂.val % M
  have hc_lt : ∀ idx : Fin (Q / d'), idx.val / M < t := by
    intro idx
    by_contra hge
    have hdiv := Nat.div_add_mod idx.val M
    have hlt : idx.val < t * M := by rw [← hM'_eq]; exact idx.isLt
    have hcontr : t * M ≤ idx.val := by
      calc t * M = M * t := Nat.mul_comm t M
        _ ≤ M * (idx.val / M) := Nat.mul_le_mul_left M (by omega)
        _ ≤ M * (idx.val / M) + idx.val % M := Nat.le_add_right _ _
        _ = idx.val := hdiv
    exact Nat.not_le_of_lt hlt hcontr
  have hc₁ : c₁ < t := hc_lt idx₁
  have hc₂ : c₂ < t := hc_lt idx₂
  have hc_eq : c₁ = c₂ := by
    have hmod_d : ∀ x : ℕ, (x % Q) % d = x % d := by
      intro x
      have hx : x = x % Q + (M * (x / Q)) * d := by
        have h1 : (d * M) * (x / Q) + x % Q = Q * (x / Q) + x % Q := by rw [hM_mul]
        calc x = Q * (x / Q) + x % Q := (Nat.div_add_mod x Q).symm
          _ = (d * M) * (x / Q) + x % Q := h1.symm
          _ = x % Q + (M * (x / Q)) * d := by ring
      conv_rhs => rw [hx]
      rw [add_mul_mod_eq]
    have h1 : (c₁ * s) % d = (c₂ * s) % d := by
      have hmd : ((path (cosetPathPos M hM_pos c₁ r₁) + c₁ * s) % Q) % d =
          ((path (cosetPathPos M hM_pos c₂ r₂) + c₂ * s) % Q) % d := congrArg (· % d) heq
      rw [hmod_d, hmod_d] at hmd
      rcases (hpath_prop (cosetPathPos M hM_pos c₁ r₁)).2 with ⟨k₁, hk₁⟩
      rcases (hpath_prop (cosetPathPos M hM_pos c₂ r₂)).2 with ⟨k₂, hk₂⟩
      rw [hk₁, hk₂] at hmd
      have hdrop : ∀ (k y : ℕ), (d * k + y) % d = y % d := fun k y => by
        rw [Nat.add_comm, Nat.mul_comm d k, add_mul_mod_eq]
      rwa [hdrop, hdrop] at hmd
    have hstep_c : ∀ {a b : ℕ}, a ≤ b → b < t → (a * s) % d = (b * s) % d → a = b := by
      intro a b hab hb hm
      have hda := Nat.div_add_mod (a * s) d
      have hdb := Nat.div_add_mod (b * s) d
      have hdiv_le : a * s / d ≤ b * s / d := by
        by_contra hgt
        have : b * s / d + 1 ≤ a * s / d := by omega
        have : a * s ≤ b * s := Nat.mul_le_mul_right s hab
        nlinarith
      set qk := b * s / d - a * s / d
      have hmul : (b - a) * s = d * qk := by
        have h1' : (b - a) * s + a * s = b * s := by rw [← Nat.add_mul, Nat.sub_add_cancel hab]
        have h2' : d * qk + d * (a * s / d) = d * (b * s / d) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hdiv_le]
        omega
      have hsd' : d' * (s / d') = s := Nat.mul_div_cancel' hd'_dvd_s
      have hmul_div : (b - a) * (s / d') = t * qk := by
        apply Nat.eq_of_mul_eq_mul_left hd'_pos
        calc d' * ((b - a) * (s / d')) = (b - a) * (d' * (s / d')) := by ring
          _ = (b - a) * s := by rw [hsd']
          _ = d * qk := hmul
          _ = (d' * t) * qk := by rw [ht_mul]
          _ = d' * (t * qk) := by ring
      have hcop : Nat.Coprime t (s / d') := by
        have hc := coprime_div_gcd (d := d) (s := s) hd_pos
        have hcomm : Nat.gcd d s = d' := Nat.gcd_comm d s
        simpa [t, hcomm] using hc
      have htdvd : t ∣ b - a := hcop.dvd_of_dvd_mul_right ⟨qk, hmul_div⟩
      have hba0 : b - a = 0 := by
        by_contra hne0
        have : t ≤ b - a := Nat.le_of_dvd (by omega) htdvd
        omega
      omega
    rcases le_total c₁ c₂ with hle | hle
    · exact hstep_c hle hc₂ h1
    · exact (hstep_c hle hc₁ h1.symm).symm
  have hp_eq : path (cosetPathPos M hM_pos c₁ r₁) = path (cosetPathPos M hM_pos c₂ r₂) := by
    have heq1 : (path (cosetPathPos M hM_pos c₁ r₁) + c₁ * s) % Q =
        (path (cosetPathPos M hM_pos c₂ r₂) + c₂ * s) % Q := heq
    rw [hc_eq] at heq1 ⊢
    have heq' : (c₂ * s + path (cosetPathPos M hM_pos c₂ r₁)) % Q =
        (c₂ * s + path (cosetPathPos M hM_pos c₂ r₂)) % Q := by
      rw [Nat.add_comm (c₂ * s) (path (cosetPathPos M hM_pos c₂ r₁)),
          Nat.add_comm (c₂ * s) (path (cosetPathPos M hM_pos c₂ r₂))]
      exact heq1
    exact mod_add_cancel (hpath_prop _).1 (hpath_prop _).1 heq'
  have hpos_eq : cosetPathPos M hM_pos c₁ r₁ = cosetPathPos M hM_pos c₂ r₂ := hpath_inj hp_eq
  have hr_eq : r₁ = r₂ := by
    have hv : (cosetPathPos M hM_pos c₁ r₁).val = (cosetPathPos M hM_pos c₂ r₂).val :=
      congrArg Fin.val hpos_eq
    have hr₁_lt : r₁ < M := Nat.mod_lt idx₁.val hM_pos
    have hr₂_lt : r₂ < M := Nat.mod_lt idx₂.val hM_pos
    dsimp only [cosetPathPos] at hv
    rw [hc_eq, Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at hv
    split_ifs at hv <;> omega
  apply Fin.ext
  have h1 := Nat.div_add_mod idx₁.val M
  have h2 := Nat.div_add_mod idx₂.val M
  dsimp only [c₁, r₁, c₂, r₂] at hc_eq hr_eq
  rw [← h1, ← h2, hc_eq, hr_eq]

private lemma cosetPath_step {Q s d : ℕ} {ss : List ℕ} (hM_pos : 0 < Q / d)
    (path : Fin (Q / d) → ℕ)
    (hpath_step : ∀ i : ℕ, ∀ hi : i + 1 < Q / d,
      ∃ s₀ ∈ ss,
        (path ⟨i, by omega⟩ + s₀) % Q = path ⟨i + 1, hi⟩ ∨
        (path ⟨i + 1, hi⟩ + s₀) % Q = path ⟨i, by omega⟩) :
    let d' := Nat.gcd s d
    let M := Q / d
    let path' : Fin (Q / d') → ℕ := fun idx =>
      (path (cosetPathPos M hM_pos (idx.val / M) (idx.val % M)) + (idx.val / M) * s) % Q
    ∀ i : ℕ, ∀ hi : i + 1 < Q / d',
      ∃ s₀ ∈ s :: ss,
        (path' ⟨i, by omega⟩ + s₀) % Q = path' ⟨i + 1, hi⟩ ∨
        (path' ⟨i + 1, hi⟩ + s₀) % Q = path' ⟨i, by omega⟩ := by
  intro d' M path' i hi
  set c := i / M
  set r := i % M
  have hdiv_i := Nat.div_add_mod i M
  have hr_lt : r < M := Nat.mod_lt i hM_pos
  by_cases hr1 : r + 1 < M
  · have hdiv_s : (i + 1) / M = c := by
      have heq : i + 1 = M * c + (r + 1) := by dsimp only [c, r]; omega
      rw [heq]; exact mul_add_div_eq hr1
    have hmod_s : (i + 1) % M = r + 1 := by
      have h1 := Nat.div_add_mod (i + 1) M
      rw [hdiv_s] at h1; dsimp only [c, r] at h1 ⊢; omega
    have hshift : ∀ a b s₀ : ℕ, (a + s₀) % Q = b →
        ((a + c * s) % Q + s₀) % Q = (b + c * s) % Q := by
      intro a b s₀ h
      calc ((a + c * s) % Q + s₀) % Q
          = (a + c * s + s₀) % Q := mod_add_left_eq _ _ _
        _ = ((a + s₀) + c * s) % Q := by congr 1; ring
        _ = ((a + s₀) % Q + c * s) % Q := (mod_add_left_eq _ _ _).symm
        _ = (b + c * s) % Q := by rw [h]
    by_cases hpar : c % 2 = 0
    · rcases hpath_step r hr1 with ⟨s₀, hs₀_mem, hs₀_dir⟩
      refine ⟨s₀, List.mem_cons_of_mem s hs₀_mem, ?_⟩
      have hp0 : cosetPathPos M hM_pos c r = ⟨r, hr_lt⟩ := by
        apply Fin.ext; simp [cosetPathPos, hpar, Nat.mod_eq_of_lt hr_lt]
      have hp1 : cosetPathPos M hM_pos ((i + 1) / M) ((i + 1) % M) = ⟨r + 1, hr1⟩ := by
        apply Fin.ext; rw [hdiv_s, hmod_s]; simp [cosetPathPos, hpar, Nat.mod_eq_of_lt hr1]
      dsimp only [path']
      change ((path (cosetPathPos M hM_pos c r) + c * s) % Q + s₀) % Q =
          (path (cosetPathPos M hM_pos ((i + 1) / M) ((i + 1) % M)) + ((i + 1) / M) * s) % Q ∨
        ((path (cosetPathPos M hM_pos ((i + 1) / M) ((i + 1) % M)) + ((i + 1) / M) * s) % Q + s₀) %
            Q = (path (cosetPathPos M hM_pos c r) + c * s) % Q
      rw [hp0, hp1, hdiv_s]
      rcases hs₀_dir with hfwd | hbwd
      · exact Or.inl (hshift _ _ _ hfwd)
      · exact Or.inr (hshift _ _ _ hbwd)
    · set p := M - 1 - (r + 1)
      have hp1_lt : p + 1 < M := by omega
      have hp_lt : p < M := Nat.lt_of_succ_lt hp1_lt
      rcases hpath_step p hp1_lt with ⟨s₀, hs₀_mem, hs₀_dir⟩
      refine ⟨s₀, List.mem_cons_of_mem s hs₀_mem, ?_⟩
      have hp0 : cosetPathPos M hM_pos c r = ⟨p + 1, hp1_lt⟩ := by
        apply Fin.ext
        simp only [cosetPathPos, ite_eq_right hpar, Nat.mod_eq_of_lt hr_lt]; omega
      have hp1 : cosetPathPos M hM_pos ((i + 1) / M) ((i + 1) % M) = ⟨p, hp_lt⟩ := by
        apply Fin.ext; rw [hdiv_s, hmod_s]
        simp only [cosetPathPos, ite_eq_right hpar, Nat.mod_eq_of_lt hr1]; rfl
      dsimp only [path']
      change ((path (cosetPathPos M hM_pos c r) + c * s) % Q + s₀) % Q =
          (path (cosetPathPos M hM_pos ((i + 1) / M) ((i + 1) % M)) + ((i + 1) / M) * s) % Q ∨
        ((path (cosetPathPos M hM_pos ((i + 1) / M) ((i + 1) % M)) + ((i + 1) / M) * s) % Q + s₀) %
            Q = (path (cosetPathPos M hM_pos c r) + c * s) % Q
      rw [hp0, hp1, hdiv_s]
      rcases hs₀_dir with hfwd | hbwd
      · exact Or.inr (hshift _ _ _ hfwd)
      · exact Or.inl (hshift _ _ _ hbwd)
  · have hr_eq : r = M - 1 := by omega
    have hi1_eq : i + 1 = M * (c + 1) := by
      have : M * c + r = i := hdiv_i
      have : r + 1 = M := by omega
      calc i + 1 = M * c + (r + 1) := by omega
        _ = M * c + M := by rw [this]
        _ = M * (c + 1) := by ring
    have hdiv_s : (i + 1) / M = c + 1 := by rw [hi1_eq, mul_div_left_eq hM_pos]
    have hmod_s : (i + 1) % M = 0 := by
      rw [hi1_eq, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
    have hpos_same : cosetPathPos M hM_pos c r =
        cosetPathPos M hM_pos ((i + 1) / M) ((i + 1) % M) := by
      apply Fin.ext
      rw [hdiv_s, hmod_s]
      simp only [cosetPathPos, Nat.mod_eq_of_lt hr_lt, Nat.zero_mod]
      by_cases hpar : c % 2 = 0
      · have hpar1 : ¬ ((c + 1) % 2 = 0) := by omega
        rw [ite_eq_left hpar, ite_eq_right hpar1]; omega
      · have hpar1 : (c + 1) % 2 = 0 := by omega
        rw [ite_eq_right hpar, ite_eq_left hpar1]; omega
    refine ⟨s, List.mem_cons_self, Or.inl ?_⟩
    dsimp only [path']
    change ((path (cosetPathPos M hM_pos c r) + c * s) % Q + s) % Q =
      (path (cosetPathPos M hM_pos ((i + 1) / M) ((i + 1) % M)) + ((i + 1) / M) * s) % Q
    rw [hpos_same, hdiv_s, mod_add_left_eq]
    congr 1; ring

/-- Coset-reversing path induction: for any list `steps` with `d = listGcd Q steps`,
    there is an injective path of length `M = Q / d` visiting all multiples of `d` in
    `{0, ..., Q - 1}` with every consecutive step in `{± s | s ∈ steps}` modulo `Q`. -/
theorem exists_subgroup_path (Q : ℕ) (hQ : 0 < Q) :
    ∀ (steps : List ℕ),
      let d := listGcd Q steps
      ∃ path : Fin (Q / d) → ℕ,
        (∀ i, path i < Q ∧ d ∣ path i) ∧
        Function.Injective path ∧
        (∀ i : ℕ, ∀ hi : i + 1 < Q / d,
          ∃ s ∈ steps,
            (path ⟨i, by omega⟩ + s) % Q = path ⟨i + 1, hi⟩ ∨
            (path ⟨i + 1, hi⟩ + s) % Q = path ⟨i, by omega⟩)
  | [] => by
      dsimp only [listGcd, List.foldr_nil]
      have hQQ : Q / Q = 1 := Nat.div_self hQ
      refine ⟨fun _ => 0, fun _ => ⟨hQ, dvd_zero Q⟩, ?_, fun i hi => by omega⟩
      intro i j _
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      omega
  | s :: ss => by
      set d := listGcd Q ss
      set d' := Nat.gcd s d
      have hd_dvd_Q : d ∣ Q := listGcd_dvd_base Q ss
      have hd'_dvd_d : d' ∣ d := Nat.gcd_dvd_right s d
      have hd'_dvd_s : d' ∣ s := Nat.gcd_dvd_left s d
      have hd'_dvd_Q : d' ∣ Q := dvd_trans hd'_dvd_d hd_dvd_Q
      set M := Q / d
      have hM_mul : d * M = Q := Nat.mul_div_cancel' hd_dvd_Q
      have hM_pos : 0 < M :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hM_mul; omega)
      rcases exists_subgroup_path Q hQ ss with ⟨path, hpath_prop, hpath_inj, hpath_step⟩
      let path' : Fin (Q / d') → ℕ := fun idx =>
        (path (cosetPathPos M hM_pos (idx.val / M) (idx.val % M)) + (idx.val / M) * s) % Q
      refine ⟨path', ?_,
        cosetPath_inj hQ hd_dvd_Q path hpath_prop hpath_inj,
        cosetPath_step hM_pos path hpath_step⟩
      intro idx
      refine ⟨Nat.mod_lt _ hQ, ?_⟩
      have hp_dvd : d' ∣ path (cosetPathPos M hM_pos (idx.val / M) (idx.val % M)) :=
        dvd_trans hd'_dvd_d (hpath_prop _).2
      have hcs_dvd : d' ∣ (idx.val / M) * s := dvd_mul_of_dvd_right hd'_dvd_s _
      exact dvd_mod_of_dvd_of_dvd (dvd_add hp_dvd hcs_dvd) hd'_dvd_Q

/-- Hamiltonian path through all `Q` rows (`0, ..., Q - 1`) using steps in `± (scaledSteps widths)`
    modulo `Q = denomLcm widths`. -/
theorem exists_hamiltonian_row_path (widths : List (ℕ × ℕ))
    (hvalid : ∀ w ∈ widths, 0 < w.2 ∧ Nat.Coprime w.1 w.2) :
    let Q := denomLcm widths
    ∃ path : Fin Q → ℕ,
      (∀ i, path i < Q) ∧
      (∀ r < Q, ∃ i : Fin Q, path i = r) ∧
      (∀ i : ℕ, ∀ hi : i + 1 < Q,
        ∃ s ∈ scaledSteps widths,
          (path ⟨i, by omega⟩ + s) % Q = path ⟨i + 1, hi⟩ ∨
          (path ⟨i + 1, hi⟩ + s) % Q = path ⟨i, by omega⟩) := by
  intro Q
  have hQ : 0 < Q := denomLcm_pos widths (fun w hw => (hvalid w hw).1)
  have hgcd1 : listGcd Q (scaledSteps widths) = 1 := listGcd_scaledSteps_eq_one widths hvalid
  have hlen : Q / listGcd Q (scaledSteps widths) = Q := by
    rw [hgcd1, Nat.div_one]
  rcases exists_subgroup_path Q hQ (scaledSteps widths) with ⟨path0, hprop0, hinj0, hstep0⟩
  let path : Fin Q → ℕ := fun i => path0 ⟨i.val, by rw [hlen]; exact i.isLt⟩
  refine ⟨path, fun i => (hprop0 ⟨i.val, by rw [hlen]; exact i.isLt⟩).1, ?_, ?_⟩
  · -- Bijectivity of `Fin Q → Fin Q` gives surjectivity onto `{0, ..., Q - 1}`.
    let f : Fin Q → Fin Q := fun i => ⟨path i, (hprop0 ⟨i.val, by rw [hlen]; exact i.isLt⟩).1⟩
    have hf : Function.Injective f := by
      intro i j h
      have h0 : (⟨i.val, by rw [hlen]; exact i.isLt⟩ : Fin (Q / listGcd Q (scaledSteps widths))) =
          ⟨j.val, by rw [hlen]; exact j.isLt⟩ := hinj0 (congrArg Fin.val h)
      exact Fin.ext (congrArg (fun z : Fin (Q / listGcd Q (scaledSteps widths)) => z.val) h0)
    have himg : Finset.univ.image f = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injective Finset.univ hf]
    intro r hr
    have hmem : (⟨r, hr⟩ : Fin Q) ∈ Finset.univ.image f := by
      rw [himg]
      exact Finset.mem_univ _
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact ⟨i, congrArg Fin.val hi⟩
  · intro i hi
    have hi' : i + 1 < Q / listGcd Q (scaledSteps widths) := by rw [hlen]; exact hi
    rcases hstep0 i hi' with ⟨s, hs, hdir⟩
    exact ⟨s, hs, hdir⟩

end CircleMultiWidth

end

end Papers.circle_search
