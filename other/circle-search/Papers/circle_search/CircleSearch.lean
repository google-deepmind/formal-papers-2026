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

public import Papers.circle_search.CircleSearch1

/-!
# CircleSearch

Part of the Lean 4 formalization of `other/circle-search` (Hexagon `2612.05288v1`).
-/

namespace Papers.circle_search

@[expose] public section

open Finset

namespace CircleSearch

/-! ## Explicit Two-Round Matching Protocols (Upper Bounds) -/

private lemma flip_at_most_once_diff {M : ℕ} (f : ℕ → Bool)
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

/-- Given a first-round batch that covers every vertex and leaves no gap larger than `G`
    (with `1 ≤ G ≤ a`, `G ≤ s + 1`, `2 * a ≤ N`), constructs an explicit separating
    two-round protocol `TwoRoundProtocol N a b s`. -/
def buildTwoRound {N a b s G : ℕ} (ha0 : 0 < a) (h2a : 2 * a ≤ N)
    (hG1 : 1 ≤ G) (hGa : G ≤ a) (hGs : G ≤ s + 1)
    (first : Fin b → Fin N) : TwoRoundProtocol N a b s :=
  let hN : 0 < N := by
    have _ : 0 < a := ha0
    have _ : 1 ≤ G := hG1
    have _ : G ≤ a := hGa
    omega
  let P1 : (Fin b → Bool) → ℕ → Bool := fun pat i =>
    if hi : i < b then pat ⟨i, hi⟩ else false
  let P2 : Fin N → (Fin b → Bool) → ℕ → Bool := fun u pat d =>
    decide (d < a) && decide (∀ i : Fin b, inArc N a (first i) (shiftV N hN u d) = pat i)
  { first := first
    secondLen := fun _ => G - 1
    secondLen_le := fun _ => by omega
    second := fun pat =>
      if h1 : ∃ i : Fin b, pat i = true then
        let h1' : ∃ i : ℕ, P1 pat i = true := by
          rcases h1 with ⟨i, hi⟩
          exact ⟨i.val, by simp [P1, i.isLt, hi]⟩
        let i₀_val := Nat.find h1'
        have hi₀_spec : P1 pat i₀_val = true := Nat.find_spec h1'
        have hi₀_lt : i₀_val < b := by
          by_contra hge
          simp [P1, hge] at hi₀_spec
        let u : Fin N := first ⟨i₀_val, hi₀_lt⟩
        if h2 : ∃ d : Fin a, ∀ i : Fin b, inArc N a (first i) (shiftV N hN u d.val) = pat i then
          let h2' : ∃ d : ℕ, P2 u pat d = true := by
            rcases h2 with ⟨d, hd⟩
            exact ⟨d.val, by simp [P2, d.isLt, hd]⟩
          let d₀ := Nat.find h2'
          let x₀ := shiftV N hN u d₀
          fun j => shiftV N hN x₀ (j.val + 1)
        else
          fun _ => ⟨0, hN⟩
      else
        fun _ => ⟨0, hN⟩ }

theorem buildTwoRound_injective {N a b s G : ℕ} (ha0 : 0 < a) (h2a : 2 * a ≤ N)
    (hG1 : 1 ≤ G) (hGa : G ≤ a) (hGs : G ≤ s + 1)
    (first : Fin b → Fin N)
    (hcov : ∀ x : Fin N, ∃ i : Fin b, inArc N a (first i) x = true)
    (hgap : ∀ x : Fin N, ∃ i : Fin b, ∃ d : ℕ, 1 ≤ d ∧ d ≤ G ∧
      ((shiftV N (by omega) x d).val = (first i).val ∨
       (shiftV N (by omega) x d).val = ((first i).val + a) % N)) :
    Function.Injective (buildTwoRound ha0 h2a hG1 hGa hGs first).transcript := by
  have hN : 0 < N := by omega
  have haN : a < N := by omega
  set P := buildTwoRound ha0 h2a hG1 hGa hGs first
  -- Core gap separation lemma inside any yes-interval of a first-round arc.
  have hdiff_lt_G : ∀ (u : Fin N) {d₁ d₂ : ℕ},
      d₁ ≤ d₂ → d₂ < a →
      P.firstAns (shiftV N hN u d₁) = P.firstAns (shiftV N hN u d₂) →
      d₂ - d₁ < G := by
    intro u d₁ d₂ hd12 hd2a hpat
    by_contra hge
    have hG_le : G ≤ d₂ - d₁ := by omega
    rcases hgap (shiftV N hN u d₁) with ⟨j, d, hd1, hdG, hend⟩
    rw [shiftV_add hN u d₁ d] at hend
    set k : ℕ := d₁ + d - 1
    have hk1 : k + 1 = d₁ + d := by omega
    have hstep : shiftV N hN (shiftV N hN u k) 1 = shiftV N hN u (k + 1) := shiftV_add hN u k 1
    have hflip : inArc N a (first j) (shiftV N hN u k) ≠
                 inArc N a (first j) (shiftV N hN u (k + 1)) := by
      rw [← hstep]
      exact (inArc_flip_iff ha0 haN (first j) (shiftV N hN u k)).mpr
        (by rw [hstep, hk1]; exact hend)
    have hne := flip_at_most_once_diff (M := a - 1)
      (fun t => inArc N a (first j) (shiftV N hN u t))
      (fun k₁ hk₁ k₂ hk₂ hf₁ hf₂ =>
        inArc_flip_at_most_once (L := a) ha0 haN (by omega) (by omega)
          (first j) u hk₁ hk₂ hf₁ hf₂)
      (a := d₁) (k := k) (b := d₂) (by omega) (by omega) (by omega) hflip
    have heq : inArc N a (first j) (shiftV N hN u d₁) =
               inArc N a (first j) (shiftV N hN u d₂) :=
      congrFun hpat j
    exact hne heq
  -- Main injectivity proof.
  intro x y htr
  have hpat_eq : P.firstAns x = P.firstAns y := congrArg Sigma.fst htr
  have hsec_eq_fn :
      (fun j : Fin (G - 1) => inArc N a (P.second (P.firstAns x) j) x) =
      (fun j : Fin (G - 1) => inArc N a (P.second (P.firstAns y) j) y) :=
    sigma_snd_eq htr
  set pat := P.firstAns x
  have hsec_eq : ∀ j : Fin (G - 1),
      inArc N a (P.second pat j) x = inArc N a (P.second pat j) y := by
    intro j
    have hj := congrFun hsec_eq_fn j
    
    rw [← hpat_eq] at hj
    exact hj
  -- Both branches of the `dite` in `buildTwoRound` evaluate to `true` for `pat = P.firstAns x`.
  have h1 : ∃ i : Fin b, pat i = true := hcov x
  let P1 : (Fin b → Bool) → ℕ → Bool := fun pat' i =>
    if hi : i < b then pat' ⟨i, hi⟩ else false
  let P2 : Fin N → (Fin b → Bool) → ℕ → Bool := fun u' pat' d =>
    decide (d < a) && decide (∀ i : Fin b, inArc N a (first i) (shiftV N hN u' d) = pat' i)
  have h1' : ∃ i : ℕ, P1 pat i = true := by
    rcases h1 with ⟨i, hi⟩
    exact ⟨i.val, by simp [P1, i.isLt, hi]⟩
  set i₀_val := Nat.find h1'
  have hi₀_spec : P1 pat i₀_val = true := Nat.find_spec h1'
  have hi₀_lt : i₀_val < b := by
    by_contra hge
    simp [P1, hge] at hi₀_spec
  let i₀ : Fin b := ⟨i₀_val, hi₀_lt⟩
  have hpat_i₀ : pat i₀ = true := by
    simpa [P1, hi₀_lt, i₀] using hi₀_spec
  let u : Fin N := first i₀
  have hux : inArc N a u x = true := hpat_i₀
  have huy : inArc N a u y = true := by
    have : P.firstAns y i₀ = pat i₀ := by rw [← hpat_eq]
    rw [← hpat_i₀]
    exact this
  set dx : ℕ := (x.val + N - u.val) % N
  set dy : ℕ := (y.val + N - u.val) % N
  have hdx_lt : dx < a := by
    simpa [inArc, dx] using hux
  have hdy_lt : dy < a := by
    simpa [inArc, dy] using huy
  have hshift_x : shiftV N hN u dx = x := shiftV_distMod hN u x
  have hshift_y : shiftV N hN u dy = y := shiftV_distMod hN u y
  have h2 : ∃ d : Fin a, ∀ i : Fin b, inArc N a (first i) (shiftV N hN u d.val) = pat i :=
    ⟨⟨dx, hdx_lt⟩, fun i => by rw [hshift_x]; rfl⟩
  have h2' : ∃ d : ℕ, P2 u pat d = true := by
    rcases h2 with ⟨d, hd⟩
    exact ⟨d.val, by simp [P2, d.isLt, hd]⟩
  set d₀ : ℕ := Nat.find h2'
  have hd₀_spec : P2 u pat d₀ = true := Nat.find_spec h2'
  have hd₀_pat : P.firstAns (shiftV N hN u d₀) = pat := by
    simp only [P2, Bool.and_eq_true, decide_eq_true_eq] at hd₀_spec
    funext i
    exact hd₀_spec.2 i
  have hd₀_le_dx : d₀ ≤ dx := by
    apply Nat.find_min' h2'
    simp only [P2, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hdx_lt, fun i => by rw [hshift_x]; rfl⟩
  have hd₀_le_dy : d₀ ≤ dy := by
    apply Nat.find_min' h2'
    simp only [P2, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hdy_lt, fun i => by rw [hshift_y]; exact (congrFun hpat_eq i).symm⟩
  have hdx_gap : dx - d₀ < G :=
    hdiff_lt_G u hd₀_le_dx hdx_lt (by rw [hd₀_pat, hshift_x])
  have hdy_gap : dy - d₀ < G :=
    hdiff_lt_G u hd₀_le_dy hdy_lt (by rw [hd₀_pat, hshift_y, hpat_eq])
  have hsec_eval : ∀ j : Fin (G - 1), P.second pat j = shiftV N hN u (d₀ + (j.val + 1)) := by
    intro j
    have hPsec : P.second pat j = shiftV N hN (shiftV N hN u d₀) (j.val + 1) := by
      dsimp only [P, buildTwoRound]
      rw [dite_eq_left h1, dite_eq_left h2]
    rw [hPsec, shiftV_add]
  -- Threshold separation on `{d₀, ..., d₀ + G - 1}`.
  have hsep_order : ∀ {z₁ z₂ : Fin N} {dz₁ dz₂ : ℕ},
      shiftV N hN u dz₁ = z₁ → shiftV N hN u dz₂ = z₂ →
      d₀ ≤ dz₁ → dz₁ < dz₂ → dz₂ - d₀ < G →
      (∀ j : Fin (G - 1), inArc N a (P.second pat j) z₁ = inArc N a (P.second pat j) z₂) →
      False := by
    intro z₁ z₂ dz₁ dz₂ hz₁ hz₂ hd01 h12 hgap2 hsame
    set j : Fin (G - 1) := ⟨dz₂ - d₀ - 1, by omega⟩
    have hq_eq : P.second pat j = z₂ := by
      rw [hsec_eval j, ← hz₂]
      congr 1
      change d₀ + (dz₂ - d₀ - 1 + 1) = dz₂
      omega
    have htrue : inArc N a z₂ z₂ = true := by
      unfold inArc
      simp [ha0]
    have hfalse : inArc N a z₂ z₁ = false := by
      unfold inArc
      have hdist : (z₁.val + N - z₂.val) % N = N - (dz₂ - dz₁) := by
        have hrec : (z₂.val + (z₁.val + N - z₂.val) % N) % N = z₁.val := by
          rw [Nat.add_mod_mod]
          have : z₂.val + (z₁.val + N - z₂.val) = z₁.val + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt z₁.isLt]
        have hrec2 : (z₂.val + (N - (dz₂ - dz₁))) % N = z₁.val := by
          rw [← hz₂, ← hz₁]
          change ((u.val + dz₂) % N + (N - (dz₂ - dz₁))) % N = (u.val + dz₁) % N
          rw [Nat.mod_add_mod]
          have heq : u.val + dz₂ + (N - (dz₂ - dz₁)) = (u.val + dz₁) + N := by omega
          rw [heq, Nat.add_mod_right]
        exact mod_add_cancel (Nat.mod_lt _ hN) (by omega) (hrec.trans hrec2.symm)
      rw [hdist]
      simp [show ¬ (N - (dz₂ - dz₁) < a) by omega]
    have hcontr := hsame j
    rw [hq_eq, htrue, hfalse] at hcontr
    cases hcontr
  by_contra hne
  have hne_d : dx ≠ dy := by
    intro hd
    apply hne
    rw [← hshift_x, ← hshift_y, hd]
  rcases lt_or_gt_of_ne hne_d with hlt | hgt
  · exact hsep_order hshift_x hshift_y hd₀_le_dx hlt hdy_gap hsec_eq
  · exact hsep_order hshift_y hshift_x hd₀_le_dy hgt hdx_gap (fun j => (hsec_eq j).symm)

/-! ## General Polygon First-Round Construction & Matching Upper Bounds -/

/-- Column offset `⌊c * L / k⌋` in the `q × L` row layout. -/
def polyCol (L k c : ℕ) : ℕ := c * L / k

lemma polyCol_lt {L k c : ℕ} (hL : 0 < L) (hc : c < k) : polyCol L k c < L := by
  unfold polyCol
  by_contra hge
  have hle : L ≤ c * L / k := by omega
  have hdiv := Nat.div_add_mod (c * L) k
  have h1 : k * L ≤ k * (c * L / k) := Nat.mul_le_mul_left k hle
  have h2 : c * L + L ≤ k * L := by
    calc
      c * L + L = (c + 1) * L := by ring
      _ ≤ k * L := Nat.mul_le_mul_right L hc
  omega

lemma polyCol_step {L k c : ℕ} (hk : 0 < k) :
    polyCol L k c ≤ polyCol L k (c + 1) ∧
    polyCol L k (c + 1) - polyCol L k c ≤ (L + k - 1) / k := by
  unfold polyCol
  set M := (L + k - 1) / k
  have hdiv1 := Nat.div_add_mod (c * L) k
  have hmod1 : (c * L) % k < k := Nat.mod_lt _ hk
  have hdiv2 := Nat.div_add_mod ((c + 1) * L) k
  have hmod2 : ((c + 1) * L) % k < k := Nat.mod_lt _ hk
  have hdivM := Nat.div_add_mod (L + k - 1) k
  have hmodM : (L + k - 1) % k < k := Nat.mod_lt _ hk
  have hMk : L ≤ k * M := by
    dsimp only [M]
    omega
  have hadd : (c + 1) * L = c * L + L := by ring
  have hle : c * L / k ≤ (c + 1) * L / k := by
    by_contra hgt
    have h1 : (c + 1) * L / k + 1 ≤ c * L / k := by omega
    have h2 : k * ((c + 1) * L / k) + k ≤ k * (c * L / k) := by
      calc
        k * ((c + 1) * L / k) + k = k * ((c + 1) * L / k + 1) := by ring
        _ ≤ k * (c * L / k) := Nat.mul_le_mul_left k h1
    omega
  have hstep : (c + 1) * L / k ≤ c * L / k + M := by
    by_contra hgt
    have h1 : c * L / k + M + 1 ≤ (c + 1) * L / k := by omega
    have h2 : k * (c * L / k) + k * M + k ≤ k * ((c + 1) * L / k) := by
      calc
        k * (c * L / k) + k * M + k = k * (c * L / k + M + 1) := by ring
        _ ≤ k * ((c + 1) * L / k) := Nat.mul_le_mul_left k h1
    omega
  exact ⟨hle, (show ∀ a b d : ℕ, a ≤ b + d → a - b ≤ d by intros; omega) _ _ _ hstep⟩

lemma polyCol_wrap {L k : ℕ} (hk : 0 < k) :
    L - polyCol L k (k - 1) ≤ (L + k - 1) / k := by
  unfold polyCol
  set M := (L + k - 1) / k
  have hdiv := Nat.div_add_mod ((k - 1) * L) k
  have hmod : ((k - 1) * L) % k < k := Nat.mod_lt _ hk
  have hdivM := Nat.div_add_mod (L + k - 1) k
  have hmodM : (L + k - 1) % k < k := Nat.mod_lt _ hk
  have hMk : L ≤ k * M := by
    dsimp only [M]
    omega
  have hmul : (k - 1) * L + L = k * L := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have hle : L ≤ (k - 1) * L / k + M := by
    by_contra hgt
    have h1 : (k - 1) * L / k + M + 1 ≤ L := by omega
    have h2 : k * ((k - 1) * L / k) + k * M + k ≤ k * L := by
      calc
        k * ((k - 1) * L / k) + k * M + k = k * ((k - 1) * L / k + M + 1) := by ring
        _ ≤ k * L := Nat.mul_le_mul_left k h1
    omega
  exact (show ∀ a b c : ℕ, a ≤ b + c → a - b ≤ c by intros; omega) _ _ _ hle

/-- First-round query starts for the `q`-row polygon construction with `k` columns and
    `m = ⌈q/2⌉` arcs per column, in rows `((2 * i + (c % 2)) * p) % q`. -/
def polygonFirst (p q L k : ℕ) (hq : 0 < q) (hL : 0 < L) (hk : 0 < k) :
    Fin (((q + 1) / 2) * k) → Fin (q * L) :=
  fun idx =>
    let m := (q + 1) / 2
    let c := idx.val / m
    let i := idx.val % m
    have hc : c < k := by
      have _ : 0 < k := hk
      by_contra hge
      have hle : k ≤ idx.val / m := by dsimp only [c] at hge; omega
      have hcontr : m * k ≤ idx.val := by
        calc
          m * k ≤ m * (idx.val / m) := Nat.mul_le_mul_left m hle
          _ ≤ m * (idx.val / m) + idx.val % m := Nat.le_add_right _ _
          _ = idx.val := Nat.div_add_mod idx.val m
      exact Nat.not_le_of_lt idx.isLt hcontr
    let r := ((2 * i + c % 2) * p) % q
    have hr : r < q := Nat.mod_lt _ hq
    have hcol : polyCol L k c < L := polyCol_lt hL hc
    ⟨r * L + polyCol L k c, by
      have h1 : r + 1 ≤ q := hr
      nlinarith⟩

private lemma polygonFirst_at {p q L k : ℕ} (hq : 0 < q) (hL : 0 < L) (hk : 0 < k)
    {c i : ℕ} (hc : c < k) (hi : i < (q + 1) / 2) :
    ∃ idx : Fin (((q + 1) / 2) * k),
      (polygonFirst p q L k hq hL hk idx).val =
        (((2 * i + c % 2) * p) % q) * L + polyCol L k c := by
  set m := (q + 1) / 2
  have hm : 0 < m := by omega
  have hidx_lt : c * m + i < m * k := by
    have : c + 1 ≤ k := hc
    nlinarith
  refine ⟨⟨c * m + i, hidx_lt⟩, ?_⟩
  have hdiv_eq : (c * m + i) / m = c := by
    have hdiv := Nat.div_add_mod (c * m + i) m
    have hmod : (c * m + i) % m < m := Nat.mod_lt _ hm
    have hmc : m * c = c * m := Nat.mul_comm m c
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : m * ((c * m + i) / m) + m ≤ m * c := by
        calc
          m * ((c * m + i) / m) + m = m * ((c * m + i) / m + 1) := by ring
          _ ≤ m * c := Nat.mul_le_mul_left m hlt
      omega
    · have hcontr : c * m + m ≤ c * m + i := by
        calc
          c * m + m = m * (c + 1) := by ring
          _ ≤ m * ((c * m + i) / m) := Nat.mul_le_mul_left m hgt
          _ ≤ m * ((c * m + i) / m) + (c * m + i) % m := Nat.le_add_right _ _
          _ = c * m + i := hdiv
      omega
  have hmod_eq : (c * m + i) % m = i := by
    have hdiv := Nat.div_add_mod (c * m + i) m
    rw [hdiv_eq] at hdiv
    nlinarith
  dsimp only [polygonFirst]
  rw [hdiv_eq, hmod_eq]

private lemma polygonFirst_end_eq {p q L : ℕ} (hq : 0 < q) (_hL : 0 < L)
    {t col : ℕ} (hcol : col < L) :
    ((((t * p) % q) * L + col) + p * L) % (q * L) =
      (((t + 1) * p) % q) * L + col := by
  set r := (t * p) % q
  have hdiv := Nat.div_add_mod (r + p) q
  have hR : (r + p) % q = ((t + 1) * p) % q := by
    calc
      (r + p) % q = ((t * p) % q + p) % q := rfl
      _ = (t * p + p) % q := Nat.mod_add_mod _ _ _
      _ = ((t + 1) * p) % q := by congr 1; ring
  have hR_lt : ((t + 1) * p) % q < q := Nat.mod_lt _ hq
  have hlt : (((t + 1) * p) % q) * L + col < q * L := by
    have : ((t + 1) * p) % q + 1 ≤ q := hR_lt
    nlinarith
  have heq : (r * L + col) + p * L =
      ((((t + 1) * p) % q) * L + col) + ((r + p) / q) * (q * L) := by
    rw [← hR]
    calc
      (r * L + col) + p * L = (r + p) * L + col := by ring
      _ = (q * ((r + p) / q) + (r + p) % q) * L + col := by rw [hdiv]
      _ = (((r + p) % q) * L + col) + ((r + p) / q) * (q * L) := by ring
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem polygonFirst_all_endpoints {p q L k : ℕ}
    (hq : 0 < q) (hL : 0 < L) (hk : 0 < k) (hcop : Nat.Coprime p q)
    {c r : ℕ} (hc : c < k) (hr : r < q) :
    ∃ idx : Fin (((q + 1) / 2) * k),
      (polygonFirst p q L k hq hL hk idx).val = r * L + polyCol L k c ∨
      ((polygonFirst p q L k hq hL hk idx).val + p * L) % (q * L) = r * L + polyCol L k c := by
  rcases coprime_mul_surj hq hcop r hr with ⟨t, ht, htp⟩
  set m := (q + 1) / 2
  have hcol : polyCol L k c < L := polyCol_lt hL hc
  by_cases hcpar : c % 2 = 0
  · by_cases htpar : t % 2 = 0
    · rcases polygonFirst_at hq hL hk hc (i := t / 2) (by omega) with ⟨idx, hidx⟩
      refine ⟨idx, Or.inl ?_⟩
      rw [hidx, hcpar]
      have : 2 * (t / 2) + 0 = t := by omega
      rw [this, htp]
    · rcases polygonFirst_at hq hL hk hc (i := (t - 1) / 2) (by omega) with ⟨idx, hidx⟩
      refine ⟨idx, Or.inr ?_⟩
      rw [hidx, hcpar, polygonFirst_end_eq hq hL hcol]
      have : 2 * ((t - 1) / 2) + 0 + 1 = t := by omega
      rw [this, htp]
  · have hcpar1 : c % 2 = 1 := by omega
    by_cases htpar : t % 2 = 1
    · rcases polygonFirst_at hq hL hk hc (i := (t - 1) / 2) (by omega) with ⟨idx, hidx⟩
      refine ⟨idx, Or.inl ?_⟩
      rw [hidx, hcpar1]
      have : 2 * ((t - 1) / 2) + 1 = t := by omega
      rw [this, htp]
    · by_cases ht0 : 0 < t
      · rcases polygonFirst_at hq hL hk hc (i := (t - 2) / 2) (by omega) with ⟨idx, hidx⟩
        refine ⟨idx, Or.inr ?_⟩
        rw [hidx, hcpar1, polygonFirst_end_eq hq hL hcol]
        have : 2 * ((t - 2) / 2) + 1 + 1 = t := by omega
        rw [this, htp]
      · have htz : t = 0 := by omega
        have hr0 : r = 0 := by simpa [htz] using htp.symm
        by_cases hqpar : q % 2 = 0
        · rcases polygonFirst_at hq hL hk hc (i := m - 1) (by omega) with ⟨idx, hidx⟩
          refine ⟨idx, Or.inr ?_⟩
          rw [hidx, hcpar1, polygonFirst_end_eq hq hL hcol, hr0]
          have h2m : 2 * (m - 1) + 1 + 1 = q := by omega
          rw [h2m]
          have hqp : (q * p) % q = 0 := by
            rw [Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
          rw [hqp]
        · rcases polygonFirst_at hq hL hk hc (i := m - 1) (by omega) with ⟨idx, hidx⟩
          refine ⟨idx, Or.inl ?_⟩
          rw [hidx, hcpar1, hr0]
          have h2m : 2 * (m - 1) + 1 = q := by omega
          rw [h2m]
          have hqp : (q * p) % q = 0 := by
            rw [Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
          rw [hqp]

theorem polygonFirst_two_cols_start {p q L k : ℕ}
    (hq : 0 < q) (hL : 0 < L) (hk : 0 < k) (hcop : Nat.Coprime p q)
    {c r : ℕ} (hc1 : c + 1 < k) (hr : r < q) :
    ∃ c' : ℕ, (c' = c ∨ c' = c + 1) ∧
      ∃ idx : Fin (((q + 1) / 2) * k),
        (polygonFirst p q L k hq hL hk idx).val = r * L + polyCol L k c' := by
  rcases coprime_mul_surj hq hcop r hr with ⟨t, ht, htp⟩
  by_cases htpar : t % 2 = 0
  · by_cases hcpar : c % 2 = 0
    · rcases polygonFirst_at hq hL hk (by omega : c < k) (i := t / 2) (by omega) with ⟨idx, hidx⟩
      refine ⟨c, Or.inl rfl, idx, ?_⟩
      rw [hidx, hcpar]
      have : 2 * (t / 2) + 0 = t := by omega
      rw [this, htp]
    · have hc1par : (c + 1) % 2 = 0 := by omega
      rcases polygonFirst_at hq hL hk hc1 (i := t / 2) (by omega) with ⟨idx, hidx⟩
      refine ⟨c + 1, Or.inr rfl, idx, ?_⟩
      rw [hidx, hc1par]
      have : 2 * (t / 2) + 0 = t := by omega
      rw [this, htp]
  · by_cases hcpar : c % 2 = 1
    · rcases polygonFirst_at hq hL hk (by omega : c < k) (i :=
      (t - 1) / 2) (by omega) with ⟨idx, hidx⟩
      refine ⟨c, Or.inl rfl, idx, ?_⟩
      rw [hidx, hcpar]
      have : 2 * ((t - 1) / 2) + 1 = t := by omega
      rw [this, htp]
    · have hc1par : (c + 1) % 2 = 1 := by omega
      rcases polygonFirst_at hq hL hk hc1 (i := (t - 1) / 2) (by omega) with ⟨idx, hidx⟩
      refine ⟨c + 1, Or.inr rfl, idx, ?_⟩
      rw [hidx, hc1par]
      have : 2 * ((t - 1) / 2) + 1 = t := by omega
      rw [this, htp]

theorem polygonFirst_gap {p q L k : ℕ}
    (hq : 0 < q) (hL : 0 < L) (hk : 0 < k) (hcop : Nat.Coprime p q)
    (x : Fin (q * L)) :
    ∃ idx : Fin (((q + 1) / 2) * k), ∃ d : ℕ, 1 ≤ d ∧ d ≤ (L + k - 1) / k ∧
      ((shiftV (q * L) (Nat.mul_pos hq hL) x d).val = (polygonFirst p q L k hq hL hk idx).val ∨
       (shiftV (q * L) (Nat.mul_pos hq hL) x d).val =
         ((polygonFirst p q L k hq hL hk idx).val + p * L) % (q * L)) := by
  have hN : 0 < q * L := Nat.mul_pos hq hL
  set r := x.val / L
  set y := x.val % L
  have hy : y < L := Nat.mod_lt _ hL
  have hxy : r * L + y = x.val := by
    dsimp only [r, y]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod x.val L
  have hr : r < q := by
    by_contra hge
    have : q ≤ r := by omega
    have hxlt : x.val < q * L := x.isLt
    nlinarith
  by_cases hex : ∃ c : Fin k, y < polyCol L k c.val
  · have hex' : ∃ c : ℕ, decide (c < k ∧ y < polyCol L k c) = true := by
      rcases hex with ⟨c, hc⟩
      exact ⟨c.val, by simp [c.isLt, hc]⟩
    set c := Nat.find hex'
    have hc_spec : decide (c < k ∧ y < polyCol L k c) = true := Nat.find_spec hex'
    simp only [decide_eq_true_eq] at hc_spec
    have hc_pos : 0 < c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      have hcol0 : polyCol L k 0 = 0 := by simp [polyCol]
      rw [hc0, hcol0] at hc_spec
      omega
    have hprev_le : polyCol L k (c - 1) ≤ y := by
      by_contra hgt
      have hmin := Nat.find_min hex' (show c - 1 < c by omega)
      simp only [decide_eq_true_eq, not_and] at hmin
      exact hmin (by omega) (by omega)
    have hstep := polyCol_step (L := L) (k := k) (c := c - 1) hk
    have hcs : c - 1 + 1 = c := by omega
    rw [hcs] at hstep
    set d := polyCol L k c - y
    have hd1 : 1 ≤ d := by omega
    have hdM : d ≤ (L + k - 1) / k := by omega
    rcases polygonFirst_all_endpoints hq hL hk hcop hc_spec.1 hr with ⟨idx, hidx⟩
    refine ⟨idx, d, hd1, hdM, ?_⟩
    have hcol_lt : polyCol L k c < L := polyCol_lt hL hc_spec.1
    have hshift : (shiftV (q * L) hN x d).val = r * L + polyCol L k c := by
      change (x.val + d) % (q * L) = r * L + polyCol L k c
      have heq : x.val + d = r * L + polyCol L k c := by omega
      rw [heq, Nat.mod_eq_of_lt]
      have : r + 1 ≤ q := hr
      nlinarith
    rw [hshift]
    rcases hidx with h0 | h1
    · exact Or.inl h0.symm
    · exact Or.inr h1.symm
  · have hy_ge : polyCol L k (k - 1) ≤ y := by
      by_contra hgt
      exact hex ⟨⟨k - 1, by omega⟩, show y < polyCol L k (k - 1) by omega⟩
    have hwrap := polyCol_wrap (L := L) (k := k) hk
    set d := L - y
    have hd1 : 1 ≤ d := by omega
    have hdM : d ≤ (L + k - 1) / k := by omega
    set r' := (r + 1) % q
    have hr' : r' < q := Nat.mod_lt _ hq
    rcases polygonFirst_all_endpoints hq hL hk hcop (c := 0) hk hr' with ⟨idx, hidx⟩
    refine ⟨idx, d, hd1, hdM, ?_⟩
    have hcol0 : polyCol L k 0 = 0 := by simp [polyCol]
    have hshift : (shiftV (q * L) hN x d).val = r' * L + polyCol L k 0 := by
      change (x.val + d) % (q * L) = r' * L + polyCol L k 0
      rw [hcol0, Nat.add_zero]
      have heq : x.val + d = (r + 1) * L := by
        calc
          x.val + d = r * L + y + (L - y) := by rw [← hxy]
          _ = r * L + L := by omega
          _ = (r + 1) * L := by ring
      rw [heq]
      by_cases hr1 : r + 1 < q
      · have hr'eq : r' = r + 1 := Nat.mod_eq_of_lt hr1
        rw [hr'eq, Nat.mod_eq_of_lt]
        have : r + 1 < q := hr1
        nlinarith
      · have hr1q : r + 1 = q := by omega
        have hr'eq : r' = 0 := by simp [r', hr1q]
        rw [hr1q, hr'eq, Nat.zero_mul, Nat.mod_self]
    rw [hshift]
    rcases hidx with h0 | h1
    · exact Or.inl h0.symm
    · exact Or.inr h1.symm

theorem polygonFirst_cover {p q L k : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hL : 0 < L) (hk : 3 ≤ k) (hcop : Nat.Coprime p q)
    (h3M : 3 * ((L + k - 1) / k) ≤ p * L)
    (x : Fin (q * L)) :
    ∃ idx : Fin (((q + 1) / 2) * k),
      inArc (q * L) (p * L) (polygonFirst p q L k hq hL (by omega) idx) x = true := by
  have hk0 : 0 < k := by omega
  have hN : 0 < q * L := Nat.mul_pos hq hL
  set M := (L + k - 1) / k
  set r := x.val / L
  set y := x.val % L
  have hy : y < L := Nat.mod_lt _ hL
  have hxy : r * L + y = x.val := by
    dsimp only [r, y]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod x.val L
  have hr : r < q := by
    by_contra hge
    have : q ≤ r := by omega
    have hxlt : x.val < q * L := x.isLt
    nlinarith
  have hcol0 : polyCol L k 0 = 0 := by simp [polyCol]
  by_cases hy1 : polyCol L k 1 ≤ y
  · -- Find `c` with `1 ≤ c < k`, `polyCol L k c ≤ y`, and `y - polyCol L k (c - 1) < 2 * M`.
    have hfind : ∃ c : ℕ, 1 ≤ c ∧ c < k ∧ polyCol L k c ≤ y ∧
        y - polyCol L k (c - 1) < 2 * M := by
      by_cases hlast : polyCol L k (k - 1) ≤ y
      · refine ⟨k - 1, by omega, by omega, hlast, ?_⟩
        have hstep := polyCol_step (L := L) (k := k) (c := k - 2) hk0
        have hcs : k - 2 + 1 = k - 1 := by omega
        rw [hcs] at hstep
        have hwrap := polyCol_wrap (L := L) (k := k) hk0
        have hkm : k - 1 - 1 = k - 2 := by omega
        rw [hkm]
        omega
      · have hex : ∃ c : ℕ, decide (c < k ∧ y < polyCol L k c) = true :=
          ⟨k - 1, by simp [show k - 1 < k by omega, show y < polyCol L k (k - 1) by omega]⟩
        set c_next := Nat.find hex
        have hcn_spec : decide (c_next < k ∧ y < polyCol L k c_next) = true := Nat.find_spec hex
        simp only [decide_eq_true_eq] at hcn_spec
        have hcn_ge2 : 2 ≤ c_next := by
          by_contra hlt2
          have : c_next = 0 ∨ c_next = 1 := by omega
          rcases this with h0 | h1
          · rw [h0, hcol0] at hcn_spec; omega
          · rw [h1] at hcn_spec; omega
        have hc_le : polyCol L k (c_next - 1) ≤ y := by
          by_contra hgt
          have hmin := Nat.find_min hex (show c_next - 1 < c_next by omega)
          simp only [decide_eq_true_eq, not_and] at hmin
          exact hmin (by omega) (by omega)
        have hstep1 := polyCol_step (L := L) (k := k) (c := c_next - 2) hk0
        have hstep2 := polyCol_step (L := L) (k := k) (c := c_next - 1) hk0
        have hcs1 : c_next - 2 + 1 = c_next - 1 := by omega
        have hcs2 : c_next - 1 + 1 = c_next := by omega
        rw [hcs1] at hstep1
        rw [hcs2] at hstep2
        refine ⟨c_next - 1, by omega, by omega, hc_le, ?_⟩
        have hkm : c_next - 1 - 1 = c_next - 2 := by omega
        rw [hkm]
        omega
    rcases hfind with ⟨c, hc1, hck, hcy, hdist⟩
    rcases polygonFirst_two_cols_start hq hL hk0 hcop (c := c - 1) (by omega) hr with
      ⟨c', hc'eq, idx, hidx⟩
    have hc'le : polyCol L k (c - 1) ≤ polyCol L k c' ∧ polyCol L k c' ≤ y := by
      have hstep := polyCol_step (L := L) (k := k) (c := c - 1) hk0
      have hcs : c - 1 + 1 = c := by omega
      rw [hcs] at hstep
      rcases hc'eq with rfl | rfl
      · exact ⟨le_refl _, le_trans hstep.1 hcy⟩
      · rw [hcs]; exact ⟨hstep.1, hcy⟩
    refine ⟨idx, ?_⟩
    unfold inArc
    rw [hidx]
    have hux_le : r * L + polyCol L k c' ≤ x.val := by omega
    have hdiff_lt : x.val - (r * L + polyCol L k c') < p * L := by omega
    have hmod : (x.val + q * L - (r * L + polyCol L k c')) % (q * L) =
        x.val - (r * L + polyCol L k c') := by
      have heq : x.val + q * L - (r * L + polyCol L k c') =
          (x.val - (r * L + polyCol L k c')) + q * L := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt]
      have hxlt : x.val < q * L := x.isLt
      omega
    simp [hmod, hdiff_lt]
  · -- `y < polyCol L k 1 ≤ M`; cover from the previous row's last two columns `k - 2, k - 1`.
    have hstep0 := polyCol_step (L := L) (k := k) (c := 0) hk0
    have hyM : y < M := by
      rw [Nat.zero_add, hcol0, Nat.sub_zero] at hstep0
      exact lt_of_lt_of_le (by omega) hstep0.2
    set r_prev := (r + q - 1) % q
    have hr_prev : r_prev < q := Nat.mod_lt _ hq
    rcases polygonFirst_two_cols_start hq hL hk0 hcop (c := k - 2) (by omega) hr_prev with
      ⟨c', hc'eq, idx, hidx⟩
    have hstep_last := polyCol_step (L := L) (k := k) (c := k - 2) hk0
    have hcs : k - 2 + 1 = k - 1 := by omega
    rw [hcs] at hstep_last
    have hwrap := polyCol_wrap (L := L) (k := k) hk0
    have hc'lt : c' < k := by
      rcases hc'eq with rfl | rfl <;> omega
    have hcol_lt : polyCol L k c' < L := polyCol_lt hL hc'lt
    have hL_sub : L - polyCol L k c' ≤ 2 * M := by
      rcases hc'eq with rfl | rfl
      · omega
      · rw [hcs]; omega
    set dist := L - polyCol L k c' + y
    have hdist_lt : dist < p * L := by omega
    by_cases hq1 : q = 1
    · refine ⟨idx, ?_⟩
      unfold inArc
      rw [decide_eq_true_eq]
      have hltN : (x.val + q * L - (polygonFirst p q L k hq hL hk0 idx).val) % (q * L) < q * L :=
        Nat.mod_lt _ hN
      have hqLpL : q * L ≤ p * L := by
        rw [hq1]
        exact Nat.mul_le_mul_right L hp
      exact lt_of_lt_of_le hltN hqLpL
    · have h2L : 2 * L ≤ q * L := Nat.mul_le_mul_right L (by omega : 2 ≤ q)
      have hdist_ltN : dist < q * L := by
        dsimp only [dist]
        omega
      refine ⟨idx, ?_⟩
      unfold inArc
      rw [hidx]
      have hmod : (x.val + q * L - (r_prev * L + polyCol L k c')) % (q * L) = dist := by
        by_cases hr0 : r = 0
        · have hrp : r_prev = q - 1 := by
            simp only [r_prev, hr0, Nat.zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          have hqL : (q - 1) * L + L = q * L := by
            rw [← Nat.succ_mul]
            congr 1
            omega
          have heq : x.val + q * L - (r_prev * L + polyCol L k c') = dist := by
            rw [hrp, ← hxy, hr0, Nat.zero_mul, Nat.zero_add]
            dsimp only [dist]
            omega
          rw [heq, Nat.mod_eq_of_lt hdist_ltN]
        · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
          have hrp : r_prev = r - 1 := by
            have hsub : r + q - 1 = (r - 1) + q :=
              (show ∀ a b : ℕ, 1 ≤ a → a + b - 1 = (a - 1) + b by intros; omega) r q hr_pos
            simp only [r_prev, hsub, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt
              ((show ∀ a b : ℕ, 1 ≤ a → a < b → a - 1 < b by intros; omega) r q hr_pos hr)
          have hrL : (r - 1) * L + L = r * L := by
            rw [← Nat.succ_mul]
            congr 1
            exact Nat.sub_add_cancel hr_pos
          have heq : x.val + q * L - (r_prev * L + polyCol L k c') = dist + q * L := by
            rw [hrp, ← hxy, ← hrL]
            dsimp only [dist]
            exact (show ∀ a b c d e : ℕ, c < b → a + b + d + e - (a + c) = b - c + d + e by
              intros; omega) ((r - 1) * L) L (polyCol L k c') y (q * L) hcol_lt
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hdist_ltN]
      simp [hmod, hdist_lt]

/-- General two-round polygon upper bound: for `0 < p`, `2 * p ≤ q`, `gcd(p, q) = 1`,
    `0 < L`, `k ≥ 3`, and `3 * ⌈L / k⌉ ≤ p * L`, there is an explicit separating
    two-round protocol with `b = ⌈q / 2⌉ * k` first queries and `s = ⌈L / k⌉ - 1`
    second queries. -/
theorem polygon_two_round_upper {p q L k : ℕ}
    (hp : 0 < p) (h2p : 2 * p ≤ q) (hL : 0 < L) (hk : 3 ≤ k) (hcop : Nat.Coprime p q)
    (h3M : 3 * ((L + k - 1) / k) ≤ p * L) :
    ∃ P : TwoRoundProtocol (q * L) (p * L) (((q + 1) / 2) * k) ((L + k - 1) / k - 1),
      Function.Injective P.transcript := by
  have hq : 0 < q := by omega
  have ha0 : 0 < p * L := Nat.mul_pos hp hL
  have h2a : 2 * (p * L) ≤ q * L := by
    calc
      2 * (p * L) = 2 * p * L := by ring
      _ ≤ q * L := Nat.mul_le_mul_right L h2p
  set M := (L + k - 1) / k
  have hM1 : 1 ≤ M := by
    by_contra h0
    have hM0 : M = 0 := (show ∀ x : ℕ, ¬ 1 ≤ x → x = 0 by intros; omega) M h0
    have hdiv := Nat.div_add_mod (L + k - 1) k
    have hmod : (L + k - 1) % k < k := Nat.mod_lt _ (by omega)
    dsimp only [M] at hM0
    rw [hM0, Nat.mul_zero, Nat.zero_add] at hdiv
    omega
  have hMa : M ≤ p * L := (show ∀ a b : ℕ, 3 * a ≤ b → a ≤ b by intros; omega) M (p * L) h3M
  have hMs : M ≤ (M - 1) + 1 := by
    rw [Nat.sub_add_cancel hM1]
    
  let first := polygonFirst p q L k hq hL (by omega)
  refine ⟨buildTwoRound ha0 h2a hM1 hMa hMs first, ?_⟩
  exact buildTwoRound_injective ha0 h2a hM1 hMa hMs first
    (polygonFirst_cover hp hq hL hk hcop h3M)
    (polygonFirst_gap hq hL (by omega) hcop)

/-- Matching exact upper bound at `N = q * k * H`, `H = ((q + 1) / 2) * k`, `k ≥ 3`:
    cost `H + (H - 1) = 2 * H - 1`. -/
theorem two_round_exact_polygon_ub {p q k : ℕ}
    (hp : 0 < p) (h2p : 2 * p ≤ q) (hk : 3 ≤ k) (hcop : Nat.Coprime p q) :
    ∃ P : TwoRoundProtocol (q * k * ((q + 1) / 2 * k)) (p * k * ((q + 1) / 2 * k))
            ((q + 1) / 2 * k) ((q + 1) / 2 * k - 1),
      Function.Injective P.transcript := by
  set H := (q + 1) / 2 * k
  set L := k * H
  have hq : 0 < q := by omega
  have hH : 0 < H := Nat.mul_pos (by omega) (by omega)
  have hL : 0 < L := Nat.mul_pos (by omega) hH
  have hM : (L + k - 1) / k = H := by
    have hdiv := Nat.div_add_mod (L + k - 1) k
    have hmod : (L + k - 1) % k < k := Nat.mod_lt _ (by omega)
    have hLk : L + k - 1 = k * H + (k - 1) := by dsimp only [L]; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcontr : k * H + (k - 1) < k * H := by
        calc
          k * H + (k - 1) = L + k - 1 := hLk.symm
          _ = k * ((L + k - 1) / k) + (L + k - 1) % k := hdiv.symm
          _ < k * ((L + k - 1) / k) + k := by omega
          _ = k * ((L + k - 1) / k + 1) := by ring
          _ ≤ k * H := Nat.mul_le_mul_left k hlt
      omega
    · have hcontr : k * H + k ≤ k * H + (k - 1) := by
        calc
          k * H + k = k * (H + 1) := by ring
          _ ≤ k * ((L + k - 1) / k) := Nat.mul_le_mul_left k hgt
          _ ≤ k * ((L + k - 1) / k) + (L + k - 1) % k := Nat.le_add_right _ _
          _ = L + k - 1 := hdiv
          _ = k * H + (k - 1) := hLk
      omega
  have h3M : 3 * ((L + k - 1) / k) ≤ p * L := by
    rw [hM]
    calc
      3 * H ≤ k * H := Nat.mul_le_mul_right H hk
      _ ≤ p * (k * H) := Nat.le_mul_of_pos_left (k * H) hp
      _ = p * L := rfl
  have hup := polygon_two_round_upper hp h2p hL hk hcop h3M
  have hN_eq : q * L = q * k * H := by dsimp only [L]; ring
  have ha_eq : p * L = p * k * H := by dsimp only [L]; ring
  rw [hN_eq, ha_eq, hM] at hup
  exact hup

/-! ## Explicit Matching Protocols for the 216-gon (Widths 54 and 72) -/

/-- Explicit matching protocol for `N = 216, a = 54`: `b = 10` first queries and `s = 10`
    adaptive second queries (total cost `20`). -/
theorem upper_bound_216_54 :
    ∃ P : TwoRoundProtocol 216 54 10 10, Function.Injective P.transcript := by
  have h := polygon_two_round_upper (p := 1) (q := 4) (L := 54) (k := 5)
    (by omega) (by omega) (by omega) (by omega) (by decide) (by omega)
  exact h

/-- Explicit matching protocol for `N = 216, a = 72`: `b = 12` first queries (matching Figure 1:
    starts at `0, 144, 84, 12, 24, 168, 108, 36, 48, 192, 132, 60`) and `s = 11` adaptive
    second queries (total cost `23`). -/
theorem upper_bound_216_72 :
    ∃ P : TwoRoundProtocol 216 72 12 11, Function.Injective P.transcript := by
  have h := polygon_two_round_upper (p := 1) (q := 3) (L := 72) (k := 6)
    (by omega) (by omega) (by omega) (by omega) (by decide) (by omega)
  exact h

/-- Exact two-round optimal cost for the 216-gon with width 54 is `20`. -/
theorem exact_cost_216_54 :
    (∀ b s (P : TwoRoundProtocol 216 54 b s), Function.Injective P.transcript → 20 ≤ b + s) ∧
    (∃ P : TwoRoundProtocol 216 54 10 10, Function.Injective P.transcript) :=
  ⟨fun _ _ P hP => lower_bound_216_54 P hP, upper_bound_216_54⟩

/-- Exact two-round optimal cost for the 216-gon with width 72 is `23`. -/
theorem exact_cost_216_72 :
    (∀ b s (P : TwoRoundProtocol 216 72 b s), Function.Injective P.transcript → 23 ≤ b + s) ∧
    (∃ P : TwoRoundProtocol 216 72 12 11, Function.Injective P.transcript) :=
  ⟨fun _ _ P hP => lower_bound_216_72 P hP, upper_bound_216_72⟩

end CircleSearch


end

end Papers.circle_search
