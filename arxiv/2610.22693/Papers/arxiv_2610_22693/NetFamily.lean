/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.NetworkCalculus

/-!
# Network bookkeeping for Theorem 3.1 (arXiv:2610.22693v1)

`IsNet N L a φ` records `φ ∈ 𝓕(aN, aL, aN)`. Composition, parallelization and affine
combination of two networks change the factor `a` by an amount depending only on the factors and
the dimensions. Stacking `n` coordinatewise copies of a scalar network, and summing `n` scalar
networks, cost a factor linear in `n` (the networks are placed side by side, followed by one
linear output layer for the sum).

`PolyBd F` says that `F D ≤ c D^k` for all `D ≥ 1`; it is closed under sums and products and
is used to track the polynomial dependence of the constants of Theorem 3.1 on the dimension.
-/

public section

noncomputable section

open ReluNetwork

namespace Papers.arxiv_2610_22693

/-! ### Network calculus helpers -/

/-- The parameters of the linear map `z ↦ A z` as a depth-`0` network. -/
def linP {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) : Params 0 ![d, m] where
  weights j := castMatrix
    (show m = ![d, m] j.succ from by obtain rfl : j = 0 := Fin.eq_zero j; rfl)
    (show d = ![d, m] j.castSucc from by obtain rfl : j = 0 := Fin.eq_zero j; rfl) A
  shifts j := j.elim0

/-- Evaluation of `linP`. -/
theorem eval_linP {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (z : Fin d → ℝ) :
    eval (linP A) z = A.mulVec z := by
  let z' : Fin (![d, m] 0) → ℝ := z
  have hz : eval (linP A) z' = ((linP A).weights 0).mulVec z' := eval_zero (linP A) z'
  exact hz

/-- Affine maps with bounded coefficients are depth-`0` networks. -/
theorem affine_mem {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) {B : ℝ}
    (hA : ∀ i k, |A i k| ≤ B) (hb : ∀ i, |b i| ≤ B) :
    (fun x ↦ A.mulVec x + b) ∈ fnnClass d m 0 0 B := by
  refine ⟨![d, m], rfl, rfl, linP A, b, ?_, ⟨?_, fun j ↦ j.elim0⟩, hb, ?_⟩
  · intro i hi hi'
    fin_cases i <;> simp_all
  · intro j i k
    obtain rfl : j = 0 := Fin.eq_zero j
    exact hA _ _
  · funext x
    simp [eval_linP]

/-- `IsNet N L a φ`: `φ` is a network of width `a N`, depth `a L`, magnitude `a N`. -/
@[expose] def IsNet (N L : ℕ) {d d' : ℕ} (a : ℕ) (φ : (Fin d → ℝ) → Fin d' → ℝ) : Prop :=
  φ ∈ fnnClass d d' (a * N) (a * L) ((a * N : ℕ) : ℝ)

section NetCalc

variable {N L : ℕ}

/-- Enlarging the factor `a`. -/
theorem IsNet.mono {d d' a b : ℕ} (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b) (hd' : d' ≤ b)
    {φ : (Fin d → ℝ) → Fin d' → ℝ} (h : IsNet N L a φ) : IsNet N L b φ := by
  unfold IsNet at *
  refine fnnClass_le (Nat.mul_le_mul_right _ hab) (Nat.mul_le_mul_right _ hab)
    (by exact_mod_cast Nat.mul_le_mul_right _ hab) (by nlinarith) (by
      have : 1 ≤ a * N := by nlinarith
      exact_mod_cast this) h

/-- Composition of two networks. -/
theorem IsNet.comp {d₁ d₁' d₂' a b : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (ha : 1 ≤ a)
    (hb : 1 ≤ b) {φ₁ : (Fin d₁ → ℝ) → Fin d₁' → ℝ} {φ₂ : (Fin d₁' → ℝ) → Fin d₂' → ℝ}
    (h₁ : IsNet N L a φ₁) (h₂ : IsNet N L b φ₂) :
    IsNet N L (a + b + d₁' + d₂' + 1) (φ₂ ∘ φ₁) := by
  unfold IsNet at *
  have h1 : (1 : ℝ) ≤ ((a * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ a * N)
  have h2 : (1 : ℝ) ≤ ((b * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ b * N)
  have := fnnClass_comp h1 h2 h₁ h₂
  refine fnnClass_le ?_ ?_ ?_ ?_ (le_max_of_le_left h1) this
  · refine max_le (max_le ?_ ?_) ?_ <;> nlinarith
  · nlinarith
  · refine max_le ?_ ?_ <;> exact_mod_cast (by nlinarith)
  · nlinarith

/-- Parallelization of two networks reading injective coordinate selections. -/
theorem IsNet.par {d d₁ d₂ d₁' d₂' a b : ℕ} (hN : 2 ≤ N) (_hL : 1 ≤ L) (ha : 1 ≤ a)
    (hb : 1 ≤ b) {φ₁ : (Fin d₁ → ℝ) → Fin d₁' → ℝ} {φ₂ : (Fin d₂ → ℝ) → Fin d₂' → ℝ}
    (h₁ : IsNet N L a φ₁) (h₂ : IsNet N L b φ₂) (π₁ : Fin d₁ → Fin d) (π₂ : Fin d₂ → Fin d)
    (hπ₁ : Function.Injective π₁) (hπ₂ : Function.Injective π₂) :
    IsNet N L (2 * (a + b + d₁' + d₂'))
      (fun x ↦ Fin.append (φ₁ (x ∘ π₁)) (φ₂ (x ∘ π₂))) := by
  have g₁ := h₁.mono hN ha (show a ≤ a + b + d₁' + d₂' by omega) (by omega)
  have g₂ := h₂.mono hN hb (show b ≤ a + b + d₁' + d₂' by omega) (by omega)
  unfold IsNet at *
  set c := a + b + d₁' + d₂' with hcdef
  have hc1 : 1 ≤ c := by omega
  have hc2 : d₁' + d₂' ≤ c := by omega
  have hc : (1 : ℝ) ≤ ((c * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ c * N)
  have := fnnClass_parallel hc hc g₁ g₂ π₁ π₂ hπ₁ hπ₂
  rw [max_self] at this
  refine fnnClass_le ?_ ?_ ?_ ?_ hc this
  · nlinarith
  · nlinarith
  · exact_mod_cast (by nlinarith)
  · nlinarith

/-- Affine combination of two networks with the same input and output dimension. -/
theorem IsNet.affComb {d d' a b M : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (ha : 1 ≤ a)
    (hb : 1 ≤ b) {φ₁ φ₂ : (Fin d → ℝ) → Fin d' → ℝ}
    (h₁ : IsNet N L a φ₁) (h₂ : IsNet N L b φ₂) (a₁ a₂ c : ℝ) (h₁M : |a₁| ≤ M) (h₂M : |a₂| ≤ M)
    (hcM : |c| ≤ M) :
    IsNet N L (2 * (a + b + d' + M + 1)) (fun x ↦ a₁ • φ₁ x + a₂ • φ₂ x + fun _ ↦ c) := by
  have g₁ := h₁.mono hN ha (show a ≤ a + b + d' + M + 1 by omega) (by omega)
  have g₂ := h₂.mono hN hb (show b ≤ a + b + d' + M + 1 by omega) (by omega)
  unfold IsNet at *
  set e := a + b + d' + M + 1 with hedef
  have he1 : 1 ≤ e := by omega
  have he2 : d' + M ≤ e := by omega
  have hc : (1 : ℝ) ≤ ((e * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ e * N)
  have hMe : (M : ℝ) ≤ ((e * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : M ≤ e * N)
  have := fnnClass_affineComb hc hc g₁ g₂ a₁ a₂ c
  refine fnnClass_le ?_ ?_ ?_ ?_ (le_max_of_le_left (le_max_of_le_left hc)) this
  · refine max_le ?_ ?_ <;> nlinarith
  · nlinarith
  · refine max_le (max_le ?_ ?_) (max_le (max_le ?_ ?_) ?_)
    all_goals first
      | exact_mod_cast (by nlinarith : e * N ≤ 2 * e * N)
      | linarith [(by exact_mod_cast (by nlinarith : e * N ≤ 2 * e * N) :
          ((e * N : ℕ) : ℝ) ≤ ((2 * e * N : ℕ) : ℝ))]
  · nlinarith

/-- Affine maps with coefficients bounded by `M`. -/
theorem IsNet.affine {d m M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M) (A : Matrix (Fin m) (Fin d) ℝ)
    (b : Fin m → ℝ) (hA : ∀ i k, |A i k| ≤ M) (hb : ∀ i, |b i| ≤ M) :
    IsNet N L (M + m) (fun x ↦ A.mulVec x + b) := by
  have := affine_mem A b hA hb
  unfold IsNet
  refine fnnClass_le (by positivity) (by positivity) ?_ (by nlinarith) (by exact_mod_cast hM) this
  exact_mod_cast (by nlinarith : M ≤ (M + m) * N)

/-- Scalar networks as networks `ℝ¹ → ℝ¹`. -/
theorem IsNet.scalar {a W L₀ : ℕ} {B₀ : ℝ} (hN : 2 ≤ N) (ha : 1 ≤ a) {g : ℝ → ℝ}
    (hg : g ∈ scalarFnnClass W L₀ B₀) (hW : W ≤ a * N) (hL₀ : L₀ ≤ a * L)
    (hB₀ : B₀ ≤ ((a * N : ℕ) : ℝ)) (hB1 : 1 ≤ B₀) :
    IsNet N L a (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ g (x 0)) := by
  obtain ⟨φ, hφ, hφg⟩ := hg
  have : φ = fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ g (x 0) := by
    funext x i
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [← hφg (x 0)]
    congr 1
    funext j
    rw [Fin.eq_zero j]
  rw [← this]
  exact fnnClass_le hW hL₀ hB₀ (by nlinarith) hB1 hφ

/-- Precomposition with a coordinate selection. -/
theorem IsNet.precomp {d d₁ d' a : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (ha : 1 ≤ a)
    {φ : (Fin d₁ → ℝ) → Fin d' → ℝ} (h : IsNet N L a φ) (π : Fin d₁ → Fin d) :
    IsNet N L (1 + d₁ + a + d₁ + d' + 1) (fun x ↦ φ (x ∘ π)) := by
  have hA := IsNet.affine (N := N) (L := L) (d := d) (m := d₁) hN le_rfl
    (Matrix.of fun i k ↦ if k = π i then 1 else 0) 0
    (fun i k ↦ by by_cases hk : k = π i <;> simp [hk]) (fun _ ↦ by simp)
  have := IsNet.comp hN hL (by omega) ha hA h
  convert this using 1
  funext x
  simp only [Function.comp_apply, add_zero]
  congr 1
  funext i
  simp [Matrix.mulVec, dotProduct, ite_mul]


/-! ### Linear-cost families -/

private lemma fnnClass_coordwise {W L : ℕ} {B : ℝ} (hB : 1 ≤ B) {g : ℝ → ℝ}
    (hg : (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ g (x 0)) ∈ fnnClass 1 1 W L B) :
    ∀ n, 1 ≤ n → (fun x : Fin n → ℝ ↦ fun j ↦ g (x j)) ∈ fnnClass n n (n * W) L B := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · have e : (fun x : Fin (0 + 1) → ℝ ↦ fun j ↦ g (x j)) = fun x _ ↦ g (x 0) := by
        funext x j; rw [Fin.eq_zero j]
      rw [e, show (0 + 1) * W = W by ring]
      exact hg
    · have h := fnnClass_parallel hB hB (ih hn0) hg Fin.castSucc (fun _ ↦ Fin.last n)
        (Fin.castSucc_injective _) fun _ _ _ ↦ Subsingleton.elim _ _
      rw [max_self, show n * W + W = (n + 1) * W by ring] at h
      convert h using 1
      funext x j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · change _ = Fin.append _ _ (Fin.natAdd n (0 : Fin 1))
        rw [Fin.append_right]; rfl
      · change _ = Fin.append _ _ (Fin.castAdd 1 i)
        rw [Fin.append_left]; rfl

/-- `n` coordinatewise copies of a scalar network cost a factor `n`. -/
theorem IsNet.coordwise {a : ℕ} (hN : 2 ≤ N) (ha : 1 ≤ a) {g : ℝ → ℝ}
    (hg : IsNet N L a (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ g (x 0))) (n : ℕ) (hn : 1 ≤ n) :
    IsNet N L (n * a) (fun x : Fin n → ℝ ↦ fun j ↦ g (x j)) := by
  have haN : 1 ≤ a * N := by nlinarith
  have hB : (1 : ℝ) ≤ ((a * N : ℕ) : ℝ) := by exact_mod_cast haN
  have h := fnnClass_coordwise hB hg n hn
  unfold IsNet
  refine fnnClass_le (le_of_eq (mul_assoc _ _ _).symm) ?_ ?_ ?_ hB h
  · rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  · rw [mul_assoc]; exact_mod_cast Nat.le_mul_of_pos_left _ (by omega)
  · rw [mul_assoc]
    calc 2 * n = n * 2 := by ring
      _ ≤ n * (a * N) := Nat.mul_le_mul_left _ (by nlinarith)

/-- The sum of `n ≥ 1` scalar networks costs a factor linear in `n`. -/
theorem IsNet.sumFin {d n a : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (ha : 1 ≤ a) (hn : 1 ≤ n)
    (g : Fin n → (Fin d → ℝ) → Fin 1 → ℝ) (hg : ∀ i, IsNet N L a (g i)) :
    IsNet N L (n * a + n + 1) (fun x ↦ ∑ i, g i x) := by
  have haN : 1 ≤ a * N := by nlinarith
  have hB : (1 : ℝ) ≤ ((a * N : ℕ) : ℝ) := by exact_mod_cast haN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpar := parallel_mem_fnnClass hB m g hg
  have hlin := affine_mem (d := m + 1) (m := 1) (B := 1) (Matrix.of fun _ _ ↦ 1) 0
    (fun _ _ ↦ by simp) (fun _ ↦ by simp)
  have hc := fnnClass_comp hB le_rfl hpar hlin
  have hc' := fnnClass_le (W' := ((m + 1) * a + (m + 1) + 1) * N)
    (L' := ((m + 1) * a + (m + 1) + 1) * L) (B' := (((m + 1) * a + (m + 1) + 1) * N : ℕ))
    ?_ ?_ ?_ ?_ (le_max_of_le_left hB) hc
  · unfold IsNet
    convert hc' using 1
    funext x i
    obtain rfl : i = 0 := Fin.eq_zero i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
  · refine max_le (max_le ?_ (Nat.zero_le _)) ?_ <;> nlinarith
  · have h1 : a * L ≤ (m + 1) * a * L := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    nlinarith
  · refine max_le ?_ ?_ <;> exact_mod_cast (by nlinarith)
  · nlinarith

/-- The sum of a nonempty finite family of scalar networks costs a factor linear in its size. -/
theorem IsNet.sum {d a : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (ha : 1 ≤ a) {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (g : ι → (Fin d → ℝ) → Fin 1 → ℝ)
    (hg : ∀ i ∈ s, IsNet N L a (g i)) :
    IsNet N L (s.card * a + s.card + 1) (fun x ↦ ∑ i ∈ s, g i x) := by
  have h := IsNet.sumFin hN hL ha hs.card_pos (fun i x ↦ g (s.equivFin.symm i) x)
    fun i ↦ hg _ (s.equivFin.symm i).2
  convert h using 1
  funext x
  rw [← Finset.sum_coe_sort s (fun i ↦ g i x)]
  exact (Equiv.sum_comp s.equivFin.symm (fun i : s ↦ g i x)).symm

end NetCalc

/-! ### Polynomial bounds -/

/-- `PolyBd F`: `F D ≤ c D^k` for all `D ≥ 1`, for some `c, k ∈ ℕ`. -/
@[expose] def PolyBd (F : ℕ → ℕ) : Prop := ∃ c k : ℕ, ∀ D, 1 ≤ D → F D ≤ c * D ^ k

/-- Constants are polynomially bounded. -/
theorem PolyBd.const (c : ℕ) : PolyBd fun _ ↦ c := ⟨c, 0, fun D _ ↦ by simp⟩

/-- The identity is polynomially bounded. -/
theorem PolyBd.id : PolyBd fun D ↦ D := ⟨1, 1, fun D _ ↦ by simp⟩

/-- Sums of polynomially bounded functions are polynomially bounded. -/
theorem PolyBd.add {F G : ℕ → ℕ} (hF : PolyBd F) (hG : PolyBd G) :
    PolyBd fun D ↦ F D + G D := by
  obtain ⟨c₁, k₁, h₁⟩ := hF
  obtain ⟨c₂, k₂, h₂⟩ := hG
  refine ⟨c₁ + c₂, k₁ + k₂, fun D hD ↦ ?_⟩
  have e₁ : D ^ k₁ ≤ D ^ (k₁ + k₂) := Nat.pow_le_pow_right hD (by omega)
  have e₂ : D ^ k₂ ≤ D ^ (k₁ + k₂) := Nat.pow_le_pow_right hD (by omega)
  calc F D + G D ≤ c₁ * D ^ k₁ + c₂ * D ^ k₂ := add_le_add (h₁ D hD) (h₂ D hD)
    _ ≤ c₁ * D ^ (k₁ + k₂) + c₂ * D ^ (k₁ + k₂) := by gcongr
    _ = (c₁ + c₂) * D ^ (k₁ + k₂) := by ring

/-- Products of polynomially bounded functions are polynomially bounded. -/
theorem PolyBd.mul {F G : ℕ → ℕ} (hF : PolyBd F) (hG : PolyBd G) :
    PolyBd fun D ↦ F D * G D := by
  obtain ⟨c₁, k₁, h₁⟩ := hF
  obtain ⟨c₂, k₂, h₂⟩ := hG
  refine ⟨c₁ * c₂, k₁ + k₂, fun D hD ↦ ?_⟩
  calc F D * G D ≤ (c₁ * D ^ k₁) * (c₂ * D ^ k₂) := Nat.mul_le_mul (h₁ D hD) (h₂ D hD)
    _ = c₁ * c₂ * D ^ (k₁ + k₂) := by ring

/-- Powers of polynomially bounded functions are polynomially bounded. -/
theorem PolyBd.pow {F : ℕ → ℕ} (hF : PolyBd F) (k : ℕ) : PolyBd fun D ↦ F D ^ k := by
  induction k with
  | zero => simpa using PolyBd.const 1
  | succ k ih => simpa [pow_succ] using ih.mul hF

/-- A function bounded by a polynomially bounded function is polynomially bounded. -/
theorem PolyBd.of_le {F G : ℕ → ℕ} (hG : PolyBd G) (h : ∀ D, 1 ≤ D → F D ≤ G D) :
    PolyBd F := by
  obtain ⟨c, k, hc⟩ := hG
  exact ⟨c, k, fun D hD ↦ (h D hD).trans (hc D hD)⟩

/-- `binom(D + m, m) ≤ (D + m)^m ≤ (m + 1)^m D^m`. -/
theorem PolyBd.choose (m : ℕ) : PolyBd fun D ↦ (D + m).choose m := by
  refine ⟨(m + 1) ^ m, m, fun D hD ↦ ?_⟩
  calc (D + m).choose m ≤ (D + m) ^ m := Nat.choose_le_pow _ _
    _ ≤ ((m + 1) * D) ^ m := Nat.pow_le_pow_left (by nlinarith) _
    _ = (m + 1) ^ m * D ^ m := mul_pow _ _ _

/-- `⌈log₂(2D + 1)⌉ ≤ 2D + 1`. -/
theorem PolyBd.clog : PolyBd fun D ↦ Nat.clog 2 (2 * D + 1) := by
  refine PolyBd.of_le (G := fun D ↦ 2 * D + 1)
    ⟨3, 1, fun D hD ↦ by simp only [pow_one]; omega⟩ fun D _ ↦ ?_
  exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

end Papers.arxiv_2610_22693
