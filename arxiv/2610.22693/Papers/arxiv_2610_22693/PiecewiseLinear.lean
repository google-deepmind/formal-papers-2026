/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.Gadgets

/-!
# Piecewise-linear interpolation (arXiv:2610.22693v1, Proposition 4.1 and Lemma B.1)

ReLU networks of width `O(N)` and depth `O(L)` with polynomially bounded parameters realize
continuous piecewise-linear interpolants through `N²L` knots.

## Differences from the paper's proofs

* Proposition 4.1: short blocks are padded by appending knots at spacing `1/(2N²)` to the right
  of the block (input rescaled into `[0, 1/2]`) instead of subdividing a knot interval, so
  `δ = 1/(2N² (NL)^{2p})` and `A = 128 N⁵ (NL)^{5p}`. Blocks are chained by Lemma A.1 (ii) (an
  identity layer) instead of merging layers: `3K - 1` layers per block; the depth bound holds.
* Lemma B.1: `h` is affine on each group interval by `σ(g_j⁺) - σ(g_j⁻) = a_{i,j} σ(t - x_{i,j})`;
  the slope bound next to `x_{i,N}` is taken per `±` pair.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22693

/-- `g` is the continuous piecewise-linear (CPwL) interpolant through the points
`(x₁, y₁), …, (x_M, y_M)`, with constant extension outside `[x₁, x_M]`. -/
@[expose] def IsCPwLInterp (M : ℕ) (x y : ℕ → ℝ) (g : ℝ → ℝ) : Prop :=
  (∀ t ≤ x 1, g t = y 1) ∧ (∀ t, x M ≤ t → g t = y M) ∧
    ∀ i, 1 ≤ i → i < M → ∀ t ∈ Set.Icc (x i) (x (i + 1)),
      g t = y i + (y (i + 1) - y i) / (x (i + 1) - x i) * (t - x i)

/-- CPwL interpolants exist: for `M ≥ 1` and knots `x₁ < ⋯ < x_M` there is a CPwL
interpolant through `(x₁, y₁), …, (x_M, y_M)`. -/
theorem exists_isCPwLInterp (x y : ℕ → ℝ) (M : ℕ) (hM : 1 ≤ M)
    (hx : ∀ i, 1 ≤ i → i < M → x i < x (i + 1)) : ∃ g, IsCPwLInterp M x y g := by
  induction M, hM using Nat.le_induction with
  | base => exact ⟨fun _ ↦ y 1, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun i h1 h2 ↦ by omega⟩
  | succ M hM ih =>
    obtain ⟨g, h1, h2, h3⟩ := ih fun i hi hiM ↦ hx i hi (by omega)
    have mono : ∀ a b, 1 ≤ a → a ≤ b → b ≤ M → x a ≤ x b := by
      intro a b ha hab hbM
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ b hb ihb => exact (ihb (by omega)).trans (hx b (by omega) (by omega)).le
    have hM1 := hx M hM (by omega)
    have hne : x (M + 1) - x M ≠ 0 := by linarith
    refine ⟨fun t ↦ if t ≤ x M then g t else if t ≤ x (M + 1) then
      y M + (y (M + 1) - y M) / (x (M + 1) - x M) * (t - x M) else y (M + 1), ?_, ?_, ?_⟩
    · intro t ht
      simp only [ite_eq_left (ht.trans (mono 1 M le_rfl hM le_rfl)), h1 t ht]
    · intro t ht
      simp only [ite_eq_right (by linarith : ¬ t ≤ x M)]
      split_ifs with h
      · rw [le_antisymm h ht]; field_simp; ring
      · rfl
    · intro i hi hiM t ht
      rcases Nat.lt_succ_iff_lt_or_eq.1 hiM with hlt | rfl
      · have : x (i + 1) ≤ x M := mono (i + 1) M (by omega) hlt le_rfl
        simp only [ite_eq_left (ht.2.trans this), h3 i hi hlt t ht]
      · dsimp only
        split_ifs with h h'
        · rw [le_antisymm h ht.1, h2 _ le_rfl]; ring
        · rfl
        · exact absurd ht.2 h'

open ReluNetwork

/-! ### Explicit depth-two networks -/

/-- Data of an explicit depth-two network. -/
private structure Net2 (d₀ d₁ : ℕ) where
  n₁ : ℕ
  n₂ : ℕ
  W0 : Fin n₁ → Fin d₀ → ℝ
  u1 : Fin n₁ → ℝ
  W1 : Fin n₂ → Fin n₁ → ℝ
  u2 : Fin n₂ → ℝ
  W2 : Fin d₁ → Fin n₂ → ℝ
  v : Fin d₁ → ℝ

private def Net2.eval {d₀ d₁ : ℕ} (D : Net2 d₀ d₁) (z : Fin d₀ → ℝ) : Fin d₁ → ℝ :=
  fun i ↦ D.v i + ∑ k, D.W2 i k *
    Real.relu (∑ l, D.W1 k l * Real.relu (∑ m, D.W0 l m * z m - D.u1 l) - D.u2 k)

private def Net2.Bdd {d₀ d₁ : ℕ} (D : Net2 d₀ d₁) (B : ℝ) : Prop :=
  (∀ l m, |D.W0 l m| ≤ B) ∧ (∀ l, |D.u1 l| ≤ B) ∧ (∀ k l, |D.W1 k l| ≤ B) ∧
    (∀ k, |D.u2 k| ≤ B) ∧ (∀ i k, |D.W2 i k| ≤ B) ∧ ∀ i, |D.v i| ≤ B

private def Net2.params {d₀ d₁ : ℕ} (D : Net2 d₀ d₁) : Params 2 ![d₀, D.n₁, D.n₂, d₁] where
  weights j := match j with
    | ⟨0, _⟩ => Matrix.of D.W0
    | ⟨1, _⟩ => Matrix.of D.W1
    | ⟨2, _⟩ => Matrix.of D.W2
  shifts j := match j with
    | ⟨0, _⟩ => D.u1
    | ⟨1, _⟩ => D.u2

private lemma Net2.eval_params {d₀ d₁ : ℕ} (D : Net2 d₀ d₁) (z : Fin d₀ → ℝ) :
    ReluNetwork.eval D.params z = fun i ↦ ∑ k, D.W2 i k *
      Real.relu (∑ l, D.W1 k l * Real.relu (∑ m, D.W0 l m * z m - D.u1 l) - D.u2 k) := by
  let z' : Fin (![d₀, D.n₁, D.n₂, d₁] 0) → ℝ := z
  have h1 := eval_succ D.params z'
  have h2 := eval_succ (initParams D.params) z'
  rw [h2, eval_zero] at h1
  rw [h1]; ext i
  simp [Matrix.mulVec, dotProduct, Net2.params, initParams]
  rfl

private lemma Net2.mem_fnnClass {d₀ d₁ W : ℕ} {B : ℝ} (D : Net2 d₀ d₁) (h₁ : D.n₁ ≤ W)
    (h₂ : D.n₂ ≤ W) (hB : D.Bdd B) : D.eval ∈ fnnClass d₀ d₁ W 2 B := by
  refine ⟨![d₀, D.n₁, D.n₂, d₁], rfl, rfl, D.params, D.v, ?_, ?_, hB.2.2.2.2.2, ?_⟩
  · intro i hi0 hil
    fin_cases i <;> simp_all
  · obtain ⟨h0, h1, h2, h3, h4, -⟩ := hB
    refine ⟨fun j i k ↦ ?_, fun j i ↦ ?_⟩
    · fin_cases j; exacts [h0 i k, h2 i k, h4 i k]
    · fin_cases j; exacts [h1 i, h3 i]
  · funext z i
    change D.eval z i = ReluNetwork.eval D.params z i + D.v i
    rw [congrFun (Net2.eval_params D z) i, Net2.eval, add_comm]

private def Net2.add {d₀ d₁ : ℕ} (D E : Net2 d₀ d₁) : Net2 d₀ d₁ where
  n₁ := D.n₁ + E.n₁
  n₂ := D.n₂ + E.n₂
  W0 := Fin.append D.W0 E.W0
  u1 := Fin.append D.u1 E.u1
  W1 := Fin.append (fun k ↦ Fin.append (D.W1 k) 0) (fun k ↦ Fin.append 0 (E.W1 k))
  u2 := Fin.append D.u2 E.u2
  W2 i := Fin.append (D.W2 i) (E.W2 i)
  v := D.v + E.v

private lemma Net2.eval_add {d₀ d₁ : ℕ} (D E : Net2 d₀ d₁) (z : Fin d₀ → ℝ) :
    (D.add E).eval z = D.eval z + E.eval z := by
  ext i
  dsimp only [Net2.eval, Net2.add, Pi.add_apply]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  ring

private lemma Net2.bdd_add {d₀ d₁ : ℕ} {D E : Net2 d₀ d₁} {B : ℝ} (hB : 0 ≤ B)
    (hD : D.Bdd B) (hE : E.Bdd B) (hv : ∀ i, |D.v i + E.v i| ≤ B) : (D.add E).Bdd B := by
  obtain ⟨d0, d1, d2, d3, d4, -⟩ := hD
  obtain ⟨e0, e1, e2, e3, e4, -⟩ := hE
  refine ⟨fun l m ↦ ?_, fun l ↦ ?_, fun k l ↦ ?_, fun k ↦ ?_, fun i k ↦ ?_, hv⟩
  · refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) l <;> simp [Net2.add, d0, e0]
  · refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) l <;> simp [Net2.add, d1, e1]
  · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) k <;>
      refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) l <;> simp [Net2.add, d2, e2, hB]
  · refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) k <;> simp [Net2.add, d3, e3]
  · refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) k <;> simp [Net2.add, d4, e4]

/-- Carry `σ(σ(c z_ix))` to output coordinate `ox`. -/
private def carryX {d₀ d₁ : ℕ} (ix : Fin d₀) (ox : Fin d₁) (c : ℝ) : Net2 d₀ d₁ :=
  ⟨1, 1, fun _ m ↦ if m = ix then c else 0, fun _ ↦ 0, fun _ _ ↦ 1, fun _ ↦ 0,
    fun i _ ↦ if i = ox then 1 else 0, fun _ ↦ 0⟩

private lemma carryX_eval {d₀ d₁ : ℕ} (ix : Fin d₀) (ox : Fin d₁) (c : ℝ) (z : Fin d₀ → ℝ)
    (i : Fin d₁) : (carryX ix ox c).eval z i = if i = ox then Real.relu (c * z ix) else 0 := by
  dsimp only [Net2.eval, carryX]
  have : Real.relu (Real.relu (c * z ix)) = Real.relu (c * z ix) :=
    Real.relu_of_nonneg (Real.relu_nonneg _)
  split_ifs <;> simp [this]

private lemma carryX_bdd {d₀ d₁ : ℕ} (ix : Fin d₀) (ox : Fin d₁) {c B : ℝ} (hB : 1 ≤ B)
    (hc : |c| ≤ B) : (carryX ix ox c).Bdd B := by
  refine ⟨fun l m ↦ ?_, fun l ↦ ?_, fun k l ↦ ?_, fun k ↦ ?_, fun i k ↦ ?_, fun i ↦ ?_⟩ <;>
    simp only [carryX] <;> (try split_ifs) <;> (try simp) <;> linarith

/-- Carry `z_is` (via `σ(z) - σ(-z)`) to output coordinate `os`. -/
private def carryS {d₀ d₁ : ℕ} (is : Fin d₀) (os : Fin d₁) : Net2 d₀ d₁ :=
  ⟨2, 2, fun l m ↦ if m = is then (if l = 0 then 1 else -1) else 0, fun _ ↦ 0,
    fun k l ↦ if k = l then 1 else 0, fun _ ↦ 0,
    fun i k ↦ if i = os then (if k = 0 then 1 else -1) else 0, fun _ ↦ 0⟩

private lemma carryS_eval {d₀ d₁ : ℕ} (is : Fin d₀) (os : Fin d₁) (z : Fin d₀ → ℝ)
    (i : Fin d₁) : (carryS is os).eval z i = if i = os then z is else 0 := by
  dsimp only [Net2.eval, carryS]
  have h1 : ∀ u : ℝ, Real.relu (Real.relu u) = Real.relu u :=
    fun u ↦ Real.relu_of_nonneg (Real.relu_nonneg _)
  split_ifs <;> simp [Fin.sum_univ_two, h1]
  linarith [Real.relu_sub_relu_neg (z is)]

private lemma carryS_bdd {d₀ d₁ : ℕ} (is : Fin d₀) (os : Fin d₁) {B : ℝ} (hB : 1 ≤ B) :
    (carryS is os).Bdd B := by
  refine ⟨fun l m ↦ ?_, fun l ↦ ?_, fun k l ↦ ?_, fun k ↦ ?_, fun i k ↦ ?_, fun i ↦ ?_⟩ <;>
    simp only [carryS] <;> (try split_ifs) <;> simp <;> linarith

/-- Constant output `κ` in coordinate `os`. -/
private def constNet {d₀ d₁ : ℕ} (os : Fin d₁) (κ : ℝ) : Net2 d₀ d₁ :=
  ⟨0, 0, Fin.elim0, Fin.elim0, fun _ ↦ Fin.elim0, Fin.elim0, fun _ ↦ Fin.elim0,
    fun i ↦ if i = os then κ else 0⟩

private lemma constNet_eval {d₀ d₁ : ℕ} (os : Fin d₁) (κ : ℝ) (z : Fin d₀ → ℝ) (i : Fin d₁) :
    (constNet os κ).eval z i = if i = os then κ else 0 := by
  dsimp only [Net2.eval, constNet]; simp

private lemma constNet_bdd {d₀ d₁ : ℕ} (os : Fin d₁) {κ B : ℝ} (hB : 0 ≤ B) (hκ : |κ| ≤ B) :
    (constNet (d₀ := d₀) os κ).Bdd B := by
  refine ⟨fun l ↦ l.elim0, fun l ↦ l.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
    fun i k ↦ k.elim0, fun i ↦ ?_⟩
  simp only [constNet]; split_ifs <;> simp [hκ, hB]

/-! ### Hinge representation of interpolants -/

/-- Slope of the interpolant on the `k`-th piece (zero outside `1 ≤ k < m`). -/
private def slp (m : ℕ) (τ v : ℕ → ℝ) (k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k < m then (v (k + 1) - v k) / (τ (k + 1) - τ k) else 0

/-- Slope jump at the `k`-th knot. -/
private def hcoef (m : ℕ) (τ v : ℕ → ℝ) (k : ℕ) : ℝ := slp m τ v k - slp m τ v (k - 1)

/-- The hinge sum `v₁ + ∑ₖ [slope jump]ₖ σ(t - τₖ)`. -/
private def hinge (m : ℕ) (τ v : ℕ → ℝ) (t : ℝ) : ℝ :=
  v 1 + ∑ k ∈ Finset.Icc 1 m, hcoef m τ v k * Real.relu (t - τ k)

/-- Strictly increasing knots `τ₁ < ⋯ < τ_m`. -/
private def SIncr (m : ℕ) (τ : ℕ → ℝ) : Prop := ∀ k, 1 ≤ k → k < m → τ k < τ (k + 1)

private lemma SIncr.le {m : ℕ} {τ : ℕ → ℝ} (h : SIncr m τ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : j ≤ m) : τ i ≤ τ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h j (by omega) (by omega)).le

private lemma SIncr.lt {m : ℕ} {τ : ℕ → ℝ} (h : SIncr m τ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ m) : τ i < τ j :=
  (h i hi (by omega)).trans_le (h.le (by omega) hij hj)

private lemma slp_mul {m : ℕ} {τ v : ℕ → ℝ} (h : SIncr m τ) {k : ℕ} (hk : 1 ≤ k)
    (hkm : k < m) : slp m τ v k * (τ (k + 1) - τ k) = v (k + 1) - v k := by
  have := h k hk hkm
  rw [slp, ite_eq_left ⟨hk, hkm⟩]
  field_simp [sub_ne_zero.mpr this.ne']

private lemma partial_hinge {m : ℕ} {τ v : ℕ → ℝ} (h : SIncr m τ) (t : ℝ) :
    ∀ i, 1 ≤ i → i ≤ m →
      ∑ k ∈ Finset.Icc 1 i, hcoef m τ v k * (t - τ k) = slp m τ v i * (t - τ i) + v i - v 1 := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => intro _; simp [hcoef, slp]
  | succ i hi ih =>
    intro him
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
    simp only [hcoef, Nat.add_sub_cancel]
    linear_combination slp_mul (v := v) h hi (by omega)

private lemma hinge_isInterp {m : ℕ} {τ v : ℕ → ℝ} (hm : 1 ≤ m) (h : SIncr m τ) :
    IsCPwLInterp m τ v (hinge m τ v) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun i hi him t ht ↦ ?_⟩
  · rw [hinge, add_eq_left]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Real.relu_of_nonpos (by linarith [h.le le_rfl hk.1 hk.2]), mul_zero]
  · rw [hinge]
    have : ∑ k ∈ Finset.Icc 1 m, hcoef m τ v k * Real.relu (t - τ k) =
        ∑ k ∈ Finset.Icc 1 m, hcoef m τ v k * (t - τ k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [Real.relu_of_nonneg (by linarith [h.le hk.1 hk.2 le_rfl])]
    rw [this, partial_hinge h t m hm le_rfl]
    simp [slp]
  · rw [hinge]
    have hsub : Finset.Icc 1 i ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc le_rfl him.le
    rw [← Finset.sum_subset hsub]
    · have : ∑ k ∈ Finset.Icc 1 i, hcoef m τ v k * Real.relu (t - τ k) =
          ∑ k ∈ Finset.Icc 1 i, hcoef m τ v k * (t - τ k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [Real.relu_of_nonneg (by linarith [h.le hk.1 hk.2 him.le, ht.1])]
      rw [this, partial_hinge h t i hi him.le, slp, ite_eq_left ⟨hi, him⟩]
      ring
    · intro k hk hk'
      rw [Finset.mem_Icc] at hk hk'
      have : i + 1 ≤ k := by omega
      rw [Real.relu_of_nonpos (by linarith [h.le (by omega) this hk.2, ht.2]), mul_zero]

private lemma cover {m : ℕ} (τ : ℕ → ℝ) (hm : 1 ≤ m) (t : ℝ) :
    t ≤ τ 1 ∨ τ m ≤ t ∨ ∃ i, 1 ≤ i ∧ i < m ∧ t ∈ Set.Icc (τ i) (τ (i + 1)) := by
  induction m, hm using Nat.le_induction with
  | base => exact (le_total t (τ 1)).imp id Or.inl
  | succ m hm ih =>
    rcases ih with h | h | ⟨i, hi, him, hit⟩
    · exact Or.inl h
    · rcases le_total t (τ (m + 1)) with h' | h'
      · exact Or.inr (Or.inr ⟨m, hm, by omega, h, h'⟩)
      · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨i, hi, by omega, hit⟩)

private lemma interp_unique {m : ℕ} {τ v : ℕ → ℝ} {F G : ℝ → ℝ} (hm : 1 ≤ m)
    (hF : IsCPwLInterp m τ v F) (hG : IsCPwLInterp m τ v G) : F = G := by
  funext t
  rcases cover τ hm t with h | h | ⟨i, hi, him, hit⟩
  · rw [hF.1 t h, hG.1 t h]
  · rw [hF.2.1 t h, hG.2.1 t h]
  · rw [hF.2.2 i hi him t hit, hG.2.2 i hi him t hit]

private lemma interp_eq_hinge {m : ℕ} {τ v : ℕ → ℝ} {F : ℝ → ℝ} (hm : 1 ≤ m) (h : SIncr m τ)
    (hF : IsCPwLInterp m τ v F) : F = hinge m τ v :=
  interp_unique hm hF (hinge_isInterp hm h)

private lemma abs_hcoef_le {m : ℕ} {τ v : ℕ → ℝ} {S : ℝ} (hS : ∀ k, |slp m τ v k| ≤ S)
    (k : ℕ) : |hcoef m τ v k| ≤ 2 * S := by
  rw [hcoef]
  have := abs_sub (slp m τ v k) (slp m τ v (k - 1))
  linarith [hS k, hS (k - 1)]

private lemma interp_val {m : ℕ} {τ v : ℕ → ℝ} {F : ℝ → ℝ} (h : SIncr m τ)
    (hF : IsCPwLInterp m τ v F) {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) : F (τ i) = v i := by
  rcases lt_or_eq_of_le him with him | rfl
  · rw [hF.2.2 i hi him (τ i) ⟨le_rfl, (h i hi him).le⟩]; ring
  · exact hF.2.1 _ le_rfl

/-! ### Affine pieces -/

/-- `F` is affine with slope `β` on `[a, b]`. -/
private def AffOn (F : ℝ → ℝ) (a b β : ℝ) : Prop := ∀ t ∈ Set.Icc a b, F t = F a + β * (t - a)

private lemma AffOn.add {F G : ℝ → ℝ} {a b β γ : ℝ} (hF : AffOn F a b β) (hG : AffOn G a b γ) :
    AffOn (fun t ↦ F t + G t) a b (β + γ) := fun t ht ↦ by
  dsimp only; rw [hF t ht, hG t ht]; ring

private lemma AffOn.sub {F G : ℝ → ℝ} {a b β γ : ℝ} (hF : AffOn F a b β) (hG : AffOn G a b γ) :
    AffOn (fun t ↦ F t - G t) a b (β - γ) := fun t ht ↦ by
  dsimp only; rw [hF t ht, hG t ht]; ring

private lemma AffOn.const_mul {F : ℝ → ℝ} {a b β : ℝ} (hF : AffOn F a b β) (c : ℝ) :
    AffOn (fun t ↦ c * F t) a b (c * β) := fun t ht ↦ by
  dsimp only; rw [hF t ht]; ring

private lemma affOn_const (c a b : ℝ) : AffOn (fun _ ↦ c) a b 0 := fun t _ ↦ by ring

private lemma AffOn.sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {a b : ℝ} {β : ι → ℝ}
    (hF : ∀ i ∈ s, AffOn (F i) a b (β i)) :
    AffOn (fun t ↦ ∑ i ∈ s, F i t) a b (∑ i ∈ s, β i) := fun t ht ↦ by
  dsimp only; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ hF i hi t ht

private lemma AffOn.congr {F G : ℝ → ℝ} {a b β : ℝ} (hab : a ≤ b) (hG : AffOn G a b β)
    (h : ∀ t ∈ Set.Icc a b, F t = G t) : AffOn F a b β := fun t ht ↦ by
  rw [h t ht, h a ⟨le_rfl, hab⟩, hG t ht]

private lemma AffOn.mono {F : ℝ → ℝ} {a b a' b' β : ℝ} (hF : AffOn F a b β) (ha : a ≤ a')
    (hb : b' ≤ b) (hab : a' ≤ b') : AffOn F a' b' β := fun t ht ↦ by
  rw [hF t ⟨ha.trans ht.1, ht.2.trans hb⟩, hF a' ⟨ha, hab.trans hb⟩]; ring

private lemma AffOn.relu_of_nonneg {F : ℝ → ℝ} {a b β : ℝ} (hF : AffOn F a b β) (hab : a ≤ b)
    (ha : 0 ≤ F a) (hb : 0 ≤ F b) : AffOn (fun t ↦ Real.relu (F t)) a b β := by
  have key : ∀ t ∈ Set.Icc a b, 0 ≤ F t := fun t ht ↦ by
    have h1 := hF t ht
    have h2 := hF b ⟨hab, le_rfl⟩
    rcases le_total 0 β with hβ | hβ
    · nlinarith [ht.1]
    · nlinarith [ht.2]
  refine AffOn.congr hab hF fun t ht ↦ Real.relu_of_nonneg (key t ht)

private lemma AffOn.relu_of_nonpos {F : ℝ → ℝ} {a b β : ℝ} (hF : AffOn F a b β) (hab : a ≤ b)
    (ha : F a ≤ 0) (hb : F b ≤ 0) : AffOn (fun t ↦ Real.relu (F t)) a b 0 := by
  have key : ∀ t ∈ Set.Icc a b, F t ≤ 0 := fun t ht ↦ by
    have h1 := hF t ht
    have h2 := hF b ⟨hab, le_rfl⟩
    rcases le_total 0 β with hβ | hβ
    · nlinarith [ht.2]
    · nlinarith [ht.1]
  refine AffOn.congr hab (affOn_const 0 a b) fun t ht ↦ Real.relu_of_nonpos (key t ht)

private lemma affOn_relu_left {z a b : ℝ} (hz : z ≤ a) :
    AffOn (fun t ↦ Real.relu (t - z)) a b 1 := fun t ht ↦ by
  dsimp only; rw [Real.relu_of_nonneg (by linarith [ht.1]), Real.relu_of_nonneg (by linarith)]; ring

private lemma affOn_relu_right {z a b : ℝ} (hab : a ≤ b) (hz : b ≤ z) :
    AffOn (fun t ↦ Real.relu (t - z)) a b 0 :=
  AffOn.congr hab (affOn_const 0 a b) fun t ht ↦ Real.relu_of_nonpos (by linarith [ht.2])

private lemma AffOn.slope_eq {F : ℝ → ℝ} {a b β : ℝ} (hF : AffOn F a b β) (hab : a < b) :
    (F b - F a) / (b - a) = β := by
  rw [hF b ⟨hab.le, le_rfl⟩]
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

private lemma interp_affOn {m : ℕ} {τ v : ℕ → ℝ} {F : ℝ → ℝ} (h : SIncr m τ)
    (hF : IsCPwLInterp m τ v F) {i : ℕ} (hi : 1 ≤ i) (him : i < m) :
    AffOn F (τ i) (τ (i + 1)) (slp m τ v i) := fun t ht ↦ by
  rw [hF.2.2 i hi him t ht, interp_val h hF hi him.le, slp, ite_eq_left ⟨hi, him⟩]

private lemma isInterp_of_affOn {m : ℕ} {τ : ℕ → ℝ} {F : ℝ → ℝ} (h : SIncr m τ)
    (h1 : ∀ t ≤ τ 1, F t = F (τ 1)) (h2 : ∀ t, τ m ≤ t → F t = F (τ m))
    (h3 : ∀ i, 1 ≤ i → i < m → ∃ β, AffOn F (τ i) (τ (i + 1)) β) :
    IsCPwLInterp m τ (fun k ↦ F (τ k)) F := by
  refine ⟨h1, h2, fun i hi him t ht ↦ ?_⟩
  obtain ⟨β, hβ⟩ := h3 i hi him
  rw [hβ.slope_eq (h i hi him), hβ t ht]

private lemma slp_of_affOn {m : ℕ} {τ : ℕ → ℝ} {F : ℝ → ℝ} (h : SIncr m τ) {i : ℕ}
    (hi : 1 ≤ i) (him : i < m) {β : ℝ} (hβ : AffOn F (τ i) (τ (i + 1)) β) :
    slp m τ (fun k ↦ F (τ k)) i = β := by
  rw [slp, ite_eq_left ⟨hi, him⟩, hβ.slope_eq (h i hi him)]

/-! ### Two-layer hinge representations -/

/-- A two-layer hinge representation `g t = ∑ₖ oₖ σ(∑ₗ wₖₗ σ(t - τₗ) + bₖ)` with at most `N₁`
first-layer and `N₂` second-layer units and all parameters bounded by `B`. -/
private def TwoLayerRep (N₁ N₂ : ℕ) (B : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ (m n : ℕ) (τ : Fin m → ℝ) (w : Fin n → Fin m → ℝ) (b o : Fin n → ℝ), m ≤ N₁ ∧ n ≤ N₂ ∧
    (∀ l, |τ l| ≤ B) ∧ (∀ k l, |w k l| ≤ B) ∧ (∀ k, |b k| ≤ B) ∧ (∀ k, |o k| ≤ B) ∧
    ∀ t, g t = ∑ k, o k * Real.relu (∑ l, w k l * Real.relu (t - τ l) + b k)

private lemma TwoLayerRep.net {N₁ N₂ : ℕ} {B : ℝ} {g : ℝ → ℝ} (hg : TwoLayerRep N₁ N₂ B g)
    (hB : 0 ≤ B) {d₀ d₁ : ℕ} (ix : Fin d₀) (os : Fin d₁) {c : ℝ} (hc : |c| ≤ B) :
    ∃ D : Net2 d₀ d₁, D.n₁ ≤ N₁ ∧ D.n₂ ≤ N₂ ∧ D.Bdd B ∧ D.v = 0 ∧
      ∀ z i, D.eval z i = if i = os then g (c * z ix) else 0 := by
  obtain ⟨m, n, τ, w, b, o, hm, hn, hτ, hw, hb, ho, hrep⟩ := hg
  refine ⟨⟨m, n, fun _ k ↦ if k = ix then c else 0, τ, w, fun k ↦ -b k,
    fun i k ↦ if i = os then o k else 0, 0⟩, hm, hn, ?_, rfl, ?_⟩
  · refine ⟨fun l k ↦ ?_, hτ, hw, fun k ↦ by simpa using hb k, fun i k ↦ ?_,
      fun i ↦ by simpa using hB⟩
    · dsimp only; split_ifs <;> simp [hc, hB]
    · dsimp only; split_ifs <;> simp [ho, hB]
  · intro z i
    dsimp only [Net2.eval]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_neg_eq_add,
      Pi.zero_apply, zero_add]
    split_ifs
    · rw [hrep]
    · simp

private lemma sum_fin_succ_eq_sum_Icc (f : ℕ → ℝ) (m : ℕ) :
    ∑ l : Fin m, f (l + 1) = ∑ k ∈ Finset.Icc 1 m, f k := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_castSucc, Finset.sum_Icc_succ_top (by omega), ← ih]; simp

private lemma twoLayerRep_of_hinges {m n N₁ N₂ : ℕ} {B : ℝ} (hm : m ≤ N₁) (hn : n ≤ N₂)
    (τ : ℕ → ℝ) (s o : Fin n → ℝ) (V : Fin n → ℕ → ℝ)
    (hτ : ∀ k, 1 ≤ k → k ≤ m → |τ k| ≤ B) (hw : ∀ u k, |s u * hcoef m τ (V u) k| ≤ B)
    (hb : ∀ u, |s u * V u 1| ≤ B) (ho : ∀ u, |o u| ≤ B) :
    TwoLayerRep N₁ N₂ B (fun t ↦ ∑ u, o u * Real.relu (s u * hinge m τ (V u) t)) := by
  refine ⟨m, n, fun l ↦ τ (l + 1), fun u l ↦ s u * hcoef m τ (V u) (l + 1),
    fun u ↦ s u * V u 1, o, hm, hn, fun l ↦ hτ _ (by omega) (by omega), fun u l ↦ hw u _,
    hb, ho, fun t ↦ Finset.sum_congr rfl fun u _ ↦ ?_⟩
  congr 2
  rw [hinge, mul_add, add_comm, Finset.mul_sum]
  congr 1
  rw [← sum_fin_succ_eq_sum_Icc (fun k ↦ s u * (hcoef m τ (V u) k * Real.relu (t - τ k)))]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma abs_div_le_of {u w U c : ℝ} (hu : |u| ≤ U) (hc : 0 < c) (hw : c ≤ w) :
    |u / w| ≤ U / c := by
  rw [abs_div, abs_of_pos (hc.trans_le hw)]
  have hU : 0 ≤ U := (abs_nonneg u).trans hu
  calc |u| / w ≤ U / w := div_le_div_of_nonneg_right hu (hc.trans_le hw).le
    _ ≤ U / c := div_le_div_of_nonneg_left hU hc hw

/-! ### The two-layer construction of Lemma B.1 -/

/-- Hypotheses of Lemma B.1. -/
private structure C1Hyp (N : ℕ) (Y δ : ℝ) (x y : ℕ → ℝ) (g : ℝ → ℝ) : Prop where
  hN : 2 ≤ N
  hY : 0 < Y
  hδ : 0 < δ
  hx0 : 0 ≤ x 1
  hx1 : x (N ^ 2) ≤ 1
  hgap : ∀ i, 1 ≤ i → i < N ^ 2 → δ ≤ x (i + 1) - x i
  hy : ∀ i, 1 ≤ i → i ≤ N ^ 2 → |y i| ≤ Y
  hg : IsCPwLInterp (N ^ 2) x y g

/-- Boundary knots: `τ_{3q+1} = x_{qN+1}`, `τ_{3q+2} = x_{qN+N}`, `τ_{3q+3} = x_{qN+N} + δ/2`. -/
private def bknot (N : ℕ) (x : ℕ → ℝ) (δ : ℝ) (k : ℕ) : ℝ :=
  let q := (k - 1) / 3
  if (k - 1) % 3 = 0 then x (q * N + 1)
  else if (k - 1) % 3 = 1 then x (q * N + N) else x (q * N + N) + δ / 2

private lemma bknot_one (N : ℕ) (x : ℕ → ℝ) (δ : ℝ) (q : ℕ) :
    bknot N x δ (3 * q + 1) = x (q * N + 1) := by simp [bknot]

private lemma bknot_two (N : ℕ) (x : ℕ → ℝ) (δ : ℝ) (q : ℕ) :
    bknot N x δ (3 * q + 2) = x (q * N + N) := by simp [bknot, Nat.mul_add_div]

private lemma bknot_three (N : ℕ) (x : ℕ → ℝ) (δ : ℝ) (q : ℕ) :
    bknot N x δ (3 * q + 3) = x (q * N + N) + δ / 2 := by simp [bknot, Nat.mul_add_div]

/-- Positive (`σ = 1`) or negative (`σ = -1`) part of the slope jump at the knot `qN + j`. -/
private def jmp (N : ℕ) (x y : ℕ → ℝ) (σ : ℝ) (q j : ℕ) : ℝ :=
  max (σ * hcoef (N ^ 2) x y (q * N + j)) 0

/-- Values of `g_j^±` at the boundary knots. -/
private def gval (N : ℕ) (x y : ℕ → ℝ) (σ : ℝ) (j k : ℕ) : ℝ :=
  let q := (k - 1) / 3
  if (k - 1) % 3 = 0 then jmp N x y σ q j * (x (q * N + 1) - x (q * N + j))
  else if (k - 1) % 3 = 1 then jmp N x y σ q j * (x (q * N + N) - x (q * N + j)) else 0

private lemma gval_one (N : ℕ) (x y : ℕ → ℝ) (σ : ℝ) (j q : ℕ) :
    gval N x y σ j (3 * q + 1) = jmp N x y σ q j * (x (q * N + 1) - x (q * N + j)) := by
  simp [gval]

private lemma gval_two (N : ℕ) (x y : ℕ → ℝ) (σ : ℝ) (j q : ℕ) :
    gval N x y σ j (3 * q + 2) = jmp N x y σ q j * (x (q * N + N) - x (q * N + j)) := by
  simp [gval, Nat.mul_add_div]

private lemma gval_three (N : ℕ) (x y : ℕ → ℝ) (σ : ℝ) (j q : ℕ) :
    gval N x y σ j (3 * q + 3) = 0 := by simp [gval]

/-- The functions `g_j^±` (`σ = ±1`). -/
private def gfun (N : ℕ) (x y : ℕ → ℝ) (δ σ : ℝ) (j : ℕ) : ℝ → ℝ :=
  hinge (3 * N - 1) (bknot N x δ) (gval N x y σ j)

/-- The residual `h = f - ∑ⱼ (σ(g_j^+) - σ(g_j^-))`. -/
private def hres (N : ℕ) (x y : ℕ → ℝ) (δ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  g t - ∑ j ∈ Finset.Icc 2 (N - 1),
    (Real.relu (gfun N x y δ 1 j t) - Real.relu (gfun N x y δ (-1) j t))

private lemma qN_le {N q : ℕ} (hq : q < N) : q * N + N ≤ N ^ 2 := by nlinarith

private lemma sum_hcoef (m : ℕ) (τ v : ℕ → ℝ) (i : ℕ) :
    ∑ k ∈ Finset.Icc 1 i, hcoef m τ v k = slp m τ v i := by
  induction i with
  | zero => simp [slp]
  | succ i ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, hcoef, Nat.add_sub_cancel]; ring

private lemma slp_eq {m : ℕ} {τ v : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    slp m τ v k = (v (k + 1) - v k) / (τ (k + 1) - τ k) := by
  rw [slp, ite_eq_left ⟨hk, hkm⟩]

private lemma relu_jmp (a u : ℝ) :
    Real.relu (max (1 * a) 0 * u) - Real.relu (max (-1 * a) 0 * u) = a * Real.relu u := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 u with hu | hu
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), Real.relu_of_nonneg
      (by nlinarith), Real.relu_of_nonneg hu]; simp
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), Real.relu_of_nonpos
      (by nlinarith), Real.relu_of_nonpos hu]; simp
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), Real.relu_of_nonneg hu]
    simp only [zero_mul, neg_mul, one_mul]
    rw [Real.relu_of_nonneg (show 0 ≤ -(a * u) by nlinarith),
      Real.relu_of_nonneg (le_refl (0 : ℝ))]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), Real.relu_of_nonpos hu]
    simp only [zero_mul, neg_mul, one_mul]
    rw [Real.relu_of_nonpos (show -(a * u) ≤ 0 by nlinarith),
      Real.relu_of_nonneg (le_refl (0 : ℝ))]; ring

private lemma knot_cases {N k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ 3 * N - 1) :
    (∃ q, q < N ∧ k = 3 * q + 1) ∨ (∃ q, q < N ∧ k = 3 * q + 2) ∨
      ∃ q, q + 1 < N ∧ k = 3 * q + 3 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ k = 3 * q + r + 1 := ⟨(k - 1) / 3, (k - 1) % 3,
    Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · exact Or.inl ⟨q, by omega, rfl⟩
  · exact Or.inr (Or.inl ⟨q, by omega, rfl⟩)
  · exact Or.inr (Or.inr ⟨q, by omega, rfl⟩)

private lemma piece_cases {N k : ℕ} (hk : 1 ≤ k) (hkm : k < 3 * N - 1) :
    (∃ q, q < N ∧ k = 3 * q + 1) ∨ (∃ q, q + 1 < N ∧ k = 3 * q + 2) ∨
      ∃ q, q + 1 < N ∧ k = 3 * q + 3 := by
  rcases knot_cases hk hkm.le with h | ⟨q, _, rfl⟩ | h
  exacts [Or.inl h, Or.inr (Or.inl ⟨q, by omega, rfl⟩), Or.inr (Or.inr h)]

private lemma bknot_first (N : ℕ) (x : ℕ → ℝ) (δ : ℝ) : bknot N x δ 1 = x 1 := by
  simpa using bknot_one N x δ 0

private lemma bknot_last {N : ℕ} (hN : 1 ≤ N) (x : ℕ → ℝ) (δ : ℝ) :
    bknot N x δ (3 * N - 1) = x (N ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [show 3 * (n + 1) - 1 = 3 * n + 2 by omega, bknot_two]
  congr 1; ring

namespace C1Hyp

variable {N : ℕ} {Y δ : ℝ} {x y : ℕ → ℝ} {g : ℝ → ℝ}

private lemma four_le (H : C1Hyp N Y δ x y g) : 4 ≤ N ^ 2 := by nlinarith [H.hN]

private lemma sincr (H : C1Hyp N Y δ x y g) : SIncr (N ^ 2) x := fun k hk hkm ↦ by
  linarith [H.hgap k hk hkm, H.hδ]

private lemma mem01 (H : C1Hyp N Y δ x y g) {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ N ^ 2) :
    0 ≤ x k ∧ x k ≤ 1 :=
  ⟨H.hx0.trans (H.sincr.le le_rfl hk hkm), (H.sincr.le hk hkm le_rfl).trans H.hx1⟩

private lemma δ_le (H : C1Hyp N Y δ x y g) : δ ≤ 1 := by
  have h1 := H.hgap 1 le_rfl (by linarith [H.four_le])
  have h2 := H.mem01 (k := 2) (by norm_num) (by linarith [H.four_le])
  linarith [H.hx0]

private lemma slp_le (H : C1Hyp N Y δ x y g) (k : ℕ) : |slp (N ^ 2) x y k| ≤ 2 * (Y / δ) := by
  have hYδ : 0 ≤ 2 * (Y / δ) := by have := H.hY; have := H.hδ; positivity
  unfold slp
  split_ifs with h
  · have h1 := H.hy k h.1 h.2.le; have h2 := H.hy (k + 1) (by omega) h.2
    have h3 : |y (k + 1) - y k| ≤ 2 * Y := by linarith [abs_sub (y (k + 1)) (y k)]
    exact (abs_div_le_of h3 H.hδ (H.hgap k h.1 h.2)).trans (mul_div_assoc _ _ _).le
  · simpa using hYδ

private lemma hcoef_le (H : C1Hyp N Y δ x y g) (k : ℕ) :
    |hcoef (N ^ 2) x y k| ≤ 4 * (Y / δ) := by
  linarith [abs_hcoef_le H.slp_le k]

private lemma g_eq (H : C1Hyp N Y δ x y g) : g = hinge (N ^ 2) x y :=
  interp_eq_hinge (by linarith [H.four_le]) H.sincr H.hg

private lemma bsincr (H : C1Hyp N Y δ x y g) : SIncr (3 * N - 1) (bknot N x δ) := by
  intro k hk hkm
  have hN := H.hN
  rcases piece_cases hk hkm with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · rw [bknot_one, show 3 * q + 1 + 1 = 3 * q + 2 by ring, bknot_two]
    exact H.sincr.lt (by omega) (by omega) (qN_le hq)
  · rw [bknot_two, show 3 * q + 2 + 1 = 3 * q + 3 by ring, bknot_three]
    linarith [H.hδ]
  · rw [bknot_three, show 3 * q + 3 + 1 = 3 * (q + 1) + 1 by ring, bknot_one]
    have := H.hgap (q * N + N) (by omega) (by nlinarith)
    rw [show (q + 1) * N + 1 = q * N + N + 1 by ring]
    linarith [H.hδ]

private lemma jmp_le (H : C1Hyp N Y δ x y g) {σ : ℝ} (hσ : |σ| = 1) (q j : ℕ) :
    jmp N x y σ q j ≤ 4 * (Y / δ) := by
  have := H.hY; have := H.hδ
  refine max_le ((le_abs_self _).trans ?_) (by positivity)
  rw [abs_mul, hσ, one_mul]; exact H.hcoef_le _

private lemma gfun_isInterp (H : C1Hyp N Y δ x y g) (σ : ℝ) (j : ℕ) :
    IsCPwLInterp (3 * N - 1) (bknot N x δ) (gval N x y σ j) (gfun N x y δ σ j) :=
  hinge_isInterp (by have := H.hN; omega) H.bsincr

private lemma gfun_at (H : C1Hyp N Y δ x y g) (σ : ℝ) (j : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ 3 * N - 1) : gfun N x y δ σ j (bknot N x δ k) = gval N x y σ j k :=
  interp_val H.bsincr (H.gfun_isInterp σ j) hk hkm

private lemma gfun_group (H : C1Hyp N Y δ x y g) (σ : ℝ) {q : ℕ} (j : ℕ) (hq : q < N) {t : ℝ}
    (ht : t ∈ Set.Icc (x (q * N + 1)) (x (q * N + N))) :
    gfun N x y δ σ j t = jmp N x y σ q j * (t - x (q * N + j)) := by
  have hN := H.hN
  have hA := interp_affOn H.bsincr (H.gfun_isInterp σ j) (i := 3 * q + 1) (by omega)
    (by omega)
  have hv := H.gfun_at σ j (k := 3 * q + 1) (by omega) (by omega)
  rw [slp_eq (by omega) (by omega)] at hA
  rw [show 3 * q + 1 + 1 = 3 * q + 2 by ring, bknot_one, bknot_two, gval_one, gval_two] at hA
  rw [bknot_one, gval_one] at hv
  have hlt : x (q * N + 1) < x (q * N + N) := H.sincr.lt (by omega) (by omega) (qN_le hq)
  rw [hA t ht, hv]
  field_simp [sub_ne_zero.mpr hlt.ne']
  ring

private lemma hres_group (H : C1Hyp N Y δ x y g) {q : ℕ} (hq : q < N) {t : ℝ}
    (ht : t ∈ Set.Icc (x (q * N + 1)) (x (q * N + N))) :
    hres N x y δ g t = y 1 + ∑ k ∈ Finset.Icc 1 (N ^ 2) \ Finset.Icc (q * N + 2) (q * N + (N - 1)),
      hcoef (N ^ 2) x y k * Real.relu (t - x k) := by
  have hN := H.hN
  have hterm : ∀ j ∈ Finset.Icc 2 (N - 1),
      Real.relu (gfun N x y δ 1 j t) - Real.relu (gfun N x y δ (-1) j t) =
        hcoef (N ^ 2) x y (q * N + j) * Real.relu (t - x (q * N + j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [H.gfun_group 1 j hq ht, H.gfun_group (-1) j hq ht]
    exact relu_jmp _ _
  have hsum : ∑ j ∈ Finset.Icc 2 (N - 1),
      (Real.relu (gfun N x y δ 1 j t) - Real.relu (gfun N x y δ (-1) j t)) =
      ∑ k ∈ Finset.Icc (q * N + 2) (q * N + (N - 1)),
        hcoef (N ^ 2) x y k * Real.relu (t - x k) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.map_add_left_Icc, Finset.sum_map]
    rfl
  have hsub : Finset.Icc (q * N + 2) (q * N + (N - 1)) ⊆ Finset.Icc 1 (N ^ 2) := by
    have := qN_le hq
    exact Finset.Icc_subset_Icc (by omega) (by omega)
  rw [hres, hsum, congrFun H.g_eq t, hinge, ← Finset.sum_sdiff hsub]
  ring

private lemma hres_group_affOn (H : C1Hyp N Y δ x y g) {q : ℕ} (hq : q < N) :
    AffOn (hres N x y δ g) (x (q * N + 1)) (x (q * N + N)) (slp (N ^ 2) x y (q * N + 1)) := by
  have hN := H.hN
  have hle : x (q * N + 1) ≤ x (q * N + N) := H.sincr.le (by omega) (by omega) (qN_le hq)
  set rest := Finset.Icc 1 (N ^ 2) \ Finset.Icc (q * N + 2) (q * N + (N - 1)) with hrest
  have hA : AffOn (fun t ↦ y 1 + ∑ k ∈ rest, hcoef (N ^ 2) x y k * Real.relu (t - x k))
      (x (q * N + 1)) (x (q * N + N))
      (0 + ∑ k ∈ rest, hcoef (N ^ 2) x y k * (if k ≤ q * N + 1 then 1 else 0)) := by
    refine (affOn_const _ _ _).add (AffOn.sum _ fun k hk ↦ ?_)
    rw [hrest, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hk
    split_ifs with hkq
    · exact (affOn_relu_left (H.sincr.le hk.1.1 hkq (qN_le hq |>.trans' (by omega)))).const_mul _
    · refine (affOn_relu_right hle (H.sincr.le (by omega) (by omega) hk.1.2)).const_mul _
  have hslope : 0 + ∑ k ∈ rest, hcoef (N ^ 2) x y k * (if k ≤ q * N + 1 then 1 else 0) =
      slp (N ^ 2) x y (q * N + 1) := by
    rw [zero_add, ← sum_hcoef (N ^ 2) x y (q * N + 1)]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [hrest, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
    have := qN_le hq
    omega
  rw [hslope] at hA
  exact hA.congr hle fun t ht ↦ H.hres_group hq ht

private lemma gval_one_nonpos (H : C1Hyp N Y δ x y g) (σ : ℝ) {q j : ℕ} (hq : q < N)
    (hj : 1 ≤ j) (hjN : j ≤ N) : gval N x y σ j (3 * q + 1) ≤ 0 := by
  rw [gval_one]
  exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
    (sub_nonpos.2 (H.sincr.le (by omega) (by omega) ((qN_le hq).trans' (by omega))))

private lemma gval_two_nonneg (H : C1Hyp N Y δ x y g) (σ : ℝ) {q j : ℕ} (hq : q < N)
    (hj : 1 ≤ j) (hjN : j ≤ N) : 0 ≤ gval N x y σ j (3 * q + 2) := by
  rw [gval_two]
  exact mul_nonneg (le_max_right _ _)
    (sub_nonneg.2 (H.sincr.le (by omega) (by omega) (qN_le hq)))

private lemma hres_left (H : C1Hyp N Y δ x y g) (t : ℝ) (ht : t ≤ x 1) :
    hres N x y δ g t = y 1 := by
  have hN := H.hN
  rw [hres, H.hg.1 t ht, sub_eq_self]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hb : t ≤ bknot N x δ 1 := by rwa [bknot_first]
  rw [(H.gfun_isInterp 1 j).1 t hb, (H.gfun_isInterp (-1) j).1 t hb,
    Real.relu_of_nonpos (H.gval_one_nonpos 1 (q := 0) (by omega) (by omega) (by omega)),
    Real.relu_of_nonpos (H.gval_one_nonpos (-1) (q := 0) (by omega) (by omega) (by omega)),
    sub_self]

private lemma hres_right (H : C1Hyp N Y δ x y g) (t : ℝ) (ht : x (N ^ 2) ≤ t) :
    hres N x y δ g t = y (N ^ 2) - ∑ j ∈ Finset.Icc 2 (N - 1),
      (Real.relu (gval N x y 1 j (3 * N - 1)) - Real.relu (gval N x y (-1) j (3 * N - 1))) := by
  have hb : bknot N x δ (3 * N - 1) ≤ t := by rwa [bknot_last (by have := H.hN; omega)]
  rw [hres, H.hg.2.1 t ht]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(H.gfun_isInterp 1 j).2.1 t hb, (H.gfun_isInterp (-1) j).2.1 t hb]

private lemma g_affOn_last (H : C1Hyp N Y δ x y g) {q : ℕ} (hq : q + 1 < N) :
    AffOn g (x (q * N + N)) (x (q * N + N + 1)) (slp (N ^ 2) x y (q * N + N)) :=
  interp_affOn H.sincr H.hg (by omega) (by nlinarith)

private lemma hres_r1 (H : C1Hyp N Y δ x y g) {q : ℕ} (hq : q + 1 < N) :
    AffOn (hres N x y δ g) (x (q * N + N)) (x (q * N + N) + δ / 2)
      (slp (N ^ 2) x y (q * N + N) - ∑ j ∈ Finset.Icc 2 (N - 1),
        (slp (3 * N - 1) (bknot N x δ) (gval N x y 1 j) (3 * q + 2) -
          slp (3 * N - 1) (bknot N x δ) (gval N x y (-1) j) (3 * q + 2))) := by
  have hN := H.hN; have hδ := H.hδ
  have hgap := H.hgap (q * N + N) (by omega) (by nlinarith)
  have hg := (H.g_affOn_last hq).mono (b' := x (q * N + N) + δ / 2) le_rfl (by linarith)
    (by linarith)
  have hG : ∀ σ : ℝ, ∀ j ∈ Finset.Icc 2 (N - 1),
      AffOn (fun t ↦ Real.relu (gfun N x y δ σ j t)) (x (q * N + N)) (x (q * N + N) + δ / 2)
        (slp (3 * N - 1) (bknot N x δ) (gval N x y σ j) (3 * q + 2)) := by
    intro σ j hj
    rw [Finset.mem_Icc] at hj
    have h := interp_affOn H.bsincr (H.gfun_isInterp σ j) (i := 3 * q + 2) (by omega) (by omega)
    rw [show 3 * q + 2 + 1 = 3 * q + 3 by ring, bknot_two, bknot_three] at h
    refine h.relu_of_nonneg (by linarith) ?_ ?_
    · rw [← bknot_two N x δ q, H.gfun_at σ j (by omega) (by omega)]
      exact H.gval_two_nonneg σ (by omega) (by omega) (by omega)
    · rw [← bknot_three N x δ q, H.gfun_at σ j (by omega) (by omega), gval_three]
  exact hg.sub (AffOn.sum _ fun j hj ↦ (hG 1 j hj).sub (hG (-1) j hj))

private lemma hres_r2 (H : C1Hyp N Y δ x y g) {q : ℕ} (hq : q + 1 < N) :
    AffOn (hres N x y δ g) (x (q * N + N) + δ / 2) (x ((q + 1) * N + 1))
      (slp (N ^ 2) x y (q * N + N) - ∑ _j ∈ Finset.Icc 2 (N - 1), ((0 : ℝ) - 0)) := by
  have hN := H.hN; have hδ := H.hδ
  have hgap := H.hgap (q * N + N) (by omega) (by nlinarith)
  have hq1 : (q + 1) * N + 1 = q * N + N + 1 := by ring
  have hg := (H.g_affOn_last hq).mono (a' := x (q * N + N) + δ / 2) (b' := x (q * N + N + 1))
    (by linarith) le_rfl (by linarith)
  have hG : ∀ σ : ℝ, ∀ j ∈ Finset.Icc 2 (N - 1),
      AffOn (fun t ↦ Real.relu (gfun N x y δ σ j t)) (x (q * N + N) + δ / 2)
        (x (q * N + N + 1)) 0 := by
    intro σ j hj
    rw [Finset.mem_Icc] at hj
    have h := interp_affOn H.bsincr (H.gfun_isInterp σ j) (i := 3 * q + 3) (by omega) (by omega)
    rw [show 3 * q + 3 + 1 = 3 * (q + 1) + 1 by ring, bknot_three, bknot_one, hq1] at h
    refine h.relu_of_nonpos (by linarith) ?_ ?_
    · rw [← bknot_three N x δ q, H.gfun_at σ j (by omega) (by omega), gval_three]
    · rw [← hq1, ← bknot_one N x δ (q + 1), H.gfun_at σ j (by omega) (by omega)]
      exact H.gval_one_nonpos σ (by omega) (by omega) (by omega)
  rw [hq1]
  exact hg.sub (AffOn.sum _ fun j hj ↦ (hG 1 j hj).sub (hG (-1) j hj))

private lemma hres_isInterp (H : C1Hyp N Y δ x y g) :
    IsCPwLInterp (3 * N - 1) (bknot N x δ) (fun k ↦ hres N x y δ g (bknot N x δ k))
      (hres N x y δ g) := by
  have hN := H.hN
  refine isInterp_of_affOn H.bsincr (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun i hi him ↦ ?_)
  · rw [bknot_first] at ht ⊢
    rw [H.hres_left t ht, H.hres_left _ le_rfl]
  · rw [bknot_last (by omega)] at ht ⊢
    rw [H.hres_right t ht, H.hres_right _ le_rfl]
  · rcases piece_cases hi him with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [show 3 * q + 1 + 1 = 3 * q + 2 by ring, bknot_one, bknot_two]
      exact ⟨_, H.hres_group_affOn hq⟩
    · rw [show 3 * q + 2 + 1 = 3 * q + 3 by ring, bknot_two, bknot_three]
      exact ⟨_, H.hres_r1 hq⟩
    · rw [show 3 * q + 3 + 1 = 3 * (q + 1) + 1 by ring, bknot_three, bknot_one]
      exact ⟨_, H.hres_r2 hq⟩

private lemma hres_eq_hinge (H : C1Hyp N Y δ x y g) :
    hres N x y δ g = hinge (3 * N - 1) (bknot N x δ) (fun k ↦ hres N x y δ g (bknot N x δ k)) :=
  interp_eq_hinge (by have := H.hN; omega) H.bsincr H.hres_isInterp

private lemma Yδ (H : C1Hyp N Y δ x y g) : Y ≤ Y / δ ∧ Y / δ ≤ Y / δ ^ 2 := by
  have hδ := H.hδ; have h1 := H.δ_le; have hY := H.hY.le
  refine ⟨le_div_self hY hδ h1, div_le_div_of_nonneg_left hY (by positivity) ?_⟩
  nlinarith

private lemma xdiff (H : C1Hyp N Y δ x y g) {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ N ^ 2) (hb : 1 ≤ b)
    (hb' : b ≤ N ^ 2) : |x a - x b| ≤ 1 := by
  have h1 := H.mem01 ha ha'; have h2 := H.mem01 hb hb'
  rw [abs_le]; constructor <;> linarith

private lemma jmp_sub (N : ℕ) (x y : ℕ → ℝ) (q j : ℕ) :
    jmp N x y 1 q j - jmp N x y (-1) q j = hcoef (N ^ 2) x y (q * N + j) := by
  simp only [jmp, one_mul, neg_one_mul]
  rcases le_total 0 (hcoef (N ^ 2) x y (q * N + j)) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

private lemma gval_slp_le (H : C1Hyp N Y δ x y g) {σ : ℝ} (hσ : |σ| = 1) {j : ℕ} (hj : 1 ≤ j)
    (hjN : j ≤ N) (k : ℕ) :
    |slp (3 * N - 1) (bknot N x δ) (gval N x y σ j) k| ≤ 8 * (Y / δ ^ 2) := by
  have hN := H.hN; have hδ := H.hδ; have hYδ := H.Yδ; have hY := H.hY
  by_cases hk : 1 ≤ k ∧ k < 3 * N - 1
  swap
  · rw [slp, ite_eq_right hk, abs_zero]; positivity
  rw [slp_eq hk.1 hk.2]
  have hjm := H.jmp_le hσ
  have hj0 : ∀ q, 0 ≤ jmp N x y σ q j := fun q ↦ le_max_right _ _
  rcases piece_cases hk.1 hk.2 with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · rw [show 3 * q + 1 + 1 = 3 * q + 2 by ring, gval_two, gval_one, bknot_two, bknot_one]
    have hlt : x (q * N + 1) < x (q * N + N) := H.sincr.lt (by omega) (by omega) (qN_le hq)
    rw [show jmp N x y σ q j * (x (q * N + N) - x (q * N + j)) -
        jmp N x y σ q j * (x (q * N + 1) - x (q * N + j)) =
        jmp N x y σ q j * (x (q * N + N) - x (q * N + 1)) by ring,
      mul_div_assoc, div_self (sub_ne_zero.mpr hlt.ne'), mul_one, abs_of_nonneg (hj0 q)]
    linarith [hjm q j]
  · rw [show 3 * q + 2 + 1 = 3 * q + 3 by ring, gval_three, gval_two, bknot_three, bknot_two]
    have hd := H.xdiff (a := q * N + N) (b := q * N + j) (by omega) (qN_le (by omega))
      (by omega) (by have := qN_le (N := N) (q := q) (by omega); omega)
    have hu : |0 - jmp N x y σ q j * (x (q * N + N) - x (q * N + j))| ≤ 4 * (Y / δ) := by
      rw [zero_sub, abs_neg, abs_mul, abs_of_nonneg (hj0 q)]
      have := hjm q j
      have : jmp N x y σ q j * |x (q * N + N) - x (q * N + j)| ≤ jmp N x y σ q j * 1 :=
        mul_le_mul_of_nonneg_left hd (hj0 q)
      linarith
    refine (abs_div_le_of hu (half_pos hδ) (by linarith)).trans (le_of_eq ?_)
    field_simp; ring
  · rw [show 3 * q + 3 + 1 = 3 * (q + 1) + 1 by ring, gval_three, gval_one, bknot_three, bknot_one]
    have hq1 : (q + 1) * N + 1 = q * N + N + 1 := by ring
    have hgap := H.hgap (q * N + N) (by omega) (by nlinarith)
    have hd := H.xdiff (a := (q + 1) * N + 1) (b := (q + 1) * N + j) (by omega)
      (by rw [hq1]; nlinarith) (by omega) (by have := qN_le (N := N) (q := q + 1) hq; omega)
    have hu : |jmp N x y σ (q + 1) j * (x ((q + 1) * N + 1) - x ((q + 1) * N + j)) - 0| ≤
        4 * (Y / δ) := by
      rw [sub_zero, abs_mul, abs_of_nonneg (hj0 _)]
      have := hjm (q + 1) j
      have : jmp N x y σ (q + 1) j * |x ((q + 1) * N + 1) - x ((q + 1) * N + j)| ≤
          jmp N x y σ (q + 1) j * 1 := mul_le_mul_of_nonneg_left hd (hj0 _)
      linarith
    refine (abs_div_le_of hu (half_pos hδ) (by rw [hq1]; linarith)).trans (le_of_eq ?_)
    field_simp; ring

private lemma gslp_diff_le (H : C1Hyp N Y δ x y g) {q j : ℕ} (hq : q + 1 < N) (hj : 1 ≤ j)
    (hjN : j ≤ N) :
    |slp (3 * N - 1) (bknot N x δ) (gval N x y 1 j) (3 * q + 2) -
      slp (3 * N - 1) (bknot N x δ) (gval N x y (-1) j) (3 * q + 2)| ≤ 8 * (Y / δ ^ 2) := by
  have hN := H.hN; have hδ := H.hδ
  rw [slp_eq (by omega) (by omega), slp_eq (by omega) (by omega),
    show 3 * q + 2 + 1 = 3 * q + 3 by ring, gval_three, gval_three, gval_two, gval_two,
    bknot_three, bknot_two, div_sub_div_same]
  have hd := H.xdiff (a := q * N + N) (b := q * N + j) (by omega) (qN_le (by omega))
    (by omega) (by have := qN_le (N := N) (q := q) (by omega); omega)
  have hu : |0 - jmp N x y 1 q j * (x (q * N + N) - x (q * N + j)) -
      (0 - jmp N x y (-1) q j * (x (q * N + N) - x (q * N + j)))| ≤ 4 * (Y / δ) := by
    rw [show 0 - jmp N x y 1 q j * (x (q * N + N) - x (q * N + j)) -
        (0 - jmp N x y (-1) q j * (x (q * N + N) - x (q * N + j))) =
        -((jmp N x y 1 q j - jmp N x y (-1) q j) * (x (q * N + N) - x (q * N + j))) by ring,
      abs_neg, jmp_sub, abs_mul]
    have h1 := H.hcoef_le (q * N + j)
    have : |hcoef (N ^ 2) x y (q * N + j)| * |x (q * N + N) - x (q * N + j)| ≤
        |hcoef (N ^ 2) x y (q * N + j)| * 1 := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    linarith
  refine (abs_div_le_of hu (half_pos hδ) (by linarith)).trans (le_of_eq ?_)
  field_simp; ring

private lemma hres_slp_le (H : C1Hyp N Y δ x y g) (k : ℕ) :
    |slp (3 * N - 1) (bknot N x δ) (fun k ↦ hres N x y δ g (bknot N x δ k)) k| ≤
      8 * N * (Y / δ ^ 2) := by
  have hN := H.hN; have hδ := H.hδ; obtain ⟨hY1, hY2⟩ := H.Yδ; have hY := H.hY
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  by_cases hk : 1 ≤ k ∧ k < 3 * N - 1
  swap
  · rw [slp, ite_eq_right hk, abs_zero]; positivity
  rcases piece_cases hk.1 hk.2 with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · have hA := H.hres_group_affOn hq
    rw [← bknot_one N x δ q, ← bknot_two N x δ q, show 3 * q + 2 = 3 * q + 1 + 1 by ring] at hA
    rw [slp_of_affOn H.bsincr hk.1 hk.2 hA]
    have := H.slp_le (q * N + 1)
    nlinarith
  · have hA := H.hres_r1 hq
    rw [← bknot_three N x δ q, ← bknot_two N x δ q, show 3 * q + 3 = 3 * q + 2 + 1 by ring] at hA
    rw [slp_of_affOn H.bsincr hk.1 hk.2 hA]
    have h1 := H.slp_le (q * N + N)
    have h2 : |∑ j ∈ Finset.Icc 2 (N - 1),
        (slp (3 * N - 1) (bknot N x δ) (gval N x y 1 j) (3 * q + 2) -
          slp (3 * N - 1) (bknot N x δ) (gval N x y (-1) j) (3 * q + 2))| ≤
        ((N - 2 : ℕ) : ℝ) * (8 * (Y / δ ^ 2)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have := Finset.sum_le_card_nsmul (Finset.Icc 2 (N - 1)) (fun j ↦
        |slp (3 * N - 1) (bknot N x δ) (gval N x y 1 j) (3 * q + 2) -
          slp (3 * N - 1) (bknot N x δ) (gval N x y (-1) j) (3 * q + 2)|) (8 * (Y / δ ^ 2))
        (fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          exact H.gslp_diff_le hq (by omega) (by omega))
      rw [Nat.card_Icc, nsmul_eq_mul] at this
      convert this using 3
      omega
    rw [Nat.cast_sub (by omega)] at h2
    push_cast at h2
    have h3 := abs_sub (slp (N ^ 2) x y (q * N + N)) (∑ j ∈ Finset.Icc 2 (N - 1),
        (slp (3 * N - 1) (bknot N x δ) (gval N x y 1 j) (3 * q + 2) -
          slp (3 * N - 1) (bknot N x δ) (gval N x y (-1) j) (3 * q + 2)))
    nlinarith
  · have hA := H.hres_r2 hq
    rw [← bknot_three N x δ q, ← bknot_one N x δ (q + 1),
      show 3 * (q + 1) + 1 = 3 * q + 3 + 1 by ring] at hA
    rw [slp_of_affOn H.bsincr hk.1 hk.2 hA]
    have := H.slp_le (q * N + N)
    simp only [sub_self, Finset.sum_const_zero, sub_zero]
    nlinarith

private lemma bknot_abs_le (H : C1Hyp N Y δ x y g) {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ 3 * N - 1) :
    |bknot N x δ k| ≤ 1 := by
  have hN := H.hN; have hδ := H.hδ
  rw [abs_le]
  rcases knot_cases hk hkm with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · rw [bknot_one]
    have := H.mem01 (k := q * N + 1) (by omega) (by have := qN_le hq; omega)
    constructor <;> linarith
  · rw [bknot_two]
    have := H.mem01 (k := q * N + N) (by omega) (qN_le hq)
    constructor <;> linarith
  · rw [bknot_three]
    have h1 := H.mem01 (k := q * N + N) (by omega) (qN_le (by omega))
    have h2 := H.mem01 (k := q * N + N + 1) (by omega) (by nlinarith)
    have := H.hgap (q * N + N) (by omega) (by nlinarith)
    constructor <;> linarith

private lemma twoLayerRep (H : C1Hyp N Y δ x y g) :
    TwoLayerRep (3 * N - 1) (2 * N - 2) (max 1 (16 * N * Y / δ ^ 2)) g := by
  have hN := H.hN; have hδ := H.hδ; obtain ⟨hY1, hY2⟩ := H.Yδ; have hY := H.hY
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set B := max 1 (16 * N * Y / δ ^ 2) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB2 : 16 * N * (Y / δ ^ 2) ≤ B := by
    rw [show 16 * N * (Y / δ ^ 2) = 16 * N * Y / δ ^ 2 by ring]; exact le_max_right _ _
  have hBc : ∀ c : ℝ, c ≤ 16 → c * (Y / δ ^ 2) ≤ B := fun c hc ↦ by
    have h0 : 0 ≤ Y / δ ^ 2 := by positivity
    nlinarith
  set hv : ℕ → ℝ := fun k ↦ hres N x y δ g (bknot N x δ k) with hhv
  set VP : Fin (N - 1) → ℕ → ℝ := fun j ↦ if (j : ℕ) = 0 then hv else gval N x y 1 (j + 1)
    with hVP
  set VM : Fin (N - 1) → ℕ → ℝ := fun j ↦ if (j : ℕ) = 0 then hv else gval N x y (-1) (j + 1)
    with hVM
  set sM : Fin (N - 1) → ℝ := fun j ↦ if (j : ℕ) = 0 then -1 else 1 with hsM
  have hsM1 : ∀ j, |sM j| = 1 := fun j ↦ by simp only [hsM]; split_ifs <;> simp
  have hcoef_hv : ∀ k, |hcoef (3 * N - 1) (bknot N x δ) hv k| ≤ B := fun k ↦ by
    have := abs_hcoef_le H.hres_slp_le k
    linarith
  have hcoef_g : ∀ σ : ℝ, |σ| = 1 → ∀ j : Fin (N - 1), ∀ k,
      |hcoef (3 * N - 1) (bknot N x δ) (gval N x y σ (j + 1)) k| ≤ B := fun σ hσ j k ↦ by
    have := abs_hcoef_le (H.gval_slp_le hσ (j := j + 1) (by omega) (by omega)) k
    have := hBc 16 le_rfl
    linarith
  have hv1 : |hv 1| ≤ B := by
    simp only [hhv, bknot_first, H.hres_left _ le_rfl]
    have := H.hy 1 le_rfl (by nlinarith)
    have := hBc 1 (by norm_num)
    linarith
  have hg1 : ∀ σ : ℝ, |σ| = 1 → ∀ j : Fin (N - 1), |gval N x y σ (j + 1) 1| ≤ B := by
    intro σ hσ j
    have h := gval_one N x y σ (j + 1) 0
    simp only [mul_zero, zero_add, zero_mul] at h
    rw [h, abs_mul, abs_of_nonneg (le_max_right _ _)]
    have hd := H.xdiff (a := 1) (b := j + 1) le_rfl (by nlinarith) (by omega) (by
      have : (j : ℕ) + 1 ≤ N := by omega
      nlinarith)
    have h1 := H.jmp_le hσ 0 (j + 1)
    have h2 : jmp N x y σ 0 (j + 1) * |x 1 - x (j + 1)| ≤ jmp N x y σ 0 (j + 1) * 1 :=
      mul_le_mul_of_nonneg_left hd (le_max_right _ _)
    have := hBc 4 (by norm_num)
    linarith
  have key := twoLayerRep_of_hinges (m := 3 * N - 1) (n := (N - 1) + (N - 1))
    (N₁ := 3 * N - 1) (N₂ := 2 * N - 2) (B := B) le_rfl (by omega) (bknot N x δ)
    (Fin.append (fun _ ↦ 1) sM) (Fin.append (fun _ ↦ 1) (fun _ ↦ -1)) (Fin.append VP VM)
    (fun k hk hkm ↦ (H.bknot_abs_le hk hkm).trans hB1) ?_ ?_ ?_
  · convert key using 1
    funext t
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, one_mul, neg_one_mul]
    rw [← Finset.sum_add_distrib]
    set T : ℕ → ℝ := fun i ↦ if i = 0 then
        Real.relu (hres N x y δ g t) - Real.relu (-hres N x y δ g t)
      else Real.relu (gfun N x y δ 1 (i + 1) t) - Real.relu (gfun N x y δ (-1) (i + 1) t)
      with hTdef
    have hT : ∀ j : Fin (N - 1), Real.relu (hinge (3 * N - 1) (bknot N x δ) (VP j) t) +
        -Real.relu (sM j * hinge (3 * N - 1) (bknot N x δ) (VM j) t) = T j := by
      intro j
      simp only [hVP, hVM, hsM, hTdef]
      split_ifs
      · rw [hhv, ← H.hres_eq_hinge]; ring_nf
      · simp only [gfun]; ring_nf
    rw [Finset.sum_congr rfl (fun j _ ↦ hT j), Fin.sum_univ_eq_sum_range (fun i ↦ T i) (N - 1),
      show N - 1 = (N - 2) + 1 by omega, Finset.sum_range_succ']
    have hT0 : T 0 = hres N x y δ g t := by
      simp only [hTdef, ite_true]
      exact Real.relu_sub_relu_neg _
    have hsum : ∑ i ∈ Finset.range (N - 2), T (i + 1) = ∑ j ∈ Finset.Icc 2 (N - 1),
        (Real.relu (gfun N x y δ 1 j t) - Real.relu (gfun N x y δ (-1) j t)) := by
      rw [show Finset.Icc 2 (N - 1) = Finset.Ico 2 N by ext; simp; omega,
        Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hTdef, Nat.succ_ne_zero, ite_false]
      rw [show i + 1 + 1 = 2 + i by ring]
    rw [hsum, hT0, hres]
    ring
  · refine fun u k ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) u
    · simp only [Fin.append_left, one_mul, hVP]
      split_ifs <;> [exact hcoef_hv k; exact hcoef_g 1 (by simp) j k]
    · simp only [Fin.append_right, abs_mul, hsM1, one_mul, hVM]
      split_ifs <;> [exact hcoef_hv k; exact hcoef_g (-1) (by simp) j k]
  · refine fun u ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) u
    · simp only [Fin.append_left, one_mul, hVP]
      split_ifs <;> [exact hv1; exact hg1 1 (by simp) j]
    · simp only [Fin.append_right, abs_mul, hsM1, one_mul, hVM]
      split_ifs <;> [exact hv1; exact hg1 (-1) (by simp) j]
  · exact fun u ↦ Fin.addCases (fun j ↦ by simp [hB1])
      (fun j ↦ by simp only [Fin.append_right]; simp [hB1]) u

end C1Hyp

/-! ### Auxiliary facts for Proposition 4.1 -/

private lemma interp_abs_le {M : ℕ} {x y : ℕ → ℝ} {f : ℝ → ℝ} {Q : ℝ} (hM : 1 ≤ M)
    (hx : SIncr M x) (hf : IsCPwLInterp M x y f) (hy : ∀ i, 1 ≤ i → i ≤ M → |y i| ≤ Q)
    (t : ℝ) : |f t| ≤ Q := by
  rcases cover x hM t with h | h | ⟨i, hi, him, hit⟩
  · rw [hf.1 t h]; exact hy 1 le_rfl hM
  · rw [hf.2.1 t h]; exact hy M hM le_rfl
  · rw [hf.2.2 i hi him t hit]
    have hd : 0 < x (i + 1) - x i := sub_pos.2 (hx i hi him)
    set l := (t - x i) / (x (i + 1) - x i) with hl
    have hl0 : 0 ≤ l := div_nonneg (by linarith [hit.1]) hd.le
    have hl1 : l ≤ 1 := (div_le_one hd).2 (by linarith [hit.2])
    rw [div_mul_eq_mul_div, mul_div_assoc, ← hl]
    have h1 := abs_le.1 (hy i hi him.le)
    have h2 := abs_le.1 (hy (i + 1) (by omega) him)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hl0 (sub_nonneg.2 (h2.1)),
      mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 h1.1), mul_nonneg hl0 (sub_nonneg.2 h2.2),
      mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 h1.2)]

private lemma interp_scale {M : ℕ} {x y : ℕ → ℝ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : IsCPwLInterp M x y f) :
    IsCPwLInterp M (fun i ↦ c * x i) y (fun u ↦ f (u / c)) := by
  refine ⟨fun t ht ↦ hf.1 _ ?_, fun t ht ↦ hf.2.1 _ ?_, fun i hi him t ht ↦ ?_⟩
  · rw [div_le_iff₀ hc]; linarith
  · rw [le_div_iff₀ hc]; linarith
  · have ht' : t / c ∈ Set.Icc (x i) (x (i + 1)) :=
      ⟨by rw [le_div_iff₀ hc]; linarith [ht.1], by rw [div_le_iff₀ hc]; linarith [ht.2]⟩
    dsimp only
    rw [hf.2.2 i hi him _ ht']
    rcases eq_or_ne (x (i + 1) - x i) 0 with h | h
    · rw [h, show c * x (i + 1) - c * x i = c * (x (i + 1) - x i) by ring, h]; simp
    · rw [show c * x (i + 1) - c * x i = c * (x (i + 1) - x i) by ring]
      field_simp

private lemma clip_telescope (f : ℝ → ℝ) (t : ℕ → ℝ) (ht : Monotone t) (u : ℝ) (K : ℕ) :
    ∑ ℓ ∈ Finset.range K, (f (clip (t ℓ) (t (ℓ + 1)) u) - f (t ℓ)) =
      f (clip (t 0) (t K) u) - f (t 0) := by
  induction K with
  | zero => simp [clip]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have h0K : t 0 ≤ t K := ht (Nat.zero_le K)
    have hKK : t K ≤ t (K + 1) := ht (Nat.le_succ K)
    rcases le_total u (t K) with hu | hu
    · have e1 : clip (t K) (t (K + 1)) u = t K := by
        simp only [clip]; rw [max_eq_right hu, min_eq_left hKK]
      have e2 : clip (t 0) (t K) u = clip (t 0) (t (K + 1)) u := by
        simp only [clip]
        rw [min_eq_left (max_le hu h0K), min_eq_left (max_le (hu.trans hKK) (h0K.trans hKK))]
      rw [e1, e2]; ring
    · have e1 : clip (t 0) (t K) u = t K := by
        simp only [clip]; rw [max_eq_left (h0K.trans hu), min_eq_right hu]
      have e2 : clip (t K) (t (K + 1)) u = clip (t 0) (t (K + 1)) u := by
        simp only [clip]; rw [max_eq_left hu, max_eq_left (h0K.trans hu)]
      rw [e1, e2]; ring

private lemma interp_clip {M : ℕ} {x y : ℕ → ℝ} {f : ℝ → ℝ} (hM : 1 ≤ M) (hx : SIncr M x)
    (hf : IsCPwLInterp M x y f) (u : ℝ) : f (clip (x 1) (x M) u) = f u := by
  have h1M := hx.le le_rfl hM le_rfl
  simp only [clip]
  rcases le_total u (x 1) with hu | hu
  · rw [max_eq_right hu, min_eq_left h1M, hf.1 _ hu, hf.1 _ le_rfl]
  · rw [max_eq_left hu]
    rcases le_total u (x M) with hu' | hu'
    · rw [min_eq_left hu']
    · rw [min_eq_right hu', hf.2.1 _ hu', hf.2.1 _ le_rfl]

private lemma clip_of_mem {lo hi t : ℝ} (h1 : lo ≤ t) (h2 : t ≤ hi) : clip lo hi t = t := by
  simp only [clip]; rw [max_eq_left h1, min_eq_left h2]

private lemma clip_of_le {lo hi t : ℝ} (hlh : lo ≤ hi) (h : t ≤ lo) : clip lo hi t = lo := by
  simp only [clip]; rw [max_eq_right h, min_eq_left hlh]

private lemma clip_of_ge {lo hi t : ℝ} (hlh : lo ≤ hi) (h : hi ≤ t) : clip lo hi t = hi := by
  simp only [clip]; rw [max_eq_left (hlh.trans h), min_eq_right h]

/-- Knots of a padded block: `x_a, …, x_b` followed by `x_b + ε, x_b + 2ε, …`. -/
private def padKnots (x : ℕ → ℝ) (a b : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  if k ≤ b - a + 1 then x (a + k - 1) else x b + ((k - (b - a + 1) : ℕ) : ℝ) * ε

private lemma padKnots_of_le {x : ℕ → ℝ} {a b : ℕ} {ε : ℝ} {k : ℕ} (hkm : k ≤ b - a + 1) :
    padKnots x a b ε k = x (a + k - 1) := by
  rw [padKnots, ite_eq_left hkm]

private lemma padKnots_of_ge {x : ℕ → ℝ} {a b : ℕ} {ε : ℝ} (hab : a ≤ b) {k : ℕ}
    (hk : b - a + 1 ≤ k) : padKnots x a b ε k = x b + ((k - (b - a + 1) : ℕ) : ℝ) * ε := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · rw [padKnots_of_le le_rfl, show a + (b - a + 1) - 1 = b by omega]; simp
  · rw [padKnots, ite_eq_right (by omega)]

/-- The block increment `(f(clip_{[x_a, x_b]} u) - f(x_a)) / A`. -/
private def blk (f : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) (A u : ℝ) : ℝ :=
  (f (clip (x a) (x b) u) - f (x a)) / A

private lemma padKnots_gap {x : ℕ → ℝ} {a b : ℕ} {ε : ℝ} (hab : a ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    (k + 1 ≤ b - a + 1 → padKnots x a b ε (k + 1) - padKnots x a b ε k =
      x (a + k - 1 + 1) - x (a + k - 1)) ∧
    (b - a + 1 ≤ k → padKnots x a b ε (k + 1) - padKnots x a b ε k = ε) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [padKnots_of_le h, padKnots_of_le (by omega), show a + (k + 1) - 1 = a + k - 1 + 1 by omega]
  · rw [padKnots_of_ge hab (by omega), padKnots_of_ge hab h,
      show k + 1 - (b - a + 1) = (k - (b - a + 1)) + 1 by omega]
    push_cast; ring

private lemma blk_isInterp {M n : ℕ} {x y : ℕ → ℝ} {f : ℝ → ℝ} (hx : SIncr M x)
    (hf : IsCPwLInterp M x y f) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbM : b ≤ M)
    (hn : b - a + 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    SIncr n (padKnots x a b ε) ∧ IsCPwLInterp n (padKnots x a b ε)
      (fun k ↦ blk f x a b A (padKnots x a b ε k)) (blk f x a b A) := by
  have hxab : x a ≤ x b := hx.le ha hab hbM
  have hsincr : SIncr n (padKnots x a b ε) := by
    intro k hk hkn
    obtain ⟨g1, g2⟩ := padKnots_gap (x := x) (ε := ε) hab hk
    rcases le_or_gt (k + 1) (b - a + 1) with h | h
    · have := g1 h
      have := hx (a + k - 1) (by omega) (by omega)
      linarith
    · have := g2 (by omega); linarith
  have hge : ∀ k, b - a + 1 ≤ k → x b ≤ padKnots x a b ε k := fun k hk ↦ by
    rw [padKnots_of_ge hab hk]
    have : (0 : ℝ) ≤ ((k - (b - a + 1) : ℕ) : ℝ) * ε := by positivity
    linarith
  have h1 : padKnots x a b ε 1 = x a := by rw [padKnots_of_le (by omega)]; congr 1
  refine ⟨hsincr, isInterp_of_affOn hsincr (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun k hk hkn ↦ ?_)⟩
  · rw [h1] at ht ⊢
    simp only [blk]
    rw [clip_of_le hxab ht, clip_of_le hxab le_rfl]
  · have hb := (hge n hn).trans ht
    simp only [blk]
    rw [clip_of_ge hxab hb, clip_of_ge hxab (hge n hn)]
  · rcases le_or_gt (k + 1) (b - a + 1) with h | h
    · have hl : padKnots x a b ε k = x (a + k - 1) := padKnots_of_le (by omega)
      have hr : padKnots x a b ε (k + 1) = x (a + k - 1 + 1) := by
        rw [padKnots_of_le h]; congr 1; omega
      rw [hl, hr]
      have hA := interp_affOn hx hf (i := a + k - 1) (by omega) (by omega)
      have hlo : x a ≤ x (a + k - 1) := hx.le ha (by omega) (by omega)
      have hhi : x (a + k - 1 + 1) ≤ x b := hx.le (by omega) (by omega) hbM
      refine ⟨_, ((hA.sub (affOn_const (f (x a)) _ _)).const_mul A⁻¹).congr
        (hx.le (by omega) (by omega) (by omega)) fun t ht ↦ ?_⟩
      simp only [blk]
      rw [clip_of_mem (hlo.trans ht.1) (ht.2.trans hhi), div_eq_inv_mul]
    · refine ⟨0, (affOn_const (blk f x a b A (padKnots x a b ε k)) _ _).congr
        (hsincr k hk hkn).le fun t ht ↦ ?_⟩
      have hb := (hge k (by omega)).trans ht.1
      simp only [blk]
      rw [clip_of_ge hxab hb, clip_of_ge hxab (hge k (by omega))]

private lemma blk_twoLayerRep {N M : ℕ} (hN : 2 ≤ N) {x y : ℕ → ℝ} {f : ℝ → ℝ} {Q : ℝ}
    (hQ : 1 ≤ Q) (hM : 1 ≤ M) (hx0 : 0 ≤ x 1) (hxM : x M ≤ 1 / 2)
    (hgap : ∀ i, 1 ≤ i → i < M → 1 / (2 * Q ^ 2) ≤ x (i + 1) - x i)
    (hy : ∀ i, 1 ≤ i → i ≤ M → |y i| ≤ Q) (hf : IsCPwLInterp M x y f)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbM : b ≤ M) (hn : b - a + 1 ≤ N ^ 2) :
    TwoLayerRep (3 * N - 1) (2 * N - 2) 1 (blk f x a b (128 * N ^ 5 * Q ^ 5)) := by
  set A : ℝ := 128 * N ^ 5 * Q ^ 5 with hA
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hQ0 : 0 < Q := by linarith
  have hA0 : 0 < A := by positivity
  set ε : ℝ := 1 / (2 * N ^ 2) with hε
  set δ : ℝ := 1 / (2 * N ^ 2 * Q ^ 2) with hδ
  have hε0 : 0 < ε := by positivity
  have hδ0 : 0 < δ := by positivity
  have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
  have hN2 : (4 : ℝ) ≤ N ^ 2 := by nlinarith
  have hδε : δ ≤ ε := by rw [hδ, hε]; apply one_div_le_one_div_of_le (by positivity); nlinarith
  have hδγ : δ ≤ 1 / (2 * Q ^ 2) := by
    rw [hδ]; apply one_div_le_one_div_of_le (by positivity); nlinarith
  have hx : SIncr M x := fun i hi him ↦ by
    have := hgap i hi him
    have : 0 < 1 / (2 * Q ^ 2) := by positivity
    linarith
  obtain ⟨hs, hI⟩ := blk_isInterp hx hf ha hab hbM hn hε0 A
  have H : C1Hyp N (2 * Q / A) δ (padKnots x a b ε)
      (fun k ↦ blk f x a b A (padKnots x a b ε k)) (blk f x a b A) := by
    refine ⟨hN, by positivity, hδ0, ?_, ?_, fun k hk hkn ↦ ?_, fun k _ _ ↦ ?_, hI⟩
    · rw [padKnots_of_le (by omega), show a + 1 - 1 = a by omega]
      exact hx0.trans (hx.le le_rfl ha (hab.trans hbM))
    · rw [padKnots_of_ge hab hn]
      have hb : x b ≤ 1 / 2 := (hx.le (ha.trans hab) hbM le_rfl).trans hxM
      have hc : ((N ^ 2 - (b - a + 1) : ℕ) : ℝ) ≤ N ^ 2 := by exact_mod_cast Nat.sub_le _ _
      have : ((N ^ 2 - (b - a + 1) : ℕ) : ℝ) * ε ≤ N ^ 2 * ε := mul_le_mul_of_nonneg_right hc hε0.le
      have : (N : ℝ) ^ 2 * ε = 1 / 2 := by rw [hε]; field_simp
      linarith
    · obtain ⟨g1, g2⟩ := padKnots_gap (x := x) (ε := ε) hab hk
      rcases le_or_gt (k + 1) (b - a + 1) with h | h
      · rw [g1 h]; exact hδγ.trans (hgap _ (by omega) (by omega))
      · rw [g2 (by omega)]; exact hδε
    · simp only [blk]
      rw [abs_div, abs_of_pos hA0]
      apply div_le_div_of_nonneg_right _ hA0.le
      have h1 := interp_abs_le hM hx hf hy (clip (x a) (x b) (padKnots x a b ε k))
      have h2 := interp_abs_le hM hx hf hy (x a)
      have := abs_sub (f (clip (x a) (x b) (padKnots x a b ε k))) (f (x a))
      linarith
  have key := H.twoLayerRep
  have h16 : 16 * (N : ℝ) * (2 * Q / A) / δ ^ 2 = 1 := by rw [hA, hδ]; field_simp; ring
  rwa [h16, max_self] at key

/-! ### Stacking blocks (proof of Proposition 4.1) -/

private lemma fin_one_fun (v : Fin 1 → ℝ) : v = fun _ ↦ v 0 := by
  funext i; rw [Fin.fin_one_eq_zero i]

private lemma chain_net {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (F : ℕ → ℝ → ℝ)
    (hF : ∀ ℓ < K, TwoLayerRep (3 * N - 1) (2 * N - 2) 1 (F ℓ))
    (hFσ : ∀ ℓ < K, ∀ u, F ℓ (Real.relu u) = F ℓ u) {c κ : ℝ} (hc : |c| ≤ 1) (hκ : |κ| ≤ 1) :
    ∃ φ ∈ fnnClass 1 1 (4 * N) (3 * K - 1) 1,
      ∀ t, φ (fun _ ↦ t) 0 = κ + ∑ ℓ ∈ Finset.range K, F ℓ (c * t) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  -- prefixes `t ↦ (σ(c t), κ + ∑_{ℓ < j} F ℓ (c t))`
  have hpre : ∀ j, 1 ≤ j → j < K → ∃ φ ∈ fnnClass 1 2 (4 * N) (3 * j - 1) 1, ∀ t,
      φ (fun _ ↦ t) 0 = Real.relu (c * t) ∧
        φ (fun _ ↦ t) 1 = κ + ∑ ℓ ∈ Finset.range j, F ℓ (c * t) := by
    intro j hj hjK
    induction j, hj using Nat.le_induction with
    | base =>
      obtain ⟨D, h1, h2, hB, hv, hD⟩ := (hF 0 (by omega)).net h01 (0 : Fin 1) (1 : Fin 2) hc
      let E : Net2 1 2 := D.add ((carryX 0 0 c).add (constNet 1 κ))
      have hE : ∀ z i, E.eval z i = (if i = 1 then F 0 (c * z 0) else 0) +
          ((if i = 0 then Real.relu (c * z 0) else 0) + (if i = 1 then κ else 0)) := by
        intro z i
        simp only [E, Net2.eval_add, Pi.add_apply, hD, carryX_eval, constNet_eval]
      refine ⟨E.eval, E.mem_fnnClass (by simp only [E, Net2.add, carryX, constNet]; omega)
        (by simp only [E, Net2.add, carryX, constNet]; omega)
        (Net2.bdd_add h01 hB (Net2.bdd_add h01 (carryX_bdd 0 0 le_rfl hc)
          (constNet_bdd 1 h01 hκ) fun i ↦ ?_) fun i ↦ ?_), fun t ↦ ?_⟩
      · simp only [carryX, constNet, zero_add]; split_ifs <;> simp [hκ]
      · simp only [hv, Net2.add, carryX, constNet, Pi.add_apply, Pi.zero_apply, zero_add]
        split_ifs <;> simp [hκ]
      · simp [hE]; ring
    | succ j hj ih =>
      obtain ⟨φ, hφ, hφt⟩ := ih (by omega)
      obtain ⟨D, h1, h2, hB, hv, hD⟩ := (hF j (by omega)).net h01 (0 : Fin 2) (1 : Fin 2)
        (c := 1) (by simp)
      let E : Net2 2 2 := D.add ((carryX 0 0 1).add (carryS 1 1))
      have hE : ∀ z i, E.eval z i = (if i = 1 then F j (1 * z 0) else 0) +
          ((if i = 0 then Real.relu (1 * z 0) else 0) + (if i = 1 then z 1 else 0)) := by
        intro z i
        simp only [E, Net2.eval_add, Pi.add_apply, hD, carryX_eval, carryS_eval]
      have hEm : E.eval ∈ fnnClass 2 2 (4 * N) 2 1 :=
        E.mem_fnnClass (by simp only [E, Net2.add, carryX, carryS]; omega)
          (by simp only [E, Net2.add, carryX, carryS]; omega)
          (Net2.bdd_add h01 hB (Net2.bdd_add h01 (carryX_bdd 0 0 le_rfl (by simp))
            (carryS_bdd 1 1 le_rfl) fun i ↦ by simp [carryX, carryS])
            fun i ↦ by simp [hv, Net2.add, carryX, carryS])
      have hc : E.eval ∘ φ ∈ fnnClass 1 2 (4 * N) (3 * (j + 1) - 1) 1 := by
        have := fnnClass_comp le_rfl le_rfl hφ hEm
        rw [show 3 * j - 1 + 2 + 1 = 3 * (j + 1) - 1 by omega, max_self] at this
        exact fnnClass_mono_WB (by omega) (max_self (1 : ℝ)).le this
      refine ⟨_, hc, fun t ↦ ?_⟩
      obtain ⟨ht0, ht1⟩ := hφt t
      simp only [Function.comp, hE, ht0, ht1, one_mul]
      refine ⟨by simp [Real.relu_of_nonneg (Real.relu_nonneg _)], ?_⟩
      simp [Finset.sum_range_succ, hFσ j (by omega)]
      ring
  rcases eq_or_lt_of_le hK with rfl | hK2
  · obtain ⟨D, h1, h2, hB, hv, hD⟩ := (hF 0 (by omega)).net h01 (0 : Fin 1) (0 : Fin 1) hc
    let E : Net2 1 1 := D.add (constNet 0 κ)
    refine ⟨E.eval, E.mem_fnnClass (by simp only [E, Net2.add, constNet]; omega)
      (by simp only [E, Net2.add, constNet]; omega)
      (Net2.bdd_add h01 hB (constNet_bdd 0 h01 hκ) fun i ↦ ?_), fun t ↦ ?_⟩
    · simp only [hv, constNet, Pi.zero_apply, zero_add]
      split_ifs <;> simp [hκ]
    · simp only [E, Net2.eval_add, Pi.add_apply, hD, constNet_eval]
      simp; ring
  · obtain ⟨φ, hφ, hφt⟩ := hpre (K - 1) (by omega) (by omega)
    obtain ⟨D, h1, h2, hB, hv, hD⟩ := (hF (K - 1) (by omega)).net h01 (0 : Fin 2) (0 : Fin 1)
      (c := 1) (by simp)
    let E : Net2 2 1 := D.add (carryS 1 0)
    have hEm : E.eval ∈ fnnClass 2 1 (4 * N) 2 1 :=
      E.mem_fnnClass (by simp only [E, Net2.add, carryS]; omega)
        (by simp only [E, Net2.add, carryS]; omega)
        (Net2.bdd_add h01 hB (carryS_bdd 1 0 le_rfl) fun i ↦ by simp [hv, carryS])
    have hc : E.eval ∘ φ ∈ fnnClass 1 1 (4 * N) (3 * K - 1) 1 := by
      have := fnnClass_comp le_rfl le_rfl hφ hEm
      rw [show 3 * (K - 1) - 1 + 2 + 1 = 3 * K - 1 by omega, max_self] at this
      exact fnnClass_mono_WB (by omega) (max_self (1 : ℝ)).le this
    refine ⟨_, hc, fun t ↦ ?_⟩
    obtain ⟨ht0, ht1⟩ := hφt t
    simp only [Function.comp, E, Net2.eval_add, Pi.add_apply, hD, carryS_eval, ht0, ht1,
      one_mul]
    rw [show K = K - 1 + 1 by omega, Finset.sum_range_succ, Nat.add_sub_cancel,
      hFσ (K - 1) (by omega)]
    simp; ring

private lemma logb_amp_le {N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) {p : ℝ} (hp : 0 < p) :
    ⌈Real.logb N (128 * N ^ 5 * (((N * L : ℕ) : ℝ) ^ p) ^ 5)⌉₊ ≤ 12 + ⌈5 * p⌉₊ * L := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set P : ℝ := ((N * L : ℕ) : ℝ) with hP
  have hP0 : 0 ≤ P := Nat.cast_nonneg _
  have hPle : P ≤ (N : ℝ) ^ L := by rw [hP]; exact_mod_cast Nat.mul_le_pow (by omega) L
  rw [Nat.ceil_le, Real.logb_le_iff_le_rpow (by linarith) (by positivity)]
  push_cast
  rw [Real.rpow_add hN0, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : 128 * (N : ℝ) ^ 5 ≤ (N : ℝ) ^ 12 := by
    rw [show (N : ℝ) ^ 12 = N ^ 7 * N ^ 5 by ring]
    gcongr; linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hNr 7]
  have h2 : (P ^ p) ^ 5 ≤ (N : ℝ) ^ ((⌈5 * p⌉₊ : ℝ) * L) := by
    rw [← Real.rpow_mul_natCast hP0 p 5]
    calc P ^ (p * (5 : ℕ)) ≤ ((N : ℝ) ^ L) ^ (p * (5 : ℕ)) :=
          Real.rpow_le_rpow hP0 hPle (by positivity)
      _ = (N : ℝ) ^ ((L : ℝ) * (p * (5 : ℕ))) := (Real.rpow_natCast_mul hN0.le L _).symm
      _ ≤ (N : ℝ) ^ ((⌈5 * p⌉₊ : ℝ) * L) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        have := Nat.le_ceil (5 * p)
        have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
        push_cast
        nlinarith
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- Lemma B.1 (two-layer interpolation): for `N ≥ 2`, the CPwL interpolant through `N²`
points `0 ≤ x₁ < ⋯ < x_{N²} ≤ 1` with values in `[-Y, Y]` and consecutive gaps at least
`δ > 0` lies in `𝓕_{1,1}(3N, 2, max {1, 16 N Y δ⁻²})`. (The paper takes `δ` to be the
minimal gap; any positive lower bound on the gaps gives a larger, hence weaker, class.) -/
theorem cpwlInterp_mem_twoLayer {N : ℕ} (hN : 2 ≤ N) {Y δ : ℝ} (hY : 0 < Y) (hδ : 0 < δ)
    {x y : ℕ → ℝ} (hx0 : 0 ≤ x 1) (hx1 : x (N ^ 2) ≤ 1)
    (hgap : ∀ i, 1 ≤ i → i < N ^ 2 → δ ≤ x (i + 1) - x i)
    (hy : ∀ i, 1 ≤ i → i ≤ N ^ 2 → |y i| ≤ Y)
    {g : ℝ → ℝ} (hg : IsCPwLInterp (N ^ 2) x y g) :
    g ∈ scalarFnnClass (3 * N) 2 (max 1 (16 * N * Y / δ ^ 2)) := by
  have H : C1Hyp N Y δ x y g := ⟨hN, hY, hδ, hx0, hx1, hgap, hy, hg⟩
  have hB1 : (1 : ℝ) ≤ max 1 (16 * N * Y / δ ^ 2) := le_max_left _ _
  obtain ⟨D, h1, h2, hB, -, hD⟩ := H.twoLayerRep.net (zero_le_one.trans hB1) (0 : Fin 1)
    (0 : Fin 1) (c := 1) (by simp [hB1])
  refine ⟨D.eval, D.mem_fnnClass (by omega) (by omega) hB, fun t ↦ ?_⟩
  simp [hD]

/-- Proposition 4.1 (piecewise-linear interpolation): for `p > 0`, `N ≥ 2`, `L ≥ 1`,
`1 ≤ M ≤ N²L`, knots `0 ≤ x₁ < ⋯ < x_M ≤ (NL)^p` with gaps at least `(NL)^{-p}`, and values
`|yᵢ| ≤ (NL)^p`, the CPwL interpolant lies in `𝓕_{1,1}(4N, (⌈5p⌉ + 18) L, N)`. -/
theorem cpwlInterp_mem {p : ℝ} (hp : 0 < p) {N L M : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L)
    (hM₁ : 1 ≤ M) (hM : M ≤ N ^ 2 * L) {x y : ℕ → ℝ}
    (hx0 : 0 ≤ x 1) (hxM : x M ≤ ((N * L : ℕ) : ℝ) ^ p)
    (hgap : ∀ i, 1 ≤ i → i < M → ((N * L : ℕ) : ℝ) ^ (-p) ≤ x (i + 1) - x i)
    (hy : ∀ i, 1 ≤ i → i ≤ M → |y i| ≤ ((N * L : ℕ) : ℝ) ^ p)
    {g : ℝ → ℝ} (hg : IsCPwLInterp M x y g) :
    g ∈ scalarFnnClass (4 * N) ((⌈5 * p⌉₊ + 18) * L) N := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set P : ℝ := ((N * L : ℕ) : ℝ) with hPdef
  have hP0 : 0 ≤ P := Nat.cast_nonneg _
  have hP1 : 1 ≤ P := by rw [hPdef]; exact_mod_cast (show 1 ≤ N * L by nlinarith)
  set Q : ℝ := P ^ p with hQdef
  have hQ : 1 ≤ Q := Real.one_le_rpow hP1 hp.le
  have hQ0 : 0 < Q := by linarith
  have hgap' : ∀ i, 1 ≤ i → i < M → Q⁻¹ ≤ x (i + 1) - x i := fun i hi him ↦ by
    rw [hQdef, ← Real.rpow_neg hP0]; exact hgap i hi him
  -- rescaling to `[0, 1/2]`
  set S : ℝ := max 1 (x M) with hS
  have hS1 : 1 ≤ S := le_max_left _ _
  have hSQ : S ≤ Q := max_le hQ hxM
  set c : ℝ := 1 / (2 * S) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : |c| ≤ 1 := by rw [abs_of_pos hc0, hc, div_le_one (by positivity)]; linarith
  set x' : ℕ → ℝ := fun i ↦ c * x i with hx'
  set f' : ℝ → ℝ := fun u ↦ g (u / c) with hf'
  have hf'I : IsCPwLInterp M x' y f' := interp_scale hc0 hg
  have hgf : ∀ t, g t = f' (c * t) := fun t ↦ by simp only [hf']; congr 1; field_simp
  have hx'0 : 0 ≤ x' 1 := mul_nonneg hc0.le hx0
  have hx'M : x' M ≤ 1 / 2 := by
    simp only [hx', hc]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have := le_max_right 1 (x M); linarith
  have hx'gap : ∀ i, 1 ≤ i → i < M → 1 / (2 * Q ^ 2) ≤ x' (i + 1) - x' i := by
    intro i hi him
    simp only [hx']
    rw [← mul_sub]
    have h1 := hgap' i hi him
    calc 1 / (2 * Q ^ 2) ≤ c * Q⁻¹ := by rw [hc]; field_simp; nlinarith
      _ ≤ c * (x (i + 1) - x i) := mul_le_mul_of_nonneg_left h1 hc0.le
  have hx's : SIncr M x' := fun i hi him ↦ by
    have := hx'gap i hi him
    have : 0 < 1 / (2 * Q ^ 2) := by positivity
    linarith
  -- blocks of at most `N²` knots
  set n2 := N ^ 2 - 1 with hn2
  have h4 : 4 ≤ N ^ 2 := by nlinarith
  have hN2 : N ^ 2 = n2 + 1 := by omega
  have hn23 : 3 ≤ n2 := by omega
  set K := 2 * L - 1 with hK
  have hK1 : 1 ≤ K := by omega
  set bnd : ℕ → ℕ := fun ℓ ↦ min (1 + ℓ * n2) M with hbnd
  have hb1 : ∀ ℓ, 1 ≤ bnd ℓ := fun ℓ ↦ by simp only [hbnd]; omega
  have hbM : ∀ ℓ, bnd ℓ ≤ M := fun ℓ ↦ by simp only [hbnd]; omega
  have hbmono : Monotone bnd := fun ℓ₁ ℓ₂ h ↦ by
    have := Nat.mul_le_mul_right n2 h
    simp only [hbnd]; omega
  have hbstep : ∀ ℓ, bnd (ℓ + 1) - bnd ℓ + 1 ≤ N ^ 2 := fun ℓ ↦ by
    have : (ℓ + 1) * n2 = ℓ * n2 + n2 := Nat.succ_mul ℓ n2
    simp only [hbnd]; omega
  have hb0 : bnd 0 = 1 := by simp only [hbnd]; omega
  have hbK : bnd K = M := by
    have : M ≤ 1 + K * n2 := by
      obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
      rw [hK, show 2 * (l + 1) - 1 = 2 * l + 1 by omega]
      rw [hN2] at hM
      nlinarith
    simp only [hbnd]; omega
  set A : ℝ := 128 * N ^ 5 * Q ^ 5 with hA
  have hA1 : 1 ≤ A := by
    have : (1 : ℝ) ≤ N ^ 5 := one_le_pow₀ (by linarith)
    have : (1 : ℝ) ≤ Q ^ 5 := one_le_pow₀ hQ
    rw [hA]; nlinarith
  have hA0 : 0 < A := by linarith
  set F : ℕ → ℝ → ℝ := fun ℓ ↦ blk f' x' (bnd ℓ) (bnd (ℓ + 1)) A with hF
  have hrep : ∀ ℓ < K, TwoLayerRep (3 * N - 1) (2 * N - 2) 1 (F ℓ) := fun ℓ _ ↦
    blk_twoLayerRep hN hQ hM₁ hx'0 hx'M hx'gap hy hf'I (hb1 ℓ) (hbmono (Nat.le_succ ℓ))
      (hbM _) (hbstep ℓ)
  have hFσ : ∀ ℓ < K, ∀ u, F ℓ (Real.relu u) = F ℓ u := by
    intro ℓ _ u
    simp only [hF, blk]
    rcases le_total 0 u with hu | hu
    · rw [Real.relu_of_nonneg hu]
    · have hlo : 0 ≤ x' (bnd ℓ) := hx'0.trans (hx's.le le_rfl (hb1 ℓ) (hbM ℓ))
      have hlh : x' (bnd ℓ) ≤ x' (bnd (ℓ + 1)) := hx's.le (hb1 ℓ) (hbmono (Nat.le_succ ℓ)) (hbM _)
      rw [Real.relu_of_nonpos hu, clip_of_le hlh hlo, clip_of_le hlh (hu.trans hlo)]
  have htel : ∀ t, g t / A = y 1 / A + ∑ ℓ ∈ Finset.range K, F ℓ (c * t) := by
    intro t
    have hmono : Monotone fun ℓ ↦ x' (bnd ℓ) := fun ℓ₁ ℓ₂ h ↦
      hx's.le (hb1 ℓ₁) (hbmono h) (hbM ℓ₂)
    have := clip_telescope f' (fun ℓ ↦ x' (bnd ℓ)) hmono (c * t) K
    simp only [hb0, hbK] at this
    rw [interp_clip hM₁ hx's hf'I, hf'I.1 _ le_rfl] at this
    simp only [hF, blk, ← Finset.sum_div, this, hgf t]
    ring
  have hyA : |y 1 / A| ≤ 1 := by
    rw [abs_div, abs_of_pos hA0, div_le_one hA0]
    have := hy 1 le_rfl hM₁
    have : Q ≤ A := by
      have : (1 : ℝ) ≤ N ^ 5 := one_le_pow₀ (by linarith)
      have : Q ≤ Q ^ 5 := le_self_pow₀ hQ (by norm_num)
      rw [hA]; nlinarith
    linarith
  obtain ⟨φ, hφ, hφt⟩ := chain_net hN hK1 F hrep hFσ hc1 hyA
  -- amplification by `A`
  obtain ⟨ψ, hψ, hψt⟩ := exists_fnnClass_amplification hN hA1
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hcomp := fnnClass_comp le_rfl hN1 hφ hψ
  have hval : ∀ t, (ψ ∘ φ) (fun _ ↦ t) 0 = g t := by
    intro t
    simp only [Function.comp, fin_one_fun (φ (fun _ ↦ t)), hφt t, ← htel t, hψt]
    field_simp
  have hlog : ⌈Real.logb N A⌉₊ ≤ 12 + ⌈5 * p⌉₊ * L := logb_amp_le hN hL hp
  set D₀ := 3 * K - 1 + (2 + ⌈Real.logb N A⌉₊) + 1 with hD₀
  have hD : D₀ ≤ (⌈5 * p⌉₊ + 18) * L := by rw [add_mul]; omega
  have hcomp' : ψ ∘ φ ∈ fnnClass 1 1 (4 * N) D₀ N :=
    fnnClass_mono_WB (by omega) (max_eq_right hN1).le hcomp
  rcases eq_or_lt_of_le hD with h | h
  · exact ⟨ψ ∘ φ, h ▸ hcomp', hval⟩
  · have hpad := fnnClass_pad (k := (⌈5 * p⌉₊ + 18) * L - D₀) hN1 (by omega) hcomp'
    rw [show D₀ + ((⌈5 * p⌉₊ + 18) * L - D₀) = (⌈5 * p⌉₊ + 18) * L by omega] at hpad
    exact ⟨ψ ∘ φ, fnnClass_mono_WB (by omega) le_rfl hpad, hval⟩

end Papers.arxiv_2610_22693
