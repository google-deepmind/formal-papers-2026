/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.Entropy

/-!
# Covering numbers of ReLU network classes (arXiv:2610.22693v1, Appendix C.2)

The upper entropy bound for bounded-parameter ReLU networks used in the proof of Theorem 3.2
and Corollary 3.3 (the paper cites Ou–Bölcskei, Theorem 2.1):
`log 𝒩(ε, 𝓕_{D,1}(N, L, B), ‖·‖_∞) ≲ N² L² log(N B) + N² L log(1/ε)` for `ε ∈ (0, 1)`,
`B ≥ 1`. The implied constant may depend on the input dimension `D`.

The proof is the standard parameter-counting argument: on the unit cube, perturbing every
parameter of a network with widths `≤ W` and parameters bounded by `B ≥ 1` by at most `δ`
changes the output by at most `(L + 1) (2 W B)^{L+1} δ`; rounding all parameters to a `δ`-grid
in `[-B, B]` and taking the union over the finitely many width vectors gives a finite cover.
-/

public section

noncomputable section

open ReluNetwork
open scoped ENNReal

namespace Papers.arxiv_2610_22693

/-! ### Forward and perturbation bounds -/

private lemma abs_mulVec_sub_le {m n : ℕ} {A A' : Matrix (Fin m) (Fin n) ℝ} {u u' : Fin n → ℝ}
    {W B η M E : ℝ} (hn : (n : ℝ) ≤ W) (hB : ∀ i k, |A' i k| ≤ B)
    (hA : ∀ i k, |A i k - A' i k| ≤ η) (hu : ∀ k, |u k| ≤ M) (hd : ∀ k, |u k - u' k| ≤ E)
    (hη : 0 ≤ η) (hM : 0 ≤ M) (hBE : 0 ≤ B * E) (i : Fin m) :
    |A.mulVec u i - A'.mulVec u' i| ≤ W * (η * M + B * E) := by
  have hrw : A.mulVec u i - A'.mulVec u' i =
      ∑ k, ((A i k - A' i k) * u k + A' i k * (u k - u' k)) := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrw]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k, |(A i k - A' i k) * u k + A' i k * (u k - u' k)| ≤ η * M + B * E := by
    intro k
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
    · exact hA i k
    · exact hu k
    · exact (abs_nonneg _).trans (hB i k)
    · exact hB i k
    · exact hd k
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : 0 ≤ η * M + B * E := by positivity
  exact mul_le_mul_of_nonneg_right hn this

private lemma abs_mulVec_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin n → ℝ}
    {W B M : ℝ} (hn : (n : ℝ) ≤ W) (hA : ∀ i k, |A i k| ≤ B) (hu : ∀ k, |u k| ≤ M)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (i : Fin m) :
    |A.mulVec u i| ≤ W * (B * M) := by
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k, |A i k * u k| ≤ B * M := fun k ↦ by
    rw [abs_mul]
    exact mul_le_mul (hA i k) (hu k) (abs_nonneg _) hB
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

/-- Induction step of `layerEval_bounds`. -/
private lemma layerEval_bounds_succ {L : ℕ} {p : Fin (L + 2) → ℕ} {W B η : ℝ}
    (hW : ∀ i, (p i : ℝ) ≤ W) (hW1 : 1 ≤ W) (hB : 1 ≤ B) (hη : 0 ≤ η)
    {θ θ' : Params L p} (hθ : IsWeightBounded θ B) (hθ' : IsWeightBounded θ' B)
    (hw : ∀ j i k, |θ.weights j i k - θ'.weights j i k| ≤ η)
    (hv : ∀ j i, |θ.shifts j i - θ'.shifts j i| ≤ η)
    {z : Fin (p 0) → ℝ} (j : Fin L)
    (ih' : ∀ i, |layerEval θ j.castSucc z i| ≤ (2 * W * B) ^ (j.val + 1) ∧
      |layerEval θ j.castSucc z i - layerEval θ' j.castSucc z i| ≤
        ((j.val : ℝ) + 1) * (2 * W * B) ^ (j.val + 1) * η) :
    ∀ i, |layerEval θ j.succ z i| ≤ (2 * W * B) ^ (j.succ.val + 1) ∧
      |layerEval θ j.succ z i - layerEval θ' j.succ z i| ≤
        ((j.succ.val : ℝ) + 1) * (2 * W * B) ^ (j.succ.val + 1) * η := by
  have hB0 : 0 ≤ B := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hWB : 1 ≤ 2 * W * B := by nlinarith
  have hWB0 : 0 ≤ W * B := by positivity
  intro i
  set Q := (2 * W * B) ^ (j.val + 1) with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ hWB
  have hQ0 : 0 ≤ Q := by linarith
  have hBQ : B ≤ Q := by
    calc B ≤ 2 * W * B := by nlinarith
      _ ≤ Q := le_self_pow₀ hWB (by omega)
  rw [layerEval_succ, layerEval_succ]
  have hu : ∀ k, |reluVec (θ.shifts j) (layerEval θ j.castSucc z) k| ≤ Q + B := by
    intro k
    rw [reluVec_apply, abs_of_nonneg (Real.relu_nonneg _)]
    refine (Real.relu_le_abs _).trans ((abs_sub _ _).trans ?_)
    exact add_le_add (ih' k).1 (hθ.2 j k)
  have hd : ∀ k, |reluVec (θ.shifts j) (layerEval θ j.castSucc z) k -
      reluVec (θ'.shifts j) (layerEval θ' j.castSucc z) k| ≤ (j.val + 1) * Q * η + η := by
    intro k
    refine (abs_reluVec_sub_le _ _ _ _ k).trans ?_
    exact add_le_add (ih' k).2 (hv j k)
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  rw [pow_succ, ← hQ]
  constructor
  · have := abs_mulVec_le (hW _) (hθ.1 j.succ) hu hB0 (by linarith) i
    nlinarith [mul_le_mul_of_nonneg_left hBQ hWB0]
  · have := abs_mulVec_sub_le (hW _) (hθ'.1 j.succ) (hw j.succ) hu hd hη (by linarith)
      (by positivity) i
    have h1 : W * η * Q ≤ W * η * Q * B := le_mul_of_one_le_right (by positivity) hB
    have h2 : W * B * η ≤ W * B * η * Q := le_mul_of_one_le_right (by positivity) hQ1
    have hj : 0 ≤ (j.val : ℝ) * (W * B * η * Q) := by positivity
    nlinarith [h1, h2, hj]

private lemma layerEval_bounds {L : ℕ} {p : Fin (L + 2) → ℕ} {W B η : ℝ}
    (hW : ∀ i, (p i : ℝ) ≤ W) (hW1 : 1 ≤ W) (hB : 1 ≤ B) (hη : 0 ≤ η)
    {θ θ' : Params L p} (hθ : IsWeightBounded θ B) (hθ' : IsWeightBounded θ' B)
    (hw : ∀ j i k, |θ.weights j i k - θ'.weights j i k| ≤ η)
    (hv : ∀ j i, |θ.shifts j i - θ'.shifts j i| ≤ η)
    {z : Fin (p 0) → ℝ} (hz : ∀ k, |z k| ≤ 1) (j : Fin (L + 1)) :
    ∀ i, |layerEval θ j z i| ≤ (2 * W * B) ^ (j.val + 1) ∧
      |layerEval θ j z i - layerEval θ' j z i| ≤
        ((j.val : ℝ) + 1) * (2 * W * B) ^ (j.val + 1) * η := by
  have hB0 : 0 ≤ B := by linarith
  have hW0 : 0 ≤ W := by linarith
  induction j using Fin.induction with
  | zero =>
    intro i
    simp only [layerEval_zero, Fin.val_zero, zero_add, pow_one, Nat.cast_zero]
    constructor
    · have := abs_mulVec_le (hW _) (hθ.1 0) hz hB0 zero_le_one i
      nlinarith
    · have := abs_mulVec_sub_le (u' := z) (E := 0) (hW _) (hθ'.1 0) (hw 0) hz
        (fun k ↦ by simp) hη zero_le_one (by simp) i
      have hWη : 0 ≤ W * η := by positivity
      refine this.trans ?_
      nlinarith [le_mul_of_one_le_right hWη (by linarith : (1 : ℝ) ≤ 2 * B)]
  | succ j ih =>
    exact layerEval_bounds_succ hW hW1 hB hη hθ hθ' hw hv j
      (by simpa only [Fin.val_castSucc] using ih)

private lemma abs_eval_sub_le {L : ℕ} {p : Fin (L + 2) → ℕ} {W B η : ℝ}
    (hW : ∀ i, (p i : ℝ) ≤ W) (hW1 : 1 ≤ W) (hB : 1 ≤ B) (hη : 0 ≤ η)
    {θ θ' : Params L p} (hθ : IsWeightBounded θ B) (hθ' : IsWeightBounded θ' B)
    (hw : ∀ j i k, |θ.weights j i k - θ'.weights j i k| ≤ η)
    (hv : ∀ j i, |θ.shifts j i - θ'.shifts j i| ≤ η)
    {z : Fin (p 0) → ℝ} (hz : ∀ k, |z k| ≤ 1) (i : Fin (p (Fin.last (L + 1)))) :
    |eval θ z i - eval θ' z i| ≤ ((L : ℝ) + 1) * (2 * W * B) ^ (L + 1) * η := by
  have h := (layerEval_bounds hW hW1 hB hη hθ hθ' hw hv hz (Fin.last L) i).2
  simpa only [Fin.val_last, eval_def] using h

/-! ### Parameter vectors and grid rounding -/

/-- Index type of the scalar parameters (weights and hidden shifts) of `Params L p`. -/
private abbrev PIdx (L : ℕ) (p : Fin (L + 2) → ℕ) : Type :=
  (Σ j : Fin (L + 1), Fin (p j.succ) × Fin (p j.castSucc)) ⊕
    (Σ j : Fin L, Fin (p j.succ.castSucc))

private def paramsOfVec {L : ℕ} {p : Fin (L + 2) → ℕ} (x : PIdx L p → ℝ) : Params L p where
  weights j := Matrix.of fun i k ↦ x (Sum.inl ⟨j, i, k⟩)
  shifts j i := x (Sum.inr ⟨j, i⟩)

private def vecOfParams {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) : PIdx L p → ℝ :=
  Sum.elim (fun q ↦ θ.weights q.1 q.2.1 q.2.2) (fun q ↦ θ.shifts q.1 q.2)

/-- Grid index of `t ∈ [-B, B]` at mesh `δ`: `⌊(t + B) / δ⌋`, capped at `K`. -/
private def gridIdx (B δ : ℝ) (K : ℕ) (t : ℝ) : Fin (K + 1) :=
  ⟨min ⌊(t + B) / δ⌋₊ K, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Grid value `k δ - B` of the grid index `k`. -/
private def gridVal (B δ : ℝ) {K : ℕ} (k : Fin (K + 1)) : ℝ :=
  (k.val : ℝ) * δ - B

private lemma gridVal_gridIdx {B δ t : ℝ} (hδ : 0 < δ) (ht : |t| ≤ B) :
    |gridVal B δ (gridIdx B δ ⌊2 * B / δ⌋₊ t)| ≤ B ∧
      |t - gridVal B δ (gridIdx B δ ⌊2 * B / δ⌋₊ t)| ≤ δ := by
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  have hs : 0 ≤ (t + B) / δ := div_nonneg (by linarith) hδ.le
  have hmin : min ⌊(t + B) / δ⌋₊ ⌊2 * B / δ⌋₊ = ⌊(t + B) / δ⌋₊ :=
    min_eq_left (Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hδ.le))
  simp only [gridVal, gridIdx, hmin]
  have h1 := Nat.floor_le hs
  have h2 := Nat.lt_floor_add_one ((t + B) / δ)
  have h3 : (⌊(t + B) / δ⌋₊ : ℝ) * δ ≤ t + B := by rwa [le_div_iff₀ hδ] at h1
  have h4 : t + B < ((⌊(t + B) / δ⌋₊ : ℝ) + 1) * δ := by rwa [div_lt_iff₀ hδ] at h2
  have h5 : 0 ≤ (⌊(t + B) / δ⌋₊ : ℝ) * δ := by positivity
  constructor
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> nlinarith

/-! ### Covers for a fixed width vector -/

private lemma abs_add_sub_add_le {a b c d e₁ e₂ : ℝ} (h₁ : |a - b| ≤ e₁) (h₂ : |c - d| ≤ e₂) :
    |a + c - (b + d)| ≤ e₁ + e₂ := by
  rw [show a + c - (b + d) = (a - b) + (c - d) by ring]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

private lemma exists_cover_of_widths (D L : ℕ) (p : Fin (L + 2) → ℕ) {W B δ ε : ℝ}
    (hW1 : 1 ≤ W) (hB : 1 ≤ B) (hδ : 0 < δ)
    (hε : (((L : ℝ) + 1) * (2 * W * B) ^ (L + 1) + 1) * δ ≤ ε) :
    ∃ G : Finset ((Fin D → ℝ) → ℝ),
      G.card ≤ (⌊2 * B / δ⌋₊ + 1) ^ (Fintype.card (PIdx L p) + 1) ∧
      ∀ (h₀ : p 0 = D) (h₁ : p (Fin.last (L + 1)) = 1) (θ : Params L p) (v : Fin 1 → ℝ),
        (∀ i, (p i : ℝ) ≤ W) → IsWeightBounded θ B → (∀ i, |v i| ≤ B) →
        ∃ g ∈ G, cubeDist (fun x ↦ castVec h₁ (eval θ (castVec h₀.symm x)) 0 + v 0) g ≤
          ENNReal.ofReal ε := by
  classical
  by_cases h₀ : p 0 = D
  swap
  · exact ⟨∅, by simp, fun h ↦ absurd h h₀⟩
  by_cases h₁ : p (Fin.last (L + 1)) = 1
  swap
  · exact ⟨∅, by simp, fun _ h ↦ absurd h h₁⟩
  set K := ⌊2 * B / δ⌋₊
  let Φ : (Option (PIdx L p) → Fin (K + 1)) → (Fin D → ℝ) → ℝ := fun k x ↦
    eval (paramsOfVec fun q ↦ gridVal B δ (k (some q))) (castVec h₀.symm x)
      (Fin.cast h₁.symm 0) + gridVal B δ (k none)
  refine ⟨Finset.univ.image Φ, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp
  intro h₀' h₁' θ v hW hθ hv
  let kθ : Option (PIdx L p) → Fin (K + 1) := fun o ↦
    gridIdx B δ K (Option.elim o (v 0) (vecOfParams θ))
  refine ⟨Φ kθ, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  set θ' : Params L p := paramsOfVec fun q ↦ gridVal B δ (kθ (some q)) with hθ'
  have hw : ∀ j i k, |θ'.weights j i k| ≤ B ∧ |θ.weights j i k - θ'.weights j i k| ≤ δ :=
    fun j i k ↦ gridVal_gridIdx hδ (hθ.1 j i k)
  have hs : ∀ j i, |θ'.shifts j i| ≤ B ∧ |θ.shifts j i - θ'.shifts j i| ≤ δ :=
    fun j i ↦ gridVal_gridIdx hδ (hθ.2 j i)
  have hb := gridVal_gridIdx hδ (hv 0)
  have hθ'B : IsWeightBounded θ' B := ⟨fun j i k ↦ (hw j i k).1, fun j i ↦ (hs j i).1⟩
  refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
  have hz : ∀ k, |castVec h₀.symm x k| ≤ 1 := fun k ↦ by
    have h0 : (0 : ℝ) ≤ x (Fin.cast h₀ k) := hx.1 _
    rw [castVec_apply, abs_le]
    exact ⟨by linarith, hx.2 (Fin.cast h₀ k)⟩
  have he := abs_eval_sub_le hW hW1 hB hδ.le hθ hθ'B (fun j i k ↦ (hw j i k).2)
    (fun j i ↦ (hs j i).2) hz (Fin.cast h₁.symm 0)
  -- unfold the two network functions at the output coordinate
  change |eval θ (castVec h₀.symm x) (Fin.cast h₁.symm 0) + v 0 -
    (eval θ' (castVec h₀.symm x) (Fin.cast h₁.symm 0) + gridVal B δ (kθ none))| ≤ ε
  exact (abs_add_sub_add_le he hb.2).trans (by linarith)

private lemma card_pIdx_le {L : ℕ} {p : Fin (L + 2) → ℕ} {W : ℕ} (hp : ∀ i, p i ≤ W) :
    Fintype.card (PIdx L p) ≤ (L + 1) * W ^ 2 + L * W := by
  simp only [PIdx, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  apply add_le_add
  · calc ∑ j : Fin (L + 1), p j.succ * p j.castSucc ≤ ∑ _j : Fin (L + 1), W * W :=
          Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul (hp _) (hp _)
      _ = (L + 1) * W ^ 2 := by simp [sq]
  · calc ∑ j : Fin L, p j.succ.castSucc ≤ ∑ _j : Fin L, W := Finset.sum_le_sum fun j _ ↦ hp _
      _ = L * W := by simp

private lemma natCast_le_pow {X : ℝ} (hX : 2 ≤ X) (n : ℕ) : (n : ℝ) ≤ X ^ n := by
  have h : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  exact h.trans (pow_le_pow_left₀ (by norm_num) hX n)

private lemma log_le_of_le_pow {X t : ℝ} {n : ℕ} (ht : 0 < t) (h : t ≤ X ^ n) :
    Real.log t ≤ n * Real.log X := by
  rw [← Real.log_pow]
  exact Real.log_le_log ht h

/-- The number of grid points per parameter is at most `(N B)^e (1/ε)`. -/
private lemma floor_add_one_le (D N L : ℕ) {B ε : ℝ} (hD : 1 ≤ D) (hN : 2 ≤ N) (hB : 1 ≤ B)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((⌊2 * B / (ε / (((L : ℝ) + 1) * (2 * ((N * D : ℕ) : ℝ) * B) ^ (L + 1) + 1))⌋₊ : ℕ) : ℝ)
        + 1 ≤ ((N : ℝ) * B) ^ (7 + (2 * D + 2) * (L + 1)) * (1 / ε) := by
  set X : ℝ := (N : ℝ) * B with hXdef
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hX : 2 ≤ X := by nlinarith
  set Q : ℝ := (2 * ((N * D : ℕ) : ℝ) * B) ^ (L + 1) with hQ
  have hWB : 2 * ((N * D : ℕ) : ℝ) * B = (2 * D : ℕ) * X := by push_cast; ring
  have hQX : Q ≤ (X ^ (2 * D + 1)) ^ (L + 1) := by
    rw [hQ, hWB]
    gcongr
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (natCast_le_pow hX _) (by linarith)
  have hQ1 : 1 ≤ Q := by
    rw [hQ, hWB]
    apply one_le_pow₀
    have : (1 : ℝ) ≤ ((2 * D : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * D)
    nlinarith
  have hL1 : ((L : ℝ) + 1) ≤ X ^ (L + 1) := by exact_mod_cast natCast_le_pow hX (L + 1)
  have h6 : (6 : ℝ) ≤ X ^ 6 := by exact_mod_cast natCast_le_pow hX 6
  have hBX : B ≤ X := by nlinarith
  set C : ℝ := ((L : ℝ) + 1) * Q + 1 with hC
  have hLQ : 1 ≤ ((L : ℝ) + 1) * Q := by nlinarith
  have hC0 : 0 < C := by linarith
  have hY : 1 < 1 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hfl : ((⌊2 * B / (ε / C)⌋₊ : ℕ) : ℝ) ≤ 2 * B * C * (1 / ε) := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hBC : 1 ≤ B * C * (1 / ε) := by
    have : 1 ≤ B * C := by nlinarith
    nlinarith
  calc ((⌊2 * B / (ε / C)⌋₊ : ℕ) : ℝ) + 1 ≤ 3 * (B * C * (1 / ε)) := by linarith
    _ ≤ 3 * (B * (2 * ((L + 1) * Q)) * (1 / ε)) := by gcongr; linarith
    _ = 6 * B * (L + 1) * Q * (1 / ε) := by ring
    _ ≤ X ^ 6 * X * X ^ (L + 1) * (X ^ (2 * D + 1)) ^ (L + 1) * (1 / ε) := by
        gcongr
    _ = X ^ (7 + (2 * D + 2) * (L + 1)) * (1 / ε) := by
        rw [← pow_mul, ← pow_succ, ← pow_add, ← pow_add]
        congr 2
        ring

private lemma exponent_bounds {D N L : ℕ} (hD : 1 ≤ D) (hN : 2 ≤ N) (hL : 1 ≤ L) :
    (L + 2) * (N * D + 1) + ((L + 1) * (N * D) ^ 2 + L * (N * D) + 1) * (7 + (2 * D + 2) * (L + 1))
      ≤ 100 * D ^ 3 * N ^ 2 * L ^ 2 ∧
    (L + 1) * (N * D) ^ 2 + L * (N * D) + 1 ≤ 100 * D ^ 3 * N ^ 2 * L := by
  set W := N * D with hW
  have hW1 : 1 ≤ W := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hP : (L + 1) * W ^ 2 + L * W + 1 ≤ 4 * L * W ^ 2 := by
    have h1 : W ≤ W ^ 2 := by nlinarith
    have h2 : 1 ≤ L * W ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have he : 7 + (2 * D + 2) * (L + 1) ≤ 15 * D * L := by
    have h1 : 1 ≤ D * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hWD : W ^ 2 * D ≤ D ^ 3 * N ^ 2 := by
    rw [hW]
    have : D ≤ D ^ 2 := by nlinarith
    calc (N * D) ^ 2 * D = N ^ 2 * D ^ 3 := by ring
      _ ≤ D ^ 3 * N ^ 2 := by rw [mul_comm]
  have hLW : (L + 2) * (W + 1) ≤ 6 * D ^ 3 * N ^ 2 * L ^ 2 := by
    have h1 : (L + 2) * (W + 1) ≤ 6 * (L * W) := by nlinarith
    have h2 : L * W ≤ L ^ 2 * (W ^ 2 * D) := by
      have : W ≤ W ^ 2 * D := by nlinarith
      have : L ≤ L ^ 2 := by nlinarith
      exact Nat.mul_le_mul this (by assumption)
    nlinarith
  constructor
  · calc (L + 2) * (W + 1) + ((L + 1) * W ^ 2 + L * W + 1) * (7 + (2 * D + 2) * (L + 1))
        ≤ 6 * D ^ 3 * N ^ 2 * L ^ 2 + (4 * L * W ^ 2) * (15 * D * L) :=
          add_le_add hLW (Nat.mul_le_mul hP he)
      _ = 6 * D ^ 3 * N ^ 2 * L ^ 2 + 60 * L ^ 2 * (W ^ 2 * D) := by ring
      _ ≤ 6 * D ^ 3 * N ^ 2 * L ^ 2 + 60 * L ^ 2 * (D ^ 3 * N ^ 2) := by gcongr
      _ ≤ 100 * D ^ 3 * N ^ 2 * L ^ 2 := by nlinarith
  · calc (L + 1) * W ^ 2 + L * W + 1 ≤ 4 * L * W ^ 2 := hP
      _ ≤ 4 * L * (W ^ 2 * D) := by gcongr; nlinarith
      _ ≤ 4 * L * (D ^ 3 * N ^ 2) := by gcongr
      _ ≤ 100 * D ^ 3 * N ^ 2 * L := by nlinarith


/-- Covering count for `netFns`: one grid cover per width vector `p ∈ [0, W]^{L+2}`. -/
private lemma coveringNumber_netFns_le (D N L : ℕ) {B δ ε : ℝ} (hD : 1 ≤ D) (hN : 2 ≤ N)
    (hB : 1 ≤ B) (hδ : 0 < δ)
    (hεδ : (((L : ℝ) + 1) * (2 * ((N * D : ℕ) : ℝ) * B) ^ (L + 1) + 1) * δ ≤ ε) :
    coveringNumber ε (netFns D N L B) ≤ (((N * D + 1) ^ (L + 2) *
      (⌊2 * B / δ⌋₊ + 1) ^ ((L + 1) * (N * D) ^ 2 + L * (N * D) + 1) : ℕ) : ℝ≥0∞) := by
  classical
  set W : ℕ := N * D with hWdef
  have hW1 : 1 ≤ W := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hW1' : (1 : ℝ) ≤ W := by exact_mod_cast hW1
  set K : ℕ := ⌊2 * B / δ⌋₊ with hK
  set P : ℕ := (L + 1) * W ^ 2 + L * W with hP
  choose G hGcard hG using fun p : Fin (L + 2) → ℕ ↦
    exists_cover_of_widths D L p (W := (W : ℝ)) hW1' hB hδ hεδ
  set S := Fintype.piFinset fun _ : Fin (L + 2) ↦ Finset.range (W + 1) with hS
  refine (iInf₂_le (S.biUnion G) ?_).trans ?_
  · rintro f ⟨φ, ⟨p, h₀, h₁, θ, v, hp, hθ, hv, rfl⟩, hf⟩
    have hpW : ∀ i, p i ≤ W := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0; rw [h₀]; exact Nat.le_mul_of_pos_left D (by omega)
      by_cases hil : i = Fin.last (L + 1)
      · subst hil; rw [h₁]; exact hW1
      · exact (hp i hi0 hil).trans (Nat.le_mul_of_pos_right N (by omega))
    have hpS : p ∈ S := Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hpW i))
    obtain ⟨g, hg, hd⟩ := hG p h₀ h₁ θ v (fun i ↦ by exact_mod_cast hpW i) hθ hv
    refine ⟨g, Finset.mem_biUnion.mpr ⟨p, hpS, hg⟩, ?_⟩
    have hfg : f = fun x ↦ castVec h₁ (eval θ (castVec h₀.symm x)) 0 + v 0 := funext hf
    rw [hfg]
    exact hd
  · have hcard : (S.biUnion G).card ≤ (W + 1) ^ (L + 2) * (K + 1) ^ (P + 1) := by
      refine Finset.card_biUnion_le.trans ?_
      have hSc : S.card = (W + 1) ^ (L + 2) := by simp [hS]
      refine (Finset.sum_le_card_nsmul S _ ((K + 1) ^ (P + 1)) fun p hp ↦ ?_).trans ?_
      · refine (hGcard p).trans (Nat.pow_le_pow_right (by omega) ?_)
        have hpW : ∀ i, p i ≤ W := fun i ↦
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hp i))
        exact Nat.succ_le_succ (card_pIdx_le hpW)
      · rw [hSc, smul_eq_mul]
    exact_mod_cast hcard

/-- The logarithm of the covering count is `O(N² L² log(N B) + N² L log(1/ε))`. -/
private lemma log_count_le {D N L K : ℕ} {B ε : ℝ} (hD : 1 ≤ D) (hN : 2 ≤ N) (hL : 1 ≤ L)
    (hB : 1 ≤ B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hK1 : (K : ℝ) + 1 ≤ ((N : ℝ) * B) ^ (7 + (2 * D + 2) * (L + 1)) * (1 / ε)) :
    Real.log (((N * D + 1) ^ (L + 2) * (K + 1) ^ ((L + 1) * (N * D) ^ 2 + L * (N * D) + 1) :
      ℕ) : ℝ) ≤ 100 * (D : ℝ) ^ 3 * ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log (N * B) +
        (N : ℝ) ^ 2 * L * Real.log (1 / ε)) := by
  set W : ℕ := N * D with hWdef
  set P : ℕ := (L + 1) * W ^ 2 + L * W with hP
  set M : ℕ := (W + 1) ^ (L + 2) * (K + 1) ^ (P + 1) with hM
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hX : 2 ≤ (N : ℝ) * B := by nlinarith
  have hℓ : 0 ≤ Real.log ((N : ℝ) * B) := Real.log_nonneg (by linarith)
  have ha : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  set e : ℕ := 7 + (2 * D + 2) * (L + 1) with he
  have hlogK : Real.log ((K : ℝ) + 1) ≤ e * Real.log ((N : ℝ) * B) + Real.log (1 / ε) := by
    refine (Real.log_le_log (by positivity) hK1).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hlogW : Real.log ((W : ℝ) + 1) ≤ ((W + 1 : ℕ) : ℝ) * Real.log ((N : ℝ) * B) :=
    log_le_of_le_pow (by positivity) (by exact_mod_cast natCast_le_pow hX (W + 1))
  have hlogM : Real.log M = ((L + 2 : ℕ) : ℝ) * Real.log ((W : ℝ) + 1) +
      ((P + 1 : ℕ) : ℝ) * Real.log ((K : ℝ) + 1) := by
    rw [hM]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  obtain ⟨hA, hPb⟩ := exponent_bounds hD hN hL
  have hA' : (((L + 2) * (W + 1) + (P + 1) * e : ℕ) : ℝ) ≤ 100 * D ^ 3 * N ^ 2 * L ^ 2 := by
    exact_mod_cast hA
  have hPb' : ((P + 1 : ℕ) : ℝ) ≤ 100 * D ^ 3 * N ^ 2 * L := by exact_mod_cast hPb
  rw [hlogM]
  have hL2 : (0 : ℝ) ≤ ((L + 2 : ℕ) : ℝ) := by positivity
  have hP1 : (0 : ℝ) ≤ ((P + 1 : ℕ) : ℝ) := by positivity
  calc ((L + 2 : ℕ) : ℝ) * Real.log ((W : ℝ) + 1) + ((P + 1 : ℕ) : ℝ) * Real.log ((K : ℝ) + 1)
      ≤ ((L + 2 : ℕ) : ℝ) * (((W + 1 : ℕ) : ℝ) * Real.log ((N : ℝ) * B)) +
          ((P + 1 : ℕ) : ℝ) * (e * Real.log ((N : ℝ) * B) + Real.log (1 / ε)) := by
        gcongr
    _ = (((L + 2) * (W + 1) + (P + 1) * e : ℕ) : ℝ) * Real.log ((N : ℝ) * B) +
          ((P + 1 : ℕ) : ℝ) * Real.log (1 / ε) := by push_cast; ring
    _ ≤ (100 * D ^ 3 * N ^ 2 * L ^ 2) * Real.log ((N : ℝ) * B) +
          (100 * D ^ 3 * N ^ 2 * L) * Real.log (1 / ε) := by gcongr
    _ = _ := by ring

/-- Covering bound for ReLU networks: for `D ≥ 1` there is `c > 0` such that for all `N ≥ 2`,
`L ≥ 1`, `B ≥ 1`, and `ε ∈ (0, 1)`,
`log 𝒩(ε, 𝓕_{D,1}(N, L, B), ‖·‖_∞) ≤ c (N² L² log(N B) + N² L log(1/ε))`. -/
theorem netFns_metricEntropy_le (D : ℕ) (hD : 1 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N L : ℕ) (B ε : ℝ), 2 ≤ N → 1 ≤ L → 1 ≤ B → 0 < ε → ε < 1 →
      metricEntropy ε (netFns D N L B) ≤
        ((c * ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log (N * B) +
          (N : ℝ) ^ 2 * L * Real.log (1 / ε)) : ℝ) : EReal) := by
  refine ⟨100 * (D : ℝ) ^ 3, by positivity, ?_⟩
  intro N L B ε hN hL hB hε0 hε1
  set W : ℕ := N * D with hWdef
  set C : ℝ := ((L : ℝ) + 1) * (2 * (W : ℝ) * B) ^ (L + 1) + 1 with hC
  have hC0 : 0 < C := by positivity
  set δ : ℝ := ε / C with hδdef
  have hδ : 0 < δ := div_pos hε0 hC0
  have hεδ : C * δ ≤ ε := by rw [hδdef, mul_div_cancel₀ _ hC0.ne']
  set M : ℕ := (W + 1) ^ (L + 2) * (⌊2 * B / δ⌋₊ + 1) ^ ((L + 1) * W ^ 2 + L * W + 1)
  have hcov := coveringNumber_netFns_le D N L hD hN hB hδ hεδ
  calc metricEntropy ε (netFns D N L B) = ENNReal.log (coveringNumber ε (netFns D N L B)) := rfl
    _ ≤ ENNReal.log (M : ℝ≥0∞) := ENNReal.log_le_log hcov
    _ = ((Real.log M : ℝ) : EReal) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (by positivity)]
    _ ≤ _ := EReal.coe_le_coe_iff.mpr
        (log_count_le hD hN hL hB hε0 hε1 (floor_add_one_le D N L hD hN hB hε0 hε1))

end Papers.arxiv_2610_22693
