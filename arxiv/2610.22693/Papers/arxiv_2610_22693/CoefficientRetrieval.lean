/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.PointFitting
public import Papers.arxiv_2610_22693.Flattening
import Mathlib.Data.Sym.Card

/-!
# Simultaneous Taylor-coefficient retrieval (arXiv:2610.22693v1, Proposition 4.5)

Combining smooth flattening (Proposition 4.4) with smooth point fitting (Proposition 4.3) and
parallelizing over all multi-indices of order at most `m = ⌈s⌉ - 1`.
-/


public section

noncomputable section

open ReluNetwork

namespace Papers.arxiv_2610_22693

/-! ### Auxiliary lemmas -/

/-- There is an injection from the multi-indices `α ∈ ℕ^D` of order `‖α‖₁ ≤ m` into
`Fin (binom(D + m, m))`. -/
theorem exists_multiIndex_injective (D m : ℕ) :
    ∃ e : {α : Fin D → ℕ // multiIndexOrder α ≤ m} → Fin ((D + m).choose m),
      Function.Injective e := by
  classical
  have hcard : Fintype.card (Sym (Fin (D + 1)) m) = (D + m).choose m := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
    congr 1
    omega
  let g : {α : Fin D → ℕ // multiIndexOrder α ≤ m} → {P : Fin (D + 1) → ℕ // ∑ i, P i = m} :=
    fun α ↦ ⟨Fin.cons (m - multiIndexOrder α.1) α.1, by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h1 := α.2
      have h2 : multiIndexOrder α.1 = ∑ j, α.1 j := rfl
      omega⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    have := congrArg (fun P : {P : Fin (D + 1) → ℕ // ∑ i, P i = m} ↦ Fin.tail P.1) hab
    simpa [g] using this
  refine ⟨fun α ↦ Fin.cast hcard
    (Fintype.equivFin _ ((Sym.equivNatSumOfFintype (Fin (D + 1)) m).symm (g α))), ?_⟩
  intro a b hab
  apply hg
  simpa using hab

private lemma fwdDiffIter_shift_div (n : ℕ) (y : ℕ → ℝ) (c : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    fwdDiffIter n (fun j ↦ y (j - 1) / c) i = fwdDiffIter n y (i - 1) / c := by
  unfold fwdDiffIter
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show i + k • 1 - 1 = i - 1 + k • 1 by simp only [smul_eq_mul, mul_one]; omega]
  simp only [zsmul_eq_mul]
  ring

private lemma sum_digits_lt {K : ℕ} : ∀ (n : ℕ) (β : Fin n → Fin K),
    ∑ j, (β j : ℕ) * K ^ (j : ℕ) + 1 ≤ K ^ n
  | 0, _ => by simp
  | n + 1, β => by
    have ih := sum_digits_lt n (fun j ↦ β j.succ)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    have h0 := (β 0).isLt
    have hs : ∑ j : Fin n, (β j.succ : ℕ) * (K ^ (j : ℕ) * K) =
        (∑ j : Fin n, (β j.succ : ℕ) * K ^ (j : ℕ)) * K := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs]
    nlinarith

private lemma flatIndex_add_le {D K : ℕ} (hD : 1 ≤ D) (β : Fin D → Fin K) :
    flatIndex K β + K ≤ 2 * K ^ D := by
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  have ih := sum_digits_lt n (fun j ↦ β j.succ)
  unfold flatIndex
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ite_true, one_mul, Fin.val_succ, Nat.add_sub_cancel,
    Nat.succ_ne_zero, ite_false]
  have h0 := (β 0).isLt
  have hs : ∑ j : Fin n, 2 * K * K ^ (j : ℕ) * (β j.succ : ℕ) =
      2 * K * ∑ j : Fin n, (β j.succ : ℕ) * K ^ (j : ℕ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs, pow_succ]
  nlinarith

/-- Coefficient of `x_j` in the affine map `ρ_K(x) = (κ(K x) + 1) / J`. -/
private def flatWeight (D K J : ℕ) (j : Fin D) : ℝ :=
  ((if (j : ℕ) = 0 then 1 else 2 * K * K ^ ((j : ℕ) - 1) : ℕ) : ℝ) * K / J

private lemma flatWeight_sum {D K : ℕ} (hK : 1 ≤ K) (J : ℕ) (β : Fin D → Fin K) :
    ∑ j, flatWeight D K J j * gridPoint β j + 1 / (J : ℝ) =
      ((flatIndex K β + 1 : ℕ) : ℝ) / J := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  simp only [flatWeight, gridPoint, flatIndex, Nat.cast_add, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_one, add_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp

private lemma abs_flatWeight_le {D K : ℕ} (hD : 1 ≤ D) (hK : 1 ≤ K) (j : Fin D) :
    |flatWeight D K (2 * K ^ D - K + 1) j| ≤ 2 := by
  have hKD : K ≤ K ^ D := Nat.le_self_pow (by omega) K
  have hc : (if (j : ℕ) = 0 then 1 else 2 * K * K ^ ((j : ℕ) - 1)) * K ≤
      2 * (2 * K ^ D - K + 1) := by
    split_ifs with hj
    · omega
    · have h1 : 2 * K * K ^ ((j : ℕ) - 1) * K = 2 * K ^ ((j : ℕ) + 1) := by
        obtain ⟨i, hi⟩ : ∃ i, (j : ℕ) = i + 1 := ⟨(j : ℕ) - 1, by omega⟩
        rw [hi, Nat.add_sub_cancel]; ring
      have h2 : K ^ ((j : ℕ) + 1) ≤ K ^ D := Nat.pow_le_pow_right hK (by omega)
      omega
  have hJ : (0 : ℝ) < ((2 * K ^ D - K + 1 : ℕ) : ℝ) := by positivity
  unfold flatWeight
  rw [abs_of_nonneg (by positivity), div_le_iff₀ hJ]
  exact_mod_cast hc

/-- Differences of order `< ⌈s⌉ - r` of the normalized, shifted array `y_{j-1} / C₀` are at
most `1` (hypothesis of Proposition 4.3). -/
private lemma fwdDiff_shift_le_one {s C C₀ : ℝ} {K M r t : ℕ} (hK1 : (1 : ℝ) < K)
    (hCC : C ≤ C₀) (hC₀ : 0 < C₀) (htr : t + 1 + r = ⌈s⌉₊) (hs' : (⌈s⌉₊ : ℝ) < s + 1)
    {y : ℕ → ℝ}
    (hy : ∀ ℓ, ℓ ≤ ⌈s⌉₊ - r → ∀ i, i + ℓ ≤ M →
      |fwdDiffIter ℓ y i| ≤ C * (K : ℝ) ^ (-(min (ℓ : ℝ) (s - r))))
    (r' : ℕ) (hr' : r' ≤ t + 1 - 1) (i : ℕ) (hi : 1 ≤ i) (hir : i + r' ≤ M + 1) :
    |fwdDiffIter r' (fun j ↦ y (j - 1) / C₀) i| ≤ 1 := by
  rw [fwdDiffIter_shift_div _ _ _ hi, abs_div, abs_of_pos hC₀, div_le_one hC₀]
  have h := hy r' (by omega) (i - 1) (by omega)
  have hmin : min (r' : ℝ) (s - r) = r' := by
    apply min_eq_left
    have : (r' : ℝ) + 1 + r ≤ ⌈s⌉₊ := by exact_mod_cast (by omega : r' + 1 + r ≤ ⌈s⌉₊)
    linarith
  rw [hmin] at h
  have hx0 : 0 ≤ (K : ℝ) ^ (-(r' : ℝ)) := by positivity
  have hx1 : (K : ℝ) ^ (-(r' : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK1.le (by simp)
  nlinarith

/-- Differences of order `⌈s⌉ - r` of the normalized, shifted array `y_{j-1} / C₀` are at
most `λ = K^{-(s - r)}` (hypothesis of Proposition 4.3). -/
private lemma fwdDiff_shift_le_lam {s C C₀ : ℝ} {K M r t : ℕ} (hK1 : (1 : ℝ) < K)
    (hCC : C ≤ C₀) (hC₀ : 0 < C₀) (htr : t + 1 + r = ⌈s⌉₊) (hs : s ≤ ⌈s⌉₊)
    {y : ℕ → ℝ} (hy : ∀ ℓ, ℓ ≤ ⌈s⌉₊ - r → ∀ i, i + ℓ ≤ M →
      |fwdDiffIter ℓ y i| ≤ C * (K : ℝ) ^ (-(min (ℓ : ℝ) (s - r))))
    (i : ℕ) (hi : 1 ≤ i) (hir : i + (t + 1) ≤ M + 1) :
    |fwdDiffIter (t + 1) (fun j ↦ y (j - 1) / C₀) i| ≤ (K : ℝ) ^ (-(s - r)) := by
  rw [fwdDiffIter_shift_div _ _ _ hi, abs_div, abs_of_pos hC₀, div_le_iff₀ hC₀]
  have h := hy (t + 1) (by omega) (i - 1) (by omega)
  have htr' : (t : ℝ) + 1 + r = ⌈s⌉₊ := by exact_mod_cast htr
  have hmin : min ((t + 1 : ℕ) : ℝ) (s - r) = s - r := by
    apply min_eq_right
    push_cast
    linarith
  rw [hmin] at h
  have : 0 < (K : ℝ) ^ (-(s - r)) := by positivity
  nlinarith

/-- Point fitting of one normalized flattened Taylor array (proof of Proposition 4.5). -/
private lemma exists_fit (s : ℝ) (hs : 0 < s) :
    ∃ (C₀ : ℝ) (A₀ : ℕ), 1 ≤ C₀ ∧ ∀ D : ℕ, 1 ≤ D → ∀ N K L : ℕ, 2 ≤ N → 2 ≤ K → 1 ≤ L →
      2 ^ (⌈s⌉₊ + 3) + 2 ≤ N →
      2 * K ^ D - K + 1 ≤ 3 * N ^ 2 * L ^ 2 * Nat.log (2 ^ (⌈s⌉₊ + 3) + 2) N →
      ∀ f ∈ holderClass s 1 (0 : Fin D → ℝ) 1, ∀ α : Fin D → ℕ,
        multiIndexOrder α ≤ ⌈s⌉₊ - 1 →
        ∃ A : ℕ, 0 < A ∧ A ≤ A₀ ∧ ∃ g ∈ scalarFnnClass (A * N) (A * L) ((A * N : ℕ) : ℝ),
          ∀ β : Fin D → Fin K,
            |g (((flatIndex K β + 1 : ℕ) : ℝ) / ((2 * K ^ D - K + 1 : ℕ) : ℝ)) -
                multiIndexPartial α f (unitCube D) (gridPoint β) / C₀| ≤
              (K : ℝ) ^ (-(s - multiIndexOrder α)) := by
  obtain ⟨C, hC⟩ := smoothFlattening s hs
  have hPF := fun t : ℕ ↦ smoothPointFitting (t + 1) (by omega)
  choose Af hAf hPFf using hPF
  refine ⟨max C 1, ∑ t ∈ Finset.range ⌈s⌉₊, Af t, le_max_right _ _, ?_⟩
  intro D hD N K L hN hK hL hζ hM f hf α hα
  set C₀ : ℝ := max C 1 with hC₀
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCC : C ≤ C₀ := le_max_left _ _
  set r := multiIndexOrder α with hr
  have hceil : 1 ≤ ⌈s⌉₊ := Nat.ceil_pos.mpr hs
  have hceil_lt : (⌈s⌉₊ : ℝ) < s + 1 := Nat.ceil_lt_add_one hs.le
  have hle_ceil : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
  obtain ⟨t, htr⟩ : ∃ t, t + 1 + r = ⌈s⌉₊ := ⟨⌈s⌉₊ - 1 - r, by omega⟩
  have htr' : (t : ℝ) + 1 + r = ⌈s⌉₊ := by exact_mod_cast htr
  have hrs : (r : ℝ) < s := by linarith
  obtain ⟨y, hy_eq, hy_bd⟩ := hC D hD K (by omega) α hrs f hf
  set lam : ℝ := (K : ℝ) ^ (-(s - r)) with hlam
  have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
  have hlam_pos : 0 < lam := by positivity
  have hlam_lt : lam < 1 := Real.rpow_lt_one_of_one_lt_of_neg hK1 (by linarith)
  have hζt : 2 * 2 ^ (t + 1 + 2) + 2 ≤ 2 ^ (⌈s⌉₊ + 3) + 2 := by
    have : 2 * 2 ^ (t + 1 + 2) = 2 ^ (t + 4) := by ring
    rw [this]
    have : 2 ^ (t + 4) ≤ 2 ^ (⌈s⌉₊ + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hq1 : 1 ≤ Nat.log (2 ^ (⌈s⌉₊ + 3) + 2) N := Nat.log_pos (by omega) hζ
  have hq2 := Nat.log_anti_left (n := N) (by omega) hζt
  set J := 2 * K ^ D - K + 1 with hJ
  set y' : ℕ → ℝ := fun j ↦ y (j - 1) / C₀ with hy'
  have hdiff1 := fwdDiff_shift_le_one hK1 hCC hC₀pos htr hceil_lt hy_bd
  have hdiff2 := fwdDiff_shift_le_lam hK1 hCC hC₀pos htr hle_ceil hy_bd
  obtain ⟨g, hg, hgbd⟩ := hPFf t lam N L _ J hlam_pos hlam_lt (by omega) hL
    hq1 hq2 (hζt.trans hζ) hM y' hdiff1 hdiff2
  refine ⟨Af t, hAf t, Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (by omega : t < ⌈s⌉₊)), g, hg, fun β ↦ ?_⟩
  have hβ := flatIndex_add_le hD β
  have h := hgbd (flatIndex K β + 1) (by omega) (by omega)
  simp only [hy', Nat.add_sub_cancel, hy_eq] at h
  exact h

/-- The flattening map `ρ_K(x) = ∑ⱼ wⱼ xⱼ + 1/J`, which sends the grid point `β` to
`(flatIndex K β + 1) / J`, is a depth-`0` network with parameters bounded by `2`. -/
private lemma flatMap_mem {D K : ℕ} (hD : 1 ≤ D) (hK : 1 ≤ K) :
    (fun (x : Fin D → ℝ) (_ : Fin 1) ↦ ∑ j, flatWeight D K (2 * K ^ D - K + 1) j * x j +
      1 / ((2 * K ^ D - K + 1 : ℕ) : ℝ)) ∈ fnnClass D 1 0 0 2 := by
  set J := 2 * K ^ D - K + 1
  have hJpos : (0 : ℝ) < J := by positivity
  have hb : |1 / (J : ℝ)| ≤ 2 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ hJpos]
    have : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
    linarith
  convert affine_mem (Matrix.of fun (_ : Fin 1) j ↦ flatWeight D K J j) (fun _ ↦ 1 / (J : ℝ))
    (fun _ j ↦ abs_flatWeight_le hD hK j) (fun _ ↦ hb) using 1
  funext x i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]

/-- Assembly of one output coordinate: `x ↦ a · g(ρ_K(x))`, padded to the target class. -/
private lemma exists_scaled_comp {D K N L k A A₀ c : ℕ} (hD : 1 ≤ D) (hK : 1 ≤ K)
    (hN : 2 ≤ N) (hL : 1 ≤ L) (hk : 1 ≤ k) (hA : 0 < A) (hAA : A ≤ A₀) {a : ℝ}
    (ha0 : 0 ≤ a) (hac : a ≤ c) {g : ℝ → ℝ}
    (hg : g ∈ scalarFnnClass (A * N) (A * L) ((A * N : ℕ) : ℝ)) :
    ∃ ψ ∈ fnnClass D 1 ((2 * A₀ + c + 3) * N) (k * (2 * A₀ + c + 3) * L)
        ((k * (2 * A₀ + c + 3) * N : ℕ) : ℝ),
      ∀ β : Fin D → Fin K, ψ (gridPoint β) 0 =
        a * g (((flatIndex K β + 1 : ℕ) : ℝ) / ((2 * K ^ D - K + 1 : ℕ) : ℝ)) := by
  obtain ⟨φg, hφg, hφg_eval⟩ := hg
  have hρ := flatMap_mem hD hK
  have hAN : 1 ≤ A * N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hB₂ : (1 : ℝ) ≤ ((A * N : ℕ) : ℝ) := by exact_mod_cast hAN
  have hcomp := fnnClass_comp (by norm_num) hB₂ hρ hφg
  have hB : (1 : ℝ) ≤ max 2 ((A * N : ℕ) : ℝ) := le_max_of_le_left (by norm_num)
  have haff := fnnClass_affineComb hB hB hcomp hcomp a 0 0
  set A' := 2 * A₀ + c + 3 with hA'
  have hAA' : A ≤ A' := by omega
  have hkA : A' * N ≤ k * A' * N := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h1 : A * N ≤ A' * N := Nat.mul_le_mul_right _ hAA'
  refine ⟨_, fnnClass_le ?_ ?_ ?_ ?_ (le_max_of_le_left (le_max_of_le_left hB)) haff, ?_⟩
  · have h0 : A * N ≤ A₀ * N := Nat.mul_le_mul_right _ hAA
    have h2 : A' * N = 2 * (A₀ * N) + c * N + 3 * N := by rw [hA']; ring
    rw [h2]
    generalize A * N = X at *
    generalize A₀ * N = Y at *
    generalize c * N = Z
    omega
  · have h0 : A * L ≤ A₀ * L := Nat.mul_le_mul_right _ hAA
    have h2 : A' * L ≤ k * A' * L := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    have h3 : A' * L = 2 * (A₀ * L) + c * L + 3 * L := by rw [hA']; ring
    omega
  · have h2 : 2 ≤ A' * N := le_trans hN (Nat.le_mul_of_pos_left _ (by omega))
    have h3 : c ≤ A' * N := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have h1' : ((A * N : ℕ) : ℝ) ≤ ((k * A' * N : ℕ) : ℝ) := by exact_mod_cast h1.trans hkA
    have h2' : (2 : ℝ) ≤ ((k * A' * N : ℕ) : ℝ) := by exact_mod_cast h2.trans hkA
    have h3' : (c : ℝ) ≤ ((k * A' * N : ℕ) : ℝ) := by exact_mod_cast h3.trans hkA
    simp only [abs_zero, abs_of_nonneg ha0, max_self, max_le_iff]
    and_intros
    all_goals linarith
  · exact le_trans hN (Nat.le_mul_of_pos_left _ (by omega))
  · intro β
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, zero_mul,
      add_zero]
    rw [← hφg_eval]
    congr 2
    funext _
    exact flatWeight_sum hK _ β

private lemma parallel_mem_fnnClass' {d W L n : ℕ} {B : ℝ} (hB : 1 ≤ B) (hn : 1 ≤ n)
    (ψ : Fin n → (Fin d → ℝ) → Fin 1 → ℝ) (hψ : ∀ i, ψ i ∈ fnnClass d 1 W L B) :
    (fun x i ↦ ψ i x 0) ∈ fnnClass d n (n * W) L B := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact parallel_mem_fnnClass hB m ψ hψ

/-- One output coordinate of `φ_coef`: the network `φ_{coef,α}` of the proof of
Proposition 4.5, in the target class after padding. -/
private lemma exists_coord (s : ℝ) (hs : 0 < s) :
    ∃ (C₀ : ℝ) (A : ℕ), 0 < A ∧ ∀ D : ℕ, 1 ≤ D → ∀ k : ℕ, 1 ≤ k →
      ∀ N K L : ℕ, 2 ≤ N → 2 ≤ K → 1 ≤ L →
      2 ^ (⌈s⌉₊ + 3) + 2 ≤ N →
      2 * K ^ D - K + 1 ≤ 3 * N ^ 2 * L ^ 2 * Nat.log (2 ^ (⌈s⌉₊ + 3) + 2) N →
      ∀ f ∈ holderClass s 1 (0 : Fin D → ℝ) 1, ∀ α : Fin D → ℕ,
        multiIndexOrder α ≤ ⌈s⌉₊ - 1 →
        ∃ ψ ∈ fnnClass D 1 (A * N) (k * A * L) ((k * A * N : ℕ) : ℝ),
          ∀ β : Fin D → Fin K,
            |ψ (gridPoint β) 0 -
                multiIndexPartial α f (unitCube D) (gridPoint β) / multiIndexFactorial α| ≤
              C₀ * (K : ℝ) ^ (-(s - multiIndexOrder α)) := by
  obtain ⟨C₀, A₀, hC₀, hfit⟩ := exists_fit s hs
  refine ⟨C₀, 2 * A₀ + ⌈C₀⌉₊ + 3, by omega, ?_⟩
  intro D hD k hk N K L hN hK hL hζ hM f hf α hα
  obtain ⟨A, hA, hAA, g, hg, hgbd⟩ := hfit D hD N K L hN hK hL hζ hM f hf α hα
  have hfact : (1 : ℝ) ≤ multiIndexFactorial α := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero _)
  have hC₀pos : 0 < C₀ := by linarith
  set a : ℝ := C₀ / multiIndexFactorial α with ha
  have ha0 : 0 ≤ a := by positivity
  have haC : a ≤ C₀ := div_le_self hC₀pos.le hfact
  have hac : a ≤ ⌈C₀⌉₊ := haC.trans (Nat.le_ceil _)
  obtain ⟨ψ, hψ, hψeval⟩ := exists_scaled_comp (K := K) hD (by omega) hN hL hk hA hAA ha0 hac hg
  refine ⟨ψ, hψ, fun β ↦ ?_⟩
  rw [hψeval]
  have hb := hgbd β
  set x := (((flatIndex K β + 1 : ℕ) : ℝ) / ((2 * K ^ D - K + 1 : ℕ) : ℝ))
  set P := multiIndexPartial α f (unitCube D) (gridPoint β)
  have hlam : 0 ≤ (K : ℝ) ^ (-(s - multiIndexOrder α)) := by positivity
  have heq : a * g x - P / multiIndexFactorial α = a * (g x - P / C₀) := by
    rw [ha]; field_simp
  rw [heq, abs_mul, abs_of_nonneg ha0]
  calc a * |g x - P / C₀| ≤ a * (K : ℝ) ^ (-(s - multiIndexOrder α)) :=
        mul_le_mul_of_nonneg_left hb ha0
    _ ≤ C₀ * (K : ℝ) ^ (-(s - multiIndexOrder α)) := mul_le_mul_of_nonneg_right haC hlam

/-- Proposition 4.5 (simultaneous Taylor-coefficient retrieval). Let `m = ⌈s⌉ - 1`,
`ζ = 2^{⌈s⌉+3} + 2`, `q = ⌊log_ζ N⌋`, `N ≥ ζ`, `N, K ≥ 2`, and
`M = 2K^D - K + 1 ≤ 3N²L²q`. For every `f ∈ 𝓗₁^s([0,1]^D)` there is
`φ_coef ∈ 𝓕̃_{D, binom(D+m, m)}(N, L, N)` whose output coordinates, indexed injectively by the
multi-indices `α` with `‖α‖₁ ≤ m`, satisfy
`|[φ_coef(β/K)]_α - ∂^α f(β/K) / α!| ≲ K^{-(s - ‖α‖₁)}` for all `β ∈ {0, …, K-1}^D`.

As in the paper, the error constant `C` and the factor `A` depend only on `s`; the network
has width `binom(D+m, m) · A · N`, depth `A · L`, and parameters bounded by `A · N`, so the
constant hidden in `𝓕̃` is at most `binom(D+m, m) · A ≤ (D+1)^m · A`, polynomial in `D`. -/
theorem coefficientRetrieval (s : ℝ) (hs : 0 < s) :
    ∃ (A : ℕ) (C : ℝ), 0 < A ∧ ∀ D : ℕ, 1 ≤ D → ∀ N K L : ℕ, 2 ≤ N → 2 ≤ K → 1 ≤ L →
      2 ^ (⌈s⌉₊ + 3) + 2 ≤ N →
      2 * K ^ D - K + 1 ≤ 3 * N ^ 2 * L ^ 2 * Nat.log (2 ^ (⌈s⌉₊ + 3) + 2) N →
      ∀ f ∈ holderClass s 1 (0 : Fin D → ℝ) 1,
        ∃ φ ∈ fnnClass D ((D + (⌈s⌉₊ - 1)).choose (⌈s⌉₊ - 1))
            ((D + (⌈s⌉₊ - 1)).choose (⌈s⌉₊ - 1) * A * N) (A * L) ((A * N : ℕ) : ℝ),
          ∃ e : {α : Fin D → ℕ // multiIndexOrder α ≤ ⌈s⌉₊ - 1} →
              Fin ((D + (⌈s⌉₊ - 1)).choose (⌈s⌉₊ - 1)),
            Function.Injective e ∧
            ∀ (α : {α : Fin D → ℕ // multiIndexOrder α ≤ ⌈s⌉₊ - 1}) (β : Fin D → Fin K),
              |φ (gridPoint β) (e α) -
                  multiIndexPartial α.1 f (unitCube D) (gridPoint β) /
                    multiIndexFactorial α.1| ≤
                C * (K : ℝ) ^ (-(s - multiIndexOrder α.1)) := by
  obtain ⟨C₀, A, hA, hcoord⟩ := exists_coord s hs
  refine ⟨A, C₀, hA, fun D hD N K L hN hK hL hζ hM f hf ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_multiIndex_injective D (⌈s⌉₊ - 1)
  have hnpos : 1 ≤ (D + (⌈s⌉₊ - 1)).choose (⌈s⌉₊ - 1) := Nat.choose_pos (by omega)
  generalize (D + (⌈s⌉₊ - 1)).choose (⌈s⌉₊ - 1) = n at e he hnpos ⊢
  have hψ := fun α : {α : Fin D → ℕ // multiIndexOrder α ≤ ⌈s⌉₊ - 1} ↦
    hcoord D hD 1 le_rfl N K L hN hK hL hζ hM f hf α.1 α.2
  choose ψ hψmem hψbd using hψ
  have hne : Nonempty {α : Fin D → ℕ // multiIndexOrder α ≤ ⌈s⌉₊ - 1} :=
    ⟨⟨0, by simp [multiIndexOrder]⟩⟩
  have hB : (1 : ℝ) ≤ ((1 * A * N : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpar := parallel_mem_fnnClass' hB hnpos (fun i ↦ ψ (Function.invFun e i))
    (fun i ↦ hψmem _)
  refine ⟨fun x i ↦ ψ (Function.invFun e i) x 0, ?_, e, he, fun α β ↦ ?_⟩
  · simpa only [one_mul, mul_assoc] using hpar
  · simp only [Function.leftInverse_invFun he α]
    exact hψbd α β

end Papers.arxiv_2610_22693
