/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.BlockEvaluator

/-!
# Higher-order point fitting (arXiv:2610.22693v1, Proposition 4.3)

Sequences with bounded higher-order differences are fitted by networks of width `O(N)` and
depth `O(L)` at `J ≲ N² L² log N` points: the points are split into blocks, a staircase
network selects the block and the position within it, and the block evaluator of Lemma B.2
(`BlockEvaluator.lean`) decodes the rounded values of the block from its stored parameters.

## Differences from the paper's proofs

* Block `m` of the staircase is flat on `[((m-1)Lq + 3/4)/J, (mLq + 1/4)/J]`, which gives
  `2M` distinct knots with gaps `≥ 1/(2J)` also for blocks of length `1`.
  Proposition 4.1 is used with `p = 3` and width parameter `2N` (the block-parameter
  interpolants have `M ≤ 3N²L` knots), and each decoder input has its own copy of `φ_block`.
-/


public section

noncomputable section

open ReluNetwork

namespace Papers.arxiv_2610_22693

/-! ### Proposition 4.3 -/

private lemma abs_sub_floor_le {lam : ℝ} (hl : 0 < lam) (a : ℝ) : |a - ⌊a / lam⌋ * lam| ≤ lam := by
  have h1 : (⌊a / lam⌋ : ℝ) ≤ a / lam := Int.floor_le _
  have h2 : a / lam < ⌊a / lam⌋ + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hl] at h1
  rw [div_lt_iff₀ hl] at h2
  rw [abs_le]; constructor <;> nlinarith

private lemma abs_fwdDiffIter_floor_le {lam : ℝ} (hl : 0 < lam) (y : ℕ → ℝ) (r i : ℕ) :
    |fwdDiffIter r (fun j ↦ ⌊y j / lam⌋ * lam) i| ≤ |fwdDiffIter r y i| + 2 ^ r * lam := by
  have h1 := fwdDiffIter_sub y (fun j ↦ ⌊y j / lam⌋ * lam) r i
  have h2 := abs_fwdDiffIter_le (M := lam) (fun j ↦ y j - ⌊y j / lam⌋ * lam) r i
    fun k _ ↦ abs_sub_floor_le hl _
  rw [h1] at h2
  have := abs_sub_abs_le_abs_sub (fwdDiffIter r y i)
    (fwdDiffIter r (fun j ↦ ⌊y j / lam⌋ * lam) i)
  rw [abs_sub_comm] at h2
  linarith [abs_sub_abs_le_abs_sub (fwdDiffIter r (fun j ↦ ⌊y j / lam⌋ * lam) i)
    (fwdDiffIter r y i)]


/-- One block of `spf_blocks`. -/
private lemma spf_one_block (h : ℕ) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {L q J J' K M m : ℕ}
    (hKdef : K = L * q) (hK : 1 ≤ K) (hJ' : J' = max J 1) (hMK1 : M * K ≤ J' + K - 1)
    {φ : (Fin (h + 2) → ℝ) → Fin 1 → ℝ}
    (hφspec : ∀ (T : ℕ) (ybar : ℕ → ℝ), 1 ≤ T → T ≤ L * q →
      (∀ j, 1 ≤ j → j ≤ T → ∃ z : ℤ, ybar j = z * lam) →
      (∀ r, r ≤ min (h - 1) (T - 1) → ∀ j, 1 ≤ j → j + r ≤ T →
        |fwdDiffIter r ybar j| ≤ (2 ^ (h + 2) : ℕ)) →
      (∀ j, 1 ≤ j → j + h ≤ T → |fwdDiffIter h ybar j| ≤ (2 ^ (h + 2) : ℕ) * lam) →
      ∃ (u : Fin h → ℝ) (θ : ℝ), (∀ r, |u r| ≤ (2 ^ (h + 2) : ℕ)) ∧ θ ∈ Set.Icc 0 1 ∧
        ∀ k, 1 ≤ k → k ≤ T → φ (Fin.cons (k : ℝ) (Fin.snoc u θ : Fin (h + 1) → ℝ)) 0 = ybar k)
    (y : ℕ → ℝ) (hdiff : ∀ r, r ≤ h - 1 → ∀ i, 1 ≤ i → i + r ≤ J → |fwdDiffIter r y i| ≤ 1)
    (hdiffh : ∀ i, 1 ≤ i → i + h ≤ J → |fwdDiffIter h y i| ≤ lam)
    (hJ1 : 1 ≤ J) (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    ∃ (u : Fin h → ℝ) (θ : ℝ), (∀ r, |u r| ≤ (2 ^ (h + 2) : ℕ)) ∧ θ ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ k, 1 ≤ k → k ≤ min K (J - (m - 1) * K) →
        φ (Fin.cons (k : ℝ) (Fin.snoc u θ : Fin (h + 1) → ℝ)) 0 =
          ⌊y ((m - 1) * K + k) / lam⌋ * lam := by
  set ybar : ℕ → ℝ := fun j ↦ ⌊y j / lam⌋ * lam with hybar
  have hJJ : J' = J := by rw [hJ']; exact max_eq_left hJ1
  have hcm : (m - 1) * K < J := by
    have : (m - 1) * K ≤ (M - 1) * K := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.sub_one_mul M K] at this; omega
  have h2h : (1 : ℝ) + 2 ^ h ≤ ((2 ^ (h + 2) : ℕ) : ℝ) := by
    push_cast; rw [pow_add]; nlinarith [one_le_pow₀ (M₀ := ℝ) (n := h) one_le_two]
  have hdr : ∀ r, r ≤ min (h - 1) (min K (J - (m - 1) * K) - 1) → ∀ j, 1 ≤ j →
      j + r ≤ min K (J - (m - 1) * K) →
      |fwdDiffIter r (fun k ↦ ybar ((m - 1) * K + k)) j| ≤ ((2 ^ (h + 2) : ℕ) : ℝ) := by
    intro r hr j hj1 hjT
    rw [fwdDiffIter_shift]
    refine (abs_fwdDiffIter_floor_le hl0 y r _).trans ?_
    have h1 := hdiff r (by omega) ((m - 1) * K + j) (by omega) (by omega)
    have h2 : (2 : ℝ) ^ r * lam ≤ 2 ^ h := by
      have := pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two (show r ≤ h by omega)
      nlinarith [pow_pos (two_pos (α := ℝ)) r]
    linarith
  have hdh : ∀ j, 1 ≤ j → j + h ≤ min K (J - (m - 1) * K) →
      |fwdDiffIter h (fun k ↦ ybar ((m - 1) * K + k)) j| ≤
        ((2 ^ (h + 2) : ℕ) : ℝ) * lam := by
    intro j hj1 hjT
    rw [fwdDiffIter_shift]
    refine (abs_fwdDiffIter_floor_le hl0 y h _).trans ?_
    have h1 := hdiffh ((m - 1) * K + j) (by omega) (by omega)
    nlinarith
  obtain ⟨u, θ, hu, hθ, hval⟩ := hφspec (min K (J - (m - 1) * K))
    (fun k ↦ ybar ((m - 1) * K + k)) (by omega) (by rw [← hKdef]; omega)
    (fun j _ _ ↦ ⟨_, rfl⟩) hdr hdh
  exact ⟨u, θ, hu, hθ, hval⟩

/-- Block data for Proposition 4.3: each block of the rounded sequence is decoded by the
common decoder `φ`. -/
private lemma spf_blocks (h : ℕ) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {L q J J' K M : ℕ}
    (hKdef : K = L * q) (hK : 1 ≤ K) (hJ' : J' = max J 1) (hMK1 : M * K ≤ J' + K - 1)
    {φ : (Fin (h + 2) → ℝ) → Fin 1 → ℝ}
    (hφspec : ∀ (T : ℕ) (ybar : ℕ → ℝ), 1 ≤ T → T ≤ L * q →
      (∀ j, 1 ≤ j → j ≤ T → ∃ z : ℤ, ybar j = z * lam) →
      (∀ r, r ≤ min (h - 1) (T - 1) → ∀ j, 1 ≤ j → j + r ≤ T →
        |fwdDiffIter r ybar j| ≤ (2 ^ (h + 2) : ℕ)) →
      (∀ j, 1 ≤ j → j + h ≤ T → |fwdDiffIter h ybar j| ≤ (2 ^ (h + 2) : ℕ) * lam) →
      ∃ (u : Fin h → ℝ) (θ : ℝ), (∀ r, |u r| ≤ (2 ^ (h + 2) : ℕ)) ∧ θ ∈ Set.Icc 0 1 ∧
        ∀ k, 1 ≤ k → k ≤ T → φ (Fin.cons (k : ℝ) (Fin.snoc u θ : Fin (h + 1) → ℝ)) 0 = ybar k)
    (y : ℕ → ℝ) (hdiff : ∀ r, r ≤ h - 1 → ∀ i, 1 ≤ i → i + r ≤ J → |fwdDiffIter r y i| ≤ 1)
    (hdiffh : ∀ i, 1 ≤ i → i + h ≤ J → |fwdDiffIter h y i| ≤ lam) :
    ∃ (U : ℕ → Fin h → ℝ) (Θ : ℕ → ℝ), (∀ m r, |U m r| ≤ (2 ^ (h + 2) : ℕ)) ∧
      (∀ m, Θ m ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ m, 1 ≤ J → 1 ≤ m → m ≤ M → ∀ k, 1 ≤ k →
        k ≤ min K (J - (m - 1) * K) →
        φ (Fin.cons (k : ℝ) (Fin.snoc (U m) (Θ m) : Fin (h + 1) → ℝ)) 0 =
          ⌊y ((m - 1) * K + k) / lam⌋ * lam := by
  set ybar : ℕ → ℝ := fun j ↦ ⌊y j / lam⌋ * lam with hybar
  have hblock : ∀ m, ∃ (u : Fin h → ℝ) (θ : ℝ), (∀ r, |u r| ≤ (2 ^ (h + 2) : ℕ)) ∧
      θ ∈ Set.Icc (0 : ℝ) 1 ∧ (1 ≤ J → 1 ≤ m → m ≤ M → ∀ k, 1 ≤ k → k ≤ min K (J - (m - 1) * K) →
        φ (Fin.cons (k : ℝ) (Fin.snoc u θ : Fin (h + 1) → ℝ)) 0 = ybar ((m - 1) * K + k)) := by
    intro m
    by_cases hm : 1 ≤ J ∧ 1 ≤ m ∧ m ≤ M
    · obtain ⟨hJ1, hm1, hmM⟩ := hm
      obtain ⟨u, θ, hu, hθ, hval⟩ :=
        spf_one_block h hl0 hl1 hKdef hK hJ' hMK1 hφspec y hdiff hdiffh hJ1 hm1 hmM
      exact ⟨u, θ, hu, hθ, fun _ _ _ ↦ hval⟩
    · exact ⟨0, 0, fun _ ↦ by simp, ⟨le_rfl, zero_le_one⟩,
        fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hm⟩
  choose U Θ hU hΘ hUΘ using hblock
  exact ⟨U, Θ, hU, hΘ, hUΘ⟩

/-! #### Scalar networks and Proposition 4.1 with `p = 3` -/

private lemma scalar_sub {W W' L : ℕ} {B : ℝ} (hB : 1 ≤ B) (hW : 2 * W ≤ W') (hW2 : 2 ≤ W)
    {g₁ g₂ : ℝ → ℝ} (h₁ : g₁ ∈ scalarFnnClass W L B) (h₂ : g₂ ∈ scalarFnnClass W L B) :
    (fun x ↦ g₁ x - g₂ x) ∈ scalarFnnClass W' (L + 1) B := by
  have h := scalarFnnClass_affineComb (W := W') hB hB (by omega) (by omega) le_rfl le_rfl h₁ h₂
    1 (-1) (by rwa [abs_one]) (by rwa [abs_neg, abs_one])
  convert h using 2 with x
  ring

private lemma scalar_sub_one : (fun z : ℝ ↦ z - 1) ∈ scalarFnnClass 2 0 1 :=
  ⟨_, mem_fnnClass_affine (Equiv.refl (Fin 1)) (fun _ _ ↦ 1) (fun _ ↦ -1) (by simp) (by simp),
    fun x ↦ by simp [sub_eq_add_neg]⟩

/-- Proposition 4.1 with `p = 3`. -/
private lemma cpwl_mem3 {N L M : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (hM1 : 1 ≤ M)
    (hM : M ≤ N ^ 2 * L) {x y : ℕ → ℝ} {g : ℝ → ℝ} (hg : IsCPwLInterp M x y g) (hx0 : 0 ≤ x 1)
    (hxM : x M ≤ (((N * L) ^ 3 : ℕ) : ℝ))
    (hgap : ∀ i, 1 ≤ i → i < M → 1 ≤ (((N * L) ^ 3 : ℕ) : ℝ) * (x (i + 1) - x i))
    (hy : ∀ i, 1 ≤ i → i ≤ M → |y i| ≤ (((N * L) ^ 3 : ℕ) : ℝ)) :
    g ∈ scalarFnnClass (4 * N) (33 * L) N := by
  have hp : ((N * L : ℕ) : ℝ) ^ (3 : ℝ) = (((N * L) ^ 3 : ℕ) : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring
  have hP : (0 : ℝ) < (((N * L) ^ 3 : ℕ) : ℝ) := by
    have : 0 < N * L := Nat.mul_pos (by omega) (by omega)
    positivity
  have h33 : ⌈5 * (3 : ℝ)⌉₊ + 18 = 33 := by
    rw [show (5 : ℝ) * 3 = ((15 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  have := cpwlInterp_mem (p := 3) (by norm_num) hN hL hM1 hM hx0 (hxM.trans hp.ge)
    (fun i h1 h2 ↦ ?_) (fun i h1 h2 ↦ (hy i h1 h2).trans hp.ge) hg
  · rwa [h33] at this
  · rw [Real.rpow_neg (by positivity), hp, inv_le_iff_one_le_mul₀' hP]
    exact hgap i h1 h2

private lemma cpwl_plateau {M : ℕ} {x y : ℕ → ℝ} {g : ℝ → ℝ} (hg : IsCPwLInterp M x y g)
    {i : ℕ} (hi : 1 ≤ i) (hiM : i < M) (hy : y (i + 1) = y i) {t : ℝ}
    (ht : t ∈ Set.Icc (x i) (x (i + 1))) : g t = y i := by
  rw [hg.piece i hi hiM t ht, hy, sub_self, zero_div, zero_mul, add_zero]

private lemma cpwl_knot {M : ℕ} {y : ℕ → ℝ} {g : ℝ → ℝ}
    (hg : IsCPwLInterp M (fun j ↦ (j : ℝ)) y g) {m : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) :
    g m = y m := by
  rcases hmM.lt_or_eq with h | rfl
  · rw [hg.piece m hm h m ⟨le_rfl, by push_cast; linarith⟩]
    simp
  · exact hg.right _ le_rfl

/-! #### Step 1: block index and position -/

/-- Knots of the staircase `φ_block`, in units of `1 / J`: block `m` is the plateau
`[(m - 1) K + 3/4, m K + 1/4]`, and the ramp to block `m + 1` is `[m K + 1/4, m K + 3/4]`. -/
private def knotX (K j : ℕ) : ℝ := ((j / 2 : ℕ) : ℝ) * K + if j % 2 = 0 then 1 / 4 else 3 / 4

private lemma knotX_gap (K j : ℕ) (hK : 1 ≤ K) : 1 / 2 ≤ knotX K (j + 1) - knotX K j := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rcases Nat.even_or_odd' j with ⟨a, rfl | rfl⟩
  · unfold knotX
    rw [show (2 * a + 1) / 2 = a by omega, show 2 * a / 2 = a by omega,
      ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num
  · unfold knotX
    rw [show (2 * a + 1 + 1) / 2 = a + 1 by omega, show (2 * a + 1) / 2 = a by omega,
      ite_eq_left (by omega), ite_eq_right (by omega)]; push_cast; nlinarith

/-- The two knots of the `m`-th plateau of the block-index interpolant. -/
private lemma knotX_plateau {K m : ℕ} (hm1 : 1 ≤ m) :
    knotX K (2 * m - 1) = ((m : ℝ) - 1) * K + 3 / 4 ∧
      knotX K (2 * m - 1 + 1) = (m : ℝ) * K + 1 / 4 := by
  constructor
  · unfold knotX
    rw [show (2 * m - 1) / 2 = m - 1 by omega, ite_eq_right (by omega), Nat.cast_sub hm1]
    push_cast; ring
  · unfold knotX
    rw [show (2 * m - 1 + 1) / 2 = m by omega, ite_eq_left (by omega)]

/-- The staircase `φ_block` (Proposition 4.1 with width and depth parameters `2N, 2L`): it
equals `m` at the sample points `((m - 1) K + k) / J`, `k = 1, …, K`, of block `m`. -/
private lemma spf_block {N L K M J : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (hM1 : 1 ≤ M) (hM : 2 * M ≤ (2 * N) ^ 2 * (2 * L))
    (hMK : M * K + 1 ≤ (2 * N * (2 * L)) ^ 3) (hJN : 2 * J ≤ (2 * N * (2 * L)) ^ 3) :
    ∃ gb ∈ scalarFnnClass (8 * N) (66 * L) (2 * N : ℕ), ∀ m k, 1 ≤ m → m ≤ M → 1 ≤ k →
      k ≤ K → gb ((((m - 1) * K + k : ℕ) : ℝ) / J) = m := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  obtain ⟨gb, hgb⟩ := exists_isCPwLInterp (fun j ↦ knotX K j / J)
    (fun j ↦ (((j + 1) / 2 : ℕ) : ℝ)) (2 * M) (by omega) fun i _ _ ↦
      div_lt_div_of_pos_right (by linarith [knotX_gap K i hK]) (by linarith)
  have hMK' : ((M * K + 1 : ℕ) : ℝ) ≤ (((2 * N * (2 * L)) ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast hMK
  have hJN' : ((2 * J : ℕ) : ℝ) ≤ (((2 * N * (2 * L)) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hJN
  push_cast at hMK' hJN'
  refine ⟨gb, ?_, fun m k hm1 hmM hk1 hkK ↦ ?_⟩
  · refine scalarFnnClass_le (by omega) (by omega) le_rfl (by omega)
      (by exact_mod_cast (by omega : 1 ≤ 2 * N))
      (cpwl_mem3 (by omega) (by omega) (by omega) hM hgb
        (div_nonneg (by norm_num [knotX]) (by linarith)) ?_ (fun i _ _ ↦ ?_) (fun i _ hi ↦ ?_))
    · refine (div_le_self (by unfold knotX; positivity) hJ').trans ?_
      unfold knotX
      rw [show 2 * M / 2 = M by omega, ite_eq_left (by omega)]
      push_cast; linarith
    · have := knotX_gap K i hK
      rw [← sub_div, mul_div_assoc', le_div_iff₀ (by linarith)]
      push_cast; nlinarith
    · rw [abs_of_nonneg (by positivity)]
      have : (i + 1) / 2 ≤ M * K + 1 := by
        have := Nat.le_mul_of_pos_right M (by omega : 0 < K); omega
      have : ((((i + 1) / 2 : ℕ)) : ℝ) ≤ ((M * K + 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢; linarith
  · have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK
    obtain ⟨e1, e2⟩ := knotX_plateau (K := K) hm1
    have ht : (((m - 1) * K + k : ℕ) : ℝ) = ((m : ℝ) - 1) * K + k := by
      push_cast [Nat.cast_sub hm1]; ring
    rw [cpwl_plateau hgb (i := 2 * m - 1) (by omega) (by omega)
      (by simp only [show (2 * m - 1 + 1 + 1) / 2 = (2 * m - 1 + 1) / 2 by omega]),
      show (2 * m - 1 + 1) / 2 = m by omega]
    -- the knots of the plateau are `knotX K i / J` by definition
    constructor
    · change knotX K (2 * m - 1) / J ≤ _
      rw [e1, ht]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    · change _ ≤ knotX K (2 * m - 1 + 1) / J
      rw [e2, ht]; exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)

/-- The position `φ_pos(x) = J x - (φ_block(x) - 1) K`, with both scalar multiplications
realized by Lemma A.6. -/
private lemma spf_pos {N L K J : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (hKN : K ≤ N ^ (L + 1)) (hJN : J ≤ N ^ (2 * L + 4)) {gb : ℝ → ℝ}
    (hgb : gb ∈ scalarFnnClass (8 * N) (66 * L) (2 * N : ℕ)) :
    (fun x ↦ J * x - K * (gb x - 1)) ∈ scalarFnnClass (16 * N) (72 * L + 1) (2 * N : ℕ) := by
  have hB : (1 : ℝ) ≤ (2 * N : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNB : (N : ℝ) ≤ (2 * N : ℕ) := by push_cast; linarith
  have hW : 2 ≤ 8 * N := by omega
  have hlJ := ceil_logb_le_of_le_pow hN hJ hJN
  have hlK := ceil_logb_le_of_le_pow hN hK hKN
  have hs : (fun x ↦ gb x - 1) ∈ scalarFnnClass (8 * N) (66 * L + 0 + 1) (2 * N : ℕ) :=
    scalarFnnClass_comp hB hB le_rfl le_rfl hW le_rfl le_rfl hgb
      (scalarFnnClass_le (by omega) le_rfl hB hW le_rfl scalar_sub_one)
  have hKs := scalarFnnClass_comp hB hB le_rfl le_rfl hW le_rfl le_rfl hs
    (scalarFnnClass_le (by omega) le_rfl hNB hW hN1
      (exists_fnnClass_amplification hN (A := (K : ℝ)) (by exact_mod_cast hK)))
  exact scalar_sub hB (by omega) hW
    (scalarFnnClass_le (by omega) (by omega) hNB hW hN1
      (exists_fnnClass_amplification hN (A := (J : ℝ)) (by exact_mod_cast hJ)))
    (scalarFnnClass_le le_rfl (by omega) le_rfl hW hB hKs)

/-! #### Step 2: block parameters -/

/-- A block parameter `v_m`, `m = 1, …, M`, interpolated at the integers `m` by Proposition 4.1
(width and depth parameters `2N, L`) and composed with `φ_block`. -/
private lemma spf_param {N L M : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) (hM1 : 1 ≤ M)
    (hM : M ≤ (2 * N) ^ 2 * L) {gb : ℝ → ℝ}
    (hgb : gb ∈ scalarFnnClass (8 * N) (66 * L) (2 * N : ℕ)) (v : ℕ → ℝ) (hv : ∀ m, |v m| ≤ N) :
    ∃ g ∈ scalarFnnClass (8 * N) (99 * L + 1) (2 * N : ℕ), ∀ x m, 1 ≤ m → m ≤ M →
      gb x = m → g x = v m := by
  obtain ⟨gv, hgv⟩ := exists_isCPwLInterp (fun j ↦ (j : ℝ)) v M hM1 fun i _ _ ↦ by
    push_cast; linarith
  have h1 : N ≤ 2 * N * L := by nlinarith
  have h2 : 2 * N * L ≤ (2 * N * L) ^ 3 := Nat.le_self_pow (by norm_num) _
  have h3 : (2 * N) ^ 2 * L ≤ (2 * N * L) ^ 3 := by
    have := Nat.le_mul_of_pos_right ((2 * N) ^ 2 * L) (by positivity : 0 < 2 * N * L ^ 2)
    exact this.trans (le_of_eq (by ring))
  have hP : (N : ℝ) ≤ (((2 * N * L) ^ 3 : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
  have hMP : (M : ℝ) ≤ (((2 * N * L) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hM.trans h3
  have hP1 : (1 : ℝ) ≤ (((2 * N * L) ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ N).trans (h1.trans h2)
  have hB : (1 : ℝ) ≤ (2 * N : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  refine ⟨fun x ↦ gv (gb x), ?_, fun x m hm1 hmM hx ↦ ?_⟩
  · have := scalarFnnClass_comp hB hB le_rfl le_rfl (by omega) le_rfl le_rfl hgb
      (scalarFnnClass_le (W' := 8 * N) (L' := 33 * L) (by omega) le_rfl
      le_rfl (by omega) hB (cpwl_mem3 (by omega) hL hM1 hM hgv (by simp) (by simpa using hMP)
        (fun i _ _ ↦ by simpa using hP1) fun i _ _ ↦ (hv i).trans hP))
    rwa [show 66 * L + 33 * L + 1 = 99 * L + 1 by ring] at this
  · dsimp only
    rw [hx]; exact cpwl_knot hgv hm1 hmM

private lemma spf_size (Ad h N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    max (max ((h + 1 + 1) * (16 * N)) (Ad * N)) (2 * (h + 1 + 1)) ≤
      (Ad + 16 * (h + 2) + 101) * N ∧ 100 * L + Ad * L + 1 ≤ (Ad + 16 * (h + 2) + 101) * L ∧
    2 * 1 ≤ (Ad + 16 * (h + 2) + 101) * N ∧ 2 * N ≤ (Ad + 16 * (h + 2) + 101) * N ∧
    Ad * N ≤ (Ad + 16 * (h + 2) + 101) * N := by
  refine ⟨max_le (max_le ?_ ?_) ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Block count for Proposition 4.3: `M = ⌈J / K⌉` blocks of length `K = L q`. -/
private lemma spf_count {N L q J K J' M : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (hq : 1 ≤ q)
    (hKdef : K = L * q) (hK : 1 ≤ K) (hJ' : J' = max J 1) (hMdef : M = (J' + K - 1) / K)
    (hJ : J ≤ 3 * N ^ 2 * L ^ 2 * q) :
    M * K ≤ J' + K - 1 ∧ J' ≤ M * K ∧ 1 ≤ M ∧ M ≤ 3 * N ^ 2 * L ∧
      J' ≤ 3 * N ^ 2 * L * K := by
  have hMK1 : M * K ≤ J' + K - 1 := hMdef ▸ Nat.div_mul_le_self _ _
  have hJ'1 : 1 ≤ J' := hJ' ▸ le_max_right _ _
  have hMK2 : J' ≤ M * K := by
    have h1 := Nat.div_add_mod (J' + K - 1) K
    rw [← hMdef] at h1
    have h2 := Nat.mod_lt (J' + K - 1) (by omega : K > 0)
    have h3 : K * M = M * K := Nat.mul_comm _ _
    omega
  have hM1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0] at hMK2; omega
    · exact h0
  have hJ3 : J' ≤ 3 * N ^ 2 * L * K := by
    have : 0 < 3 * N ^ 2 * L ^ 2 * q := by positivity
    rw [hJ', hKdef]
    refine max_le (hJ.trans (le_of_eq (by ring))) (le_trans this (le_of_eq (by ring)))
  have hM3 : M ≤ 3 * N ^ 2 * L := by
    by_contra hc
    have : (3 * N ^ 2 * L + 1) * K ≤ M * K := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul, one_mul] at this; omega
  exact ⟨hMK1, hMK2, hM1, hM3, hJ3⟩

/-- Size bounds for Proposition 4.1 and Lemma A.6 in the proof of Proposition 4.3. -/
private lemma spf_sizes {N L q J K J' M : ℕ} (hN3 : 3 ≤ N) (hL : 1 ≤ L) (hqN : q ≤ N)
    (hKdef : K = L * q) (hK : 1 ≤ K) (hJ' : J' = max J 1) (hJ : J ≤ 3 * N ^ 2 * L ^ 2 * q)
    (hMK1 : M * K ≤ J' + K - 1) (hM3 : M ≤ 3 * N ^ 2 * L) (hJ3 : J' ≤ 3 * N ^ 2 * L * K) :
    K ≤ N ^ (L + 1) ∧ J' ≤ N ^ (2 * L + 4) ∧ 2 * M ≤ (2 * N) ^ 2 * (2 * L) ∧
      M * K + 1 ≤ (2 * N * (2 * L)) ^ 3 ∧ 2 * J' ≤ (2 * N * (2 * L)) ^ 3 ∧
      M ≤ (2 * N) ^ 2 * L := by
  have hKN : K ≤ L * N := hKdef ▸ Nat.mul_le_mul_left _ hqN
  have hLN : L ≤ N ^ L := (Nat.lt_pow_self (by omega)).le
  have hKN' : K ≤ N ^ (L + 1) := hKN.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ hLN)
  have hJN : J' ≤ N ^ (2 * L + 4) := by
    rw [hJ']; refine max_le ?_ (Nat.one_le_pow _ _ (by omega))
    calc J ≤ 3 * N ^ 2 * L ^ 2 * q := hJ
      _ ≤ N * N ^ 2 * (N ^ L) ^ 2 * N := by gcongr
      _ = N ^ (2 * L + 4) := by ring
  have hJ3' : J' ≤ 3 * (N ^ 3 * L ^ 2) := hJ3.trans (by
    have := Nat.mul_le_mul_left (3 * N ^ 2 * L) hKN
    nlinarith)
  have hP : N ^ 3 * L ^ 2 ≤ N ^ 3 * L ^ 3 ∧ L * N ≤ N ^ 3 * L ^ 3 :=
    ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by norm_num)), by
      rw [Nat.mul_comm (N ^ 3)]
      exact Nat.mul_le_mul (Nat.le_self_pow (by norm_num) L) (Nat.le_self_pow (by norm_num) N)⟩
  have h64 : (2 * N * (2 * L)) ^ 3 = 64 * (N ^ 3 * L ^ 3) := by ring
  exact ⟨hKN', hJN, by nlinarith, by omega, by omega, by nlinarith⟩

/-- Evaluation at the sample points in the proof of Proposition 4.3: at `i = (m - 1) K + k`
the inputs of the decoder are `k`, `U m`, and `Θ m`. -/
private lemma spf_eval {h J K M J' : ℕ} {lam : ℝ} (hl0 : 0 < lam) (hK : 1 ≤ K)
    (hJ' : J' = max J 1) (hMK2 : J' ≤ M * K) {y : ℕ → ℝ}
    {φ : (Fin (h + 2) → ℝ) → Fin 1 → ℝ} {U : ℕ → Fin h → ℝ} {Θ : ℕ → ℝ}
    (hUΘ : ∀ m, 1 ≤ J → 1 ≤ m → m ≤ M → ∀ k, 1 ≤ k → k ≤ min K (J - (m - 1) * K) →
      φ (Fin.cons (k : ℝ) (Fin.snoc (U m) (Θ m) : Fin (h + 1) → ℝ)) 0 =
        ⌊y ((m - 1) * K + k) / lam⌋ * lam)
    {gb gΘ : ℝ → ℝ} {gU : Fin h → ℝ → ℝ}
    (hgbv : ∀ m k, 1 ≤ m → m ≤ M → 1 ≤ k → k ≤ K → gb ((((m - 1) * K + k : ℕ) : ℝ) / J') = m)
    (hgΘv : ∀ x m, 1 ≤ m → m ≤ M → gb x = m → gΘ x = Θ m)
    (hgUv : ∀ r x m, 1 ≤ m → m ≤ M → gb x = m → gU r x = U m r)
    {ψ : Fin (h + 2) → (Fin 1 → ℝ) → Fin 1 → ℝ}
    (hψe : ∀ idx x, ψ idx (fun _ ↦ x) 0 = (Fin.cons (fun x ↦ J' * x - K * (gb x - 1))
      (Fin.snoc gU gΘ : Fin (h + 1) → ℝ → ℝ) : Fin (h + 2) → ℝ → ℝ) idx x)
    (i : ℕ) (hi1 : 1 ≤ i) (hiJ : i ≤ J) :
    |φ (fun idx ↦ ψ idx (fun _ ↦ (i : ℝ) / J) 0) 0 - y i| ≤ lam := by
  have hJJ : J' = J := by rw [hJ']; exact max_eq_left (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m = (i - 1) / K + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (i - 1) % K + 1 := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod' (i - 1) K
  have hik : i = (m - 1) * K + k := by
    rw [hm, hk, Nat.add_sub_cancel]; omega
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.le_add_left _ _
  have hk1 : 1 ≤ k := by rw [hk]; exact Nat.le_add_left _ _
  have hkK : k ≤ K := by have := Nat.mod_lt (i - 1) (by omega : K > 0); omega
  have hmM : m ≤ M := by
    by_contra hc
    have : M * K ≤ (m - 1) * K := Nat.mul_le_mul_right _ (by omega)
    have hmK : (m - 1) * K + 1 ≤ i := by omega
    generalize (m - 1) * K = P at *
    omega
  have hkJ : k ≤ min K (J - (m - 1) * K) := by omega
  have hb : gb ((i : ℝ) / J) = m := by
    rw [← hJJ, hik]; exact hgbv m k hm1 hmM hk1 hkK
  have hv : (fun idx ↦ ψ idx (fun _ ↦ (i : ℝ) / J) 0) =
      Fin.cons (k : ℝ) (Fin.snoc (U m) (Θ m) : Fin (h + 1) → ℝ) := by
    funext idx
    rw [hψe]
    refine Fin.cases ?_ (fun idx ↦ Fin.lastCases ?_ (fun r ↦ ?_) idx) idx
    · simp only [Fin.cons_zero, hb, hJJ]
      have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
      have hi : (i : ℝ) = ((m : ℝ) - 1) * K + k := by
        rw [hik]; push_cast [Nat.cast_sub hm1]; ring
      rw [mul_div_cancel₀ _ hJ0, hi]; ring
    · simp only [Fin.cons_succ, Fin.snoc_last]
      exact hgΘv _ m hm1 hmM hb
    · simp only [Fin.cons_succ, Fin.snoc_castSucc]
      exact hgUv r _ m hm1 hmM hb
  rw [hv, hUΘ m (by omega) hm1 hmM k hk1 hkJ, ← hik, abs_sub_comm]
  exact abs_sub_floor_le hl0 _

/-- Proposition 4.3 (smooth point fitting). With `H = 2^{h+2}` and `ζ = 2H + 2`, let
`λ ∈ (0, 1)`, `N ≥ ζ`, `q ≤ ⌊log_ζ N⌋`, and `J ≤ 3N²L²q`. If `|Δ^r yᵢ| ≤ 1` for
`r ≤ h - 1` and `|Δ^h yᵢ| ≤ λ`, there is `φ ∈ 𝓕̃_{1,1}(N, L, N)` (constant depending only on
`h`) with `|φ(i/J) - yᵢ| ≤ λ` for `i = 1, …, J`. -/
theorem smoothPointFitting (h : ℕ) (hh : 1 ≤ h) :
    ∃ A : ℕ, 0 < A ∧ ∀ (lam : ℝ) (N L q J : ℕ), 0 < lam → lam < 1 → 1 ≤ N → 1 ≤ L → 1 ≤ q →
      q ≤ Nat.log (2 * 2 ^ (h + 2) + 2) N → 2 * 2 ^ (h + 2) + 2 ≤ N →
      J ≤ 3 * N ^ 2 * L ^ 2 * q → ∀ y : ℕ → ℝ,
      (∀ r, r ≤ h - 1 → ∀ i, 1 ≤ i → i + r ≤ J → |fwdDiffIter r y i| ≤ 1) →
      (∀ i, 1 ≤ i → i + h ≤ J → |fwdDiffIter h y i| ≤ lam) →
      ∃ g ∈ scalarFnnClass (A * N) (A * L) ((A * N : ℕ) : ℝ),
        ∀ i, 1 ≤ i → i ≤ J → |g ((i : ℝ) / J) - y i| ≤ lam := by
  obtain ⟨Ad, hAd0, hAd⟩ := blockEvaluator h hh
  refine ⟨Ad + 16 * (h + 2) + 101, by omega, ?_⟩
  intro lam N L q J hl0 hl1 hN hL hq hqlog hζN hJ y hdiff hdiffh
  obtain ⟨φ, hφ, hφspec⟩ := hAd lam N L q hl0 hl1 hN hL hq hqlog hζN
  have hN2 : 2 ≤ N := by have := Nat.one_le_two_pow (n := h + 2); omega
  have hqN : q ≤ N := hqlog.trans (Nat.log_le_self _ _)
  -- Step 1: block decomposition `i = (m - 1) K + k`, `K = L q`
  obtain ⟨K, hKdef⟩ : ∃ K, K = L * q := ⟨_, rfl⟩
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by rw [hKdef]; positivity)
  obtain ⟨J', hJ'⟩ : ∃ J', J' = max J 1 := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = (J' + K - 1) / K := ⟨_, rfl⟩
  obtain ⟨hMK1, hMK2, hM1, hM3, hJ3⟩ := spf_count (by omega) hL hq hKdef hK hJ' hMdef hJ
  have hJ'1 : 1 ≤ J' := hJ' ▸ le_max_right _ _
  obtain ⟨U, Θ, hU, hΘ, hUΘ⟩ := spf_blocks h hl0 hl1 hKdef hK hJ' hMK1 hφspec y hdiff hdiffh
  obtain ⟨hKN', hJN, hM2, hMK, hJ2, hM4⟩ := spf_sizes
    (by have := Nat.one_le_two_pow (n := h + 2); omega) hL hqN hKdef hK hJ' hJ hMK1 hM3 hJ3
  obtain ⟨gb, hgb, hgbv⟩ := spf_block hN2 hL hK hJ'1 hM1 hM2 hMK hJ2
  have hpos := spf_pos hN2 hL hK hJ'1 hKN' hJN hgb
  -- Step 2: block parameters `φ_{u,r} ∘ φ_block` and `φ_θ ∘ φ_block`
  choose gU hgU hgUv using fun r : Fin h ↦ spf_param hN2 hL hM1 hM4 hgb
    (fun m ↦ U m r) fun m ↦ (hU m r).trans (by exact_mod_cast (by omega : 2 ^ (h + 2) ≤ N))
  obtain ⟨gΘ, hgΘ, hgΘv⟩ := spf_param hN2 hL hM1 hM4 hgb Θ fun m ↦ by
    rw [abs_of_nonneg (hΘ m).1]; exact (hΘ m).2.trans (by exact_mod_cast (by omega : 1 ≤ N))
  -- assembly with the block evaluator
  let G : Fin (h + 2) → ℝ → ℝ :=
    Fin.cons (fun x ↦ J' * x - K * (gb x - 1)) (Fin.snoc gU gΘ : Fin (h + 1) → ℝ → ℝ)
  have hB : (1 : ℝ) ≤ (2 * N : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hG : ∀ idx, G idx ∈ scalarFnnClass (16 * N) (100 * L) (2 * N : ℕ) := by
    intro idx
    refine Fin.cases ?_ (fun idx ↦ Fin.lastCases ?_ (fun r ↦ ?_) idx) idx
    · simpa [G] using scalarFnnClass_le le_rfl (by omega) le_rfl (by omega) hB hpos
    · simpa [G] using scalarFnnClass_le (by omega) (by omega) le_rfl (by omega) hB hgΘ
    · simpa [G] using scalarFnnClass_le (by omega) (by omega) le_rfl (by omega) hB (hgU r)
  choose ψ hψ hψe using hG
  have hBd : (1 : ℝ) ≤ ((Ad * N : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.mul_pos hAd0 (by omega))
  have hc := fnnClass_comp hB hBd (parallel_mem_fnnClass hB (h + 1) ψ hψ) hφ
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := spf_size Ad h N L (by omega) hL
  refine ⟨fun x ↦ (φ ∘ fun x i ↦ ψ i x 0) (fun _ ↦ x) 0, ⟨_, fnnClass_le hs1 hs2
    (max_le (by exact_mod_cast hs4) (by exact_mod_cast hs5)) hs3 (hB.trans (le_max_left _ _))
      hc, fun x ↦ rfl⟩, ?_⟩
  -- evaluation at the sample points
  exact fun i hi1 hiJ ↦ spf_eval hl0 hK hJ' hMK2 hUΘ hgbv hgΘv hgUv hψe i hi1 hiJ

end Papers.arxiv_2610_22693
