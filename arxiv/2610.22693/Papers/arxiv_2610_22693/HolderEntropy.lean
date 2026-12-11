/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.Entropy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Metric entropy of the Hölder ball (arXiv:2610.22693v1, Appendix C.2)

The standard lower entropy bound for the Hölder ball used in the proof of Theorem 3.2 and
Corollary 3.3 (the paper cites Polyanskiy–Wu, *Information Theory*, Theorem 27.14):
`log 𝒩(ε, 𝓗₁^s([0,1]^D), ‖·‖_∞) ≳ ε^{-D/s}` for `ε ∈ (0, 1)`.

The proof is the standard packing argument: on the grid of `K^D` subcubes of side `1/K` place
translated, rescaled copies of a fixed smooth bump with arbitrary signs. The resulting
`2^{K^D}` functions lie in the Hölder ball and are pairwise far apart in the uniform norm.
-/

public section

noncomputable section

open scoped ENNReal ContDiff

namespace Papers.arxiv_2610_22693

/-- Evaluating a multilinear map on standard basis vectors is bounded by its norm. -/
private lemma abs_apply_single_le {D n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Fin D → ℝ) ℝ) (d : Fin n → Fin D) :
    |T (fun i ↦ Pi.single (d i) 1)| ≤ ‖T‖ := by
  rw [← Real.norm_eq_abs]
  refine (T.le_opNorm _).trans ?_
  have : ∏ i, ‖(Pi.single (d i) (1 : ℝ) : Fin D → ℝ)‖ = 1 :=
    Finset.prod_eq_one fun i _ ↦ by rw [Pi.norm_single, norm_one]
  rw [this, mul_one]

/-- Interpolation of two bounds: if `a ≤ 2 b K^{-θ}` and `a ≤ b K^{1-θ} r` with `K ≥ 1`,
`2 b ≤ 1`, `0 < θ ≤ 1` and `r > 0`, then `a ≤ r^θ` (use the first bound for `K r ≥ 1` and the
second for `K r < 1`). -/
private lemma le_rpow_of_two_bounds {a b K r θ : ℝ} (hK : 1 ≤ K) (hb : 0 ≤ b) (hb2 : 2 * b ≤ 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr : 0 < r) (h1 : a ≤ 2 * b * K ^ (-θ))
    (h2 : a ≤ b * K ^ (1 - θ) * r) : a ≤ r ^ θ := by
  have hK0 : 0 < K := by linarith
  rcases le_or_gt 1 (K * r) with hKr | hKr
  · have hinv : K⁻¹ ≤ r := by rw [inv_le_iff_one_le_mul₀ hK0]; linarith
    have hpow : K ^ (-θ) ≤ r ^ θ := by
      rw [Real.rpow_neg hK0.le, ← Real.inv_rpow hK0.le]
      exact Real.rpow_le_rpow (inv_nonneg.mpr hK0.le) hinv hθ0.le
    have hp0 : 0 ≤ K ^ (-θ) := Real.rpow_nonneg hK0.le _
    nlinarith
  · have hsplit : K ^ (1 - θ) * r = (K * r) ^ (1 - θ) * r ^ θ := by
      rw [Real.mul_rpow hK0.le hr.le, mul_assoc, ← Real.rpow_add hr]
      congr 1
      rw [sub_add_cancel, Real.rpow_one]
    have hle : (K * r) ^ (1 - θ) ≤ 1 := Real.rpow_le_one (by positivity) hKr.le (by linarith)
    have hp0 : 0 ≤ r ^ θ := Real.rpow_nonneg hr.le _
    rw [mul_assoc, hsplit] at h2
    nlinarith [mul_le_mul_of_nonneg_right hle hp0]

/-- Mean value inequality for the `m`-th derivative of a smooth function. -/
private lemma norm_iteratedFDeriv_sub_le {D : ℕ} {f : (Fin D → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (m : ℕ) {c : ℝ} (hder : ∀ z, ‖iteratedFDeriv ℝ (m + 1) f z‖ ≤ c) (x y : Fin D → ℝ) :
    ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y‖ ≤ c * ‖x - y‖ := by
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ m f)
    (s := Set.univ) (fun z _ ↦ (hf.differentiable_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top _)).differentiableAt)
    (fun z _ ↦ ?_) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  rw [norm_fderiv_iteratedFDeriv]
  exact hder z

/-- A smooth function whose derivatives of order `k ≤ m + 1` are bounded by `b K^{k - s}`, with
`K ≥ 1` and `2 b ≤ 1`, lies in the Hölder ball `𝓗₁^s([0,1]^D)`. -/
private lemma holder_of_bounds {D : ℕ} {s : ℝ} (hs : 0 < s) {f : (Fin D → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) {K b : ℝ} (hK : 1 ≤ K) (hb : 0 ≤ b) (hb2 : 2 * b ≤ 1)
    (hder : ∀ k ≤ ⌈s⌉₊ - 1 + 1, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ b * K ^ ((k : ℝ) - s)) :
    f ∈ holderClass s 1 (0 : Fin D → ℝ) 1 := by
  set m := ⌈s⌉₊ - 1 with hm
  have hceil : 0 < ⌈s⌉₊ := Nat.ceil_pos.mpr hs
  have hmR : (m : ℝ) = (⌈s⌉₊ : ℝ) - 1 := by rw [hm, Nat.cast_sub hceil, Nat.cast_one]
  have hms : (m : ℝ) < s := by linarith [Nat.ceil_lt_add_one hs.le]
  have hsm : s ≤ m + 1 := by linarith [Nat.le_ceil s]
  have hcd : ∀ n : ℕ, ∀ x, ContDiffAt ℝ n f x := fun n x ↦
    (hf.of_le (by exact_mod_cast le_top)).contDiffAt
  have hP : ∀ (α : Fin D → ℕ) (x : Fin D → ℝ), x ∈ unitCube D →
      multiIndexPartial α f (Set.Icc 0 1) x =
        iteratedFDeriv ℝ (multiIndexDirs α).length f x
          (fun k ↦ Pi.single ((multiIndexDirs α).get k) 1) := by
    intro α x hx
    rw [multiIndexPartial, iteratedFDerivWithin_eq_iteratedFDeriv
      (uniqueDiffOn_unitCube D) (hcd _ x) hx]
  refine ⟨fun x _ ↦ (hcd _ x).contDiffWithinAt, ?_, ?_⟩
  · intro α hα x hx
    rw [hP α x hx]
    refine (abs_apply_single_le _ _).trans ?_
    refine (hder _ (by rw [length_multiIndexDirs]; omega) x).trans ?_
    have hn : ((multiIndexDirs α).length : ℝ) ≤ m := by
      rw [length_multiIndexDirs]; exact_mod_cast hα
    have h1 : K ^ (((multiIndexDirs α).length : ℝ) - s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hK (by linarith)
    nlinarith
  · intro α hα x hx y hy hxy
    rw [hP α x hx, hP α y hy, ← sub_apply]
    have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    set θ := s - (m : ℝ) with hθ
    have hθ0 : 0 < θ := by linarith
    have hθ1 : θ ≤ 1 := by linarith
    have key : ∀ n, n = m →
        ‖iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y‖ ≤ ‖x - y‖ ^ θ := by
      rintro n rfl
      have h1 : ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y‖ ≤ 2 * b * K ^ (-θ) := by
        have ex : (m : ℝ) - s = -θ := by rw [hθ]; ring
        have hx' := hder m (by omega) x
        have hy' := hder m (by omega) y
        rw [ex] at hx' hy'
        linarith [norm_sub_le (iteratedFDeriv ℝ m f x) (iteratedFDeriv ℝ m f y)]
      have ex : ((m + 1 : ℕ) : ℝ) - s = 1 - θ := by rw [hθ]; push_cast; ring
      exact le_rpow_of_two_bounds hK hb hb2 hθ0 hθ1 hr h1
        (norm_iteratedFDeriv_sub_le hf m (fun z ↦ ex ▸ hder (m + 1) le_rfl z) x y)
    have hlen : (multiIndexDirs α).length = m := by rw [length_multiIndexDirs, hα]
    rw [div_le_one (Real.rpow_pos_of_pos hr _)]
    exact (abs_apply_single_le _ _).trans (key _ hlen)
/-! ### The bump functions -/

/-- The center `(1/2, …, 1/2)` of the unit cube. -/
private def ctr (D : ℕ) : Fin D → ℝ := fun _ ↦ 1 / 2

/-- A smooth bump equal to `1` at the center of the unit cube and supported in the closed
sup-norm ball of radius `1/4` around it. -/
private def bump (D : ℕ) : ContDiffBump (ctr D) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- The corner `β ∈ ℕ^D` of the grid cell `β`, as a real vector. -/
private def cellVec {D K : ℕ} (β : Fin D → Fin K) : Fin D → ℝ := fun j ↦ ((β j : ℕ) : ℝ)

/-- The sum `∑_β w_β Φ(y - β)` of translated bumps with weights `w`. -/
private def bumpSum {D K : ℕ} (w : (Fin D → Fin K) → ℝ) (y : Fin D → ℝ) : ℝ :=
  ∑ β, w β * bump D (y - cellVec β)

/-- The rescaled bump sum `x ↦ A ∑_β w_β Φ(K x - β)`. -/
private def bumpFn {D : ℕ} (A : ℝ) (K : ℕ) (w : (Fin D → Fin K) → ℝ) (x : Fin D → ℝ) : ℝ :=
  A * bumpSum w ((K : ℝ) • x)

private lemma tsupport_bump (D : ℕ) :
    tsupport (bump D) = Metric.closedBall (ctr D) (1 / 4) := (bump D).tsupport_eq

/-- A point lies in the support of at most one translated bump. -/
private lemma cell_unique {D K : ℕ} {y : Fin D → ℝ} {β γ : Fin D → Fin K}
    (hβ : y - cellVec β ∈ Metric.closedBall (ctr D) (1 / 4))
    (hγ : y - cellVec γ ∈ Metric.closedBall (ctr D) (1 / 4)) : β = γ := by
  funext j
  rw [Metric.mem_closedBall, dist_eq_norm] at hβ hγ
  have h1 := (norm_le_pi_norm (y - cellVec β - ctr D) j).trans hβ
  have h2 := (norm_le_pi_norm (y - cellVec γ - ctr D) j).trans hγ
  simp only [Pi.sub_apply, cellVec, ctr, Real.norm_eq_abs, abs_le] at h1 h2
  apply Fin.ext
  rcases lt_trichotomy (β j : ℕ) (γ j) with h | h | h
  · have : ((β j : ℕ) : ℝ) + 1 ≤ (γ j : ℕ) := by exact_mod_cast h
    linarith
  · exact h
  · have : ((γ j : ℕ) : ℝ) + 1 ≤ (β j : ℕ) := by exact_mod_cast h
    linarith

private lemma contDiffAt_of_smooth {D : ℕ} {f : (Fin D → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (x : Fin D → ℝ) : ContDiffAt ℝ n f x :=
  (hf.of_le (by exact_mod_cast le_top)).contDiffAt

private lemma bumpSum_contDiff {D K : ℕ} (w : (Fin D → Fin K) → ℝ) :
    ContDiff ℝ ∞ (bumpSum w) := by
  unfold bumpSum
  exact ContDiff.sum fun β _ ↦ contDiff_const.mul
    ((bump D).contDiff.comp (contDiff_id.sub contDiff_const))

/-- Derivative bound for the bump sum with weights in `[-1, 1]`. -/
private lemma norm_iteratedFDeriv_bumpSum_le {D K : ℕ} {w : (Fin D → Fin K) → ℝ}
    (hw : ∀ β, |w β| ≤ 1) (k : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, ‖iteratedFDeriv ℝ k (bump D) y‖ ≤ M) (y : Fin D → ℝ) :
    ‖iteratedFDeriv ℝ k (bumpSum w) y‖ ≤ M := by
  have hexp : iteratedFDeriv ℝ k (bumpSum w) y =
      ∑ β, w β • iteratedFDeriv ℝ k (bump D) (y - cellVec β) := by
    have hterm : ∀ β : Fin D → Fin K, ContDiff ℝ ∞ (fun z ↦ bump D (z - cellVec β)) :=
      fun β ↦ (bump D).contDiff.comp (contDiff_id.sub contDiff_const)
    -- unfold the bump sum
    change iteratedFDeriv ℝ k (fun z ↦ ∑ β, w β • bump D (z - cellVec β)) y = _
    rw [iteratedFDeriv_fun_sum_apply (f := fun β z ↦ w β • bump D (z - cellVec β))
      (fun β _ ↦ contDiffAt_of_smooth ((hterm β).const_smul (w β)) k y)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [iteratedFDeriv_const_smul_apply' (contDiffAt_of_smooth (hterm β) k y)]
    congr 1
    exact iteratedFDeriv_comp_sub k (cellVec β) y
  rw [hexp]
  have hsupp : ∀ β : Fin D → Fin K, iteratedFDeriv ℝ k (bump D) (y - cellVec β) ≠ 0 →
      y - cellVec β ∈ Metric.closedBall (ctr D) (1 / 4) := fun β h ↦ by
    rw [← tsupport_bump]
    exact support_iteratedFDeriv_subset k h
  by_cases h : ∃ β : Fin D → Fin K, iteratedFDeriv ℝ k (bump D) (y - cellVec β) ≠ 0
  · obtain ⟨β, hβ⟩ := h
    rw [Finset.sum_eq_single β (fun γ _ hγ ↦ ?_) (fun h ↦ absurd (Finset.mem_univ β) h)]
    · rw [norm_smul, Real.norm_eq_abs]
      calc |w β| * ‖iteratedFDeriv ℝ k (bump D) (y - cellVec β)‖ ≤ 1 * M :=
            mul_le_mul (hw β) (hM _) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    · by_contra hne
      have hne' : iteratedFDeriv ℝ k (bump D) (y - cellVec γ) ≠ 0 := fun h0 ↦
        hne (by rw [h0, smul_zero])
      exact hγ (cell_unique (hsupp γ hne') (hsupp β hβ))
  · push Not at h
    rw [Finset.sum_eq_zero fun β _ ↦ by rw [h β, smul_zero], norm_zero]
    exact hM0

/-- Derivative bound for the rescaled bump sum. -/
private lemma norm_iteratedFDeriv_bumpFn_le {D K : ℕ} {w : (Fin D → Fin K) → ℝ}
    (hw : ∀ β, |w β| ≤ 1) (A : ℝ) (k : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, ‖iteratedFDeriv ℝ k (bump D) y‖ ≤ M) (x : Fin D → ℝ) :
    ‖iteratedFDeriv ℝ k (bumpFn A K w) x‖ ≤ |A| * (K : ℝ) ^ k * M := by
  set L : (Fin D → ℝ) →L[ℝ] (Fin D → ℝ) := (K : ℝ) • ContinuousLinearMap.id ℝ _
  have hfun : bumpFn A K w = fun x ↦ A • (bumpSum w ∘ L) x := rfl
  have hL : ‖L‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg K) fun z ↦ ?_
    simp [L, norm_smul]
  rw [hfun, iteratedFDeriv_const_smul_apply'
      (contDiffAt_of_smooth ((bumpSum_contDiff w).comp L.contDiff) k x),
    L.iteratedFDeriv_comp_right (bumpSum_contDiff w) x (by exact_mod_cast le_top),
    norm_smul, Real.norm_eq_abs, mul_assoc]
  gcongr
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hL k)
    (norm_iteratedFDeriv_bumpSum_le hw k hM0 hM _) (norm_nonneg _) (by positivity)

/-- The rescaled bump sum with amplitude `a K^{-s}` lies in the Hölder ball when `2 a M ≤ 1`,
`M` bounding the derivatives of the bump up to order `⌈s⌉ - 1 + 1`. -/
private lemma bumpFn_mem_holderClass {D : ℕ} {s : ℝ} (hs : 0 < s) {K : ℕ} (hK : 1 ≤ K)
    {w : (Fin D → Fin K) → ℝ} (hw : ∀ β, |w β| ≤ 1) {a M : ℝ} (ha : 0 ≤ a) (hM0 : 0 ≤ M)
    (haM : 2 * (a * M) ≤ 1)
    (hM : ∀ k ≤ ⌈s⌉₊ - 1 + 1, ∀ y, ‖iteratedFDeriv ℝ k (bump D) y‖ ≤ M) :
    bumpFn (a * (K : ℝ) ^ (-s)) K w ∈ holderClass s 1 (0 : Fin D → ℝ) 1 := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hsm : ContDiff ℝ ∞ (bumpFn (a * (K : ℝ) ^ (-s)) K w) := by
    have hL : ContDiff ℝ ∞ (fun x : Fin D → ℝ ↦ (K : ℝ) • x) := contDiff_id.const_smul (K : ℝ)
    exact contDiff_const.mul ((bumpSum_contDiff w).comp hL)
  refine holder_of_bounds hs hsm hK1 (mul_nonneg ha hM0) haM fun k hk x ↦ ?_
  refine (norm_iteratedFDeriv_bumpFn_le hw _ k hM0 (hM k hk) x).trans (le_of_eq ?_)
  rw [abs_of_nonneg (mul_nonneg ha (Real.rpow_nonneg hK0.le _)), sub_eq_add_neg,
    Real.rpow_add hK0, Real.rpow_natCast]
  ring

/-- The center of the grid cell `β` lies in the unit cube. -/
private lemma cellCenter_mem {D K : ℕ} (hK : 1 ≤ K) (β : Fin D → Fin K) :
    (K : ℝ)⁻¹ • (cellVec β + ctr D) ∈ unitCube D := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  constructor <;> intro j <;>
    simp only [Pi.smul_apply, Pi.add_apply, cellVec, ctr, smul_eq_mul, Pi.zero_apply,
      Pi.one_apply]
  · positivity
  · have hβ : ((β j : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast (β j).isLt
    rw [inv_mul_le_iff₀ hK0]
    linarith

/-- The value of the rescaled bump sum at the center of the grid cell `β` is `A w_β`. -/
private lemma bumpFn_cellCenter {D K : ℕ} (hK : 1 ≤ K) (A : ℝ) (w : (Fin D → Fin K) → ℝ)
    (β : Fin D → Fin K) : bumpFn A K w ((K : ℝ)⁻¹ • (cellVec β + ctr D)) = A * w β := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have hc : ctr D ∈ Metric.closedBall (ctr D) (1 / 4) := Metric.mem_closedBall_self (by norm_num)
  rw [bumpFn, smul_inv_smul₀ hK0, bumpSum, Finset.sum_eq_single β]
  · rw [add_sub_cancel_left, (bump D).one_of_mem_closedBall
      (Metric.mem_closedBall_self (by norm_num [bump])), mul_one]
  · intro γ _ hγ
    have h0 : bump D (cellVec β + ctr D - cellVec γ) = 0 := by
      by_contra hne
      have hmem := subset_tsupport _ (Function.mem_support.mpr hne)
      rw [tsupport_bump] at hmem
      have hβ : cellVec β + ctr D - cellVec β ∈ Metric.closedBall (ctr D) (1 / 4) := by
        rwa [add_sub_cancel_left]
      exact hγ (cell_unique hmem hβ)
    rw [h0, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ β) h

/-! ### Packing lower bounds for covering numbers -/

/-- A finite family of members of `H` that is pairwise `> 2ε` apart at some point of the cube
forces `𝒩(ε, H) ≥` its cardinality. -/
private lemma card_le_coveringNumber {D : ℕ} {ι : Type*} [Fintype ι]
    {H : Set ((Fin D → ℝ) → ℝ)} (F : ι → (Fin D → ℝ) → ℝ) (hF : ∀ i, F i ∈ H) {ε : ℝ}
    (hε : 0 ≤ ε) (hsep : ∀ i j, i ≠ j → ∃ x ∈ unitCube D, 2 * ε < |F i x - F j x|) :
    (Fintype.card ι : ℝ≥0∞) ≤ coveringNumber ε H := by
  refine le_iInf₂ fun G hG ↦ ?_
  choose g hgG hg using fun i ↦ hG (F i) (hF i)
  have hpt : ∀ i, ∀ x ∈ unitCube D, |F i x - g i x| ≤ ε := fun i x hx ↦ by
    have h := (le_iSup₂ (f := fun x (_ : x ∈ unitCube D) ↦ ENNReal.ofReal |F i x - g i x|)
      x hx).trans (hg i)
    exact (ENNReal.ofReal_le_ofReal_iff hε).mp h
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hx, hlt⟩ := hsep i j hne
    have h1 := hpt i x hx
    have h2 := hpt j x hx
    rw [← hij, abs_sub_comm] at h2
    linarith [abs_sub_le (F i x) (g i x) (F j x)]
  have hcard := Finset.card_le_card_of_injOn g (s := Finset.univ) (fun i _ ↦ hgG i)
    hinj.injOn
  rw [Finset.card_univ] at hcard
  exact_mod_cast hcard

/-- Converting a covering-number lower bound into a metric-entropy lower bound. -/
private lemma log_le_metricEntropy {D : ℕ} {H : Set ((Fin D → ℝ) → ℝ)} {ε : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (h : (n : ℝ≥0∞) ≤ coveringNumber ε H) :
    ((Real.log n : ℝ) : EReal) ≤ metricEntropy ε H := by
  rw [metricEntropy, ← ENNReal.log_ofReal_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
  exact ENNReal.log_le_log h

/-- The constant `c` lies in the Hölder ball when `|c| ≤ 1`. -/
private lemma const_mem_holderClass {D : ℕ} (s : ℝ) {c : ℝ} (hc : |c| ≤ 1) :
    (fun _ : Fin D → ℝ ↦ c) ∈ holderClass s 1 (0 : Fin D → ℝ) 1 := by
  have hP : ∀ (α : Fin D → ℕ) (x : Fin D → ℝ), x ∈ unitCube D →
      multiIndexPartial α (fun _ ↦ c) (Set.Icc 0 1) x =
        if (multiIndexDirs α).length = 0 then c else 0 := by
    intro α x hx
    rw [multiIndexPartial, iteratedFDerivWithin_eq_iteratedFDeriv
      (uniqueDiffOn_unitCube D) contDiffAt_const hx]
    split_ifs with h
    · have h0 : ∀ n (v : Fin n → Fin D → ℝ), n = 0 →
          iteratedFDeriv ℝ n (fun _ : Fin D → ℝ ↦ c) x v = c := by
        rintro n v rfl
        rw [iteratedFDeriv_zero_apply]
      exact h0 _ _ h
    · rw [iteratedFDeriv_const_of_ne h, Pi.zero_apply, zero_apply]
  refine ⟨contDiffOn_const, fun α _ x hx ↦ ?_, fun α _ x hx y hy _ ↦ ?_⟩
  · rw [hP α x hx]
    split_ifs
    · exact hc
    · rw [abs_zero]; exact zero_le_one
  · rw [hP α x hx, hP α y hy, sub_self, abs_zero, zero_div]
    exact zero_le_one

/-- The packing bound: there is `a > 0` such that for every `K ≥ 1` and `0 ≤ ε < a K^{-s}`,
`log 𝒩(ε, 𝓗₁^s([0,1]^D)) ≥ K^D log 2`. -/
private lemma packing_bound {D : ℕ} {s : ℝ} (hs : 0 < s) :
    ∃ a : ℝ, 0 < a ∧ ∀ K : ℕ, 1 ≤ K → ∀ ε : ℝ, 0 ≤ ε → ε < a * (K : ℝ) ^ (-s) →
      ((((K ^ D : ℕ) : ℝ) * Real.log 2 : ℝ) : EReal) ≤
        metricEntropy ε (holderClass s 1 (0 : Fin D → ℝ) 1) := by
  obtain ⟨M, hM0, hM⟩ :=
    (bump D).hasCompactSupport.exists_bound_iteratedFDeriv (bump D).contDiff (⌈s⌉₊ - 1 + 1)
  refine ⟨1 / (2 * (M + 1)), by positivity, fun K hK ε hε hεa ↦ ?_⟩
  set a : ℝ := 1 / (2 * (M + 1)) with ha_def
  have ha : 0 < a := by positivity
  have haM : 2 * (a * M) ≤ 1 := by
    have h1 : a * (2 * (M + 1)) = 1 := by rw [ha_def]; field_simp
    nlinarith
  set w : ((Fin D → Fin K) → Bool) → (Fin D → Fin K) → ℝ :=
    fun σ β ↦ if σ β then 1 else -1 with hw_def
  have hw : ∀ σ β, |w σ β| ≤ 1 := by
    intro σ β
    simp only [hw_def]
    split_ifs <;> norm_num
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set A := a * (K : ℝ) ^ (-s) with hA_def
  have hA : 0 < A := mul_pos ha (Real.rpow_pos_of_pos hK0 _)
  have hcard := card_le_coveringNumber (fun σ ↦ bumpFn A K (w σ))
    (fun σ ↦ bumpFn_mem_holderClass hs hK (hw σ) ha.le hM0 haM hM) hε ?_
  · have hc : Fintype.card ((Fin D → Fin K) → Bool) = 2 ^ (K ^ D) := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hc] at hcard
    have h := log_le_metricEntropy Nat.one_le_two_pow hcard
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  · intro σ τ hne
    obtain ⟨β, hβ⟩ := Function.ne_iff.mp hne
    refine ⟨_, cellCenter_mem hK β, ?_⟩
    rw [bumpFn_cellCenter hK, bumpFn_cellCenter hK, ← mul_sub, abs_mul, abs_of_pos hA]
    have h2 : |w σ β - w τ β| = 2 := by
      simp only [hw_def]
      revert hβ
      cases σ β <;> cases τ β <;> norm_num
    rw [h2]
    linarith

/-- The two constants `±1` give `log 𝒩(ε, 𝓗₁^s([0,1]^D)) ≥ log 2` for `0 ≤ ε < 1`. -/
private lemma log_two_le_metricEntropy {D : ℕ} (s : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ((Real.log 2 : ℝ) : EReal) ≤ metricEntropy ε (holderClass s 1 (0 : Fin D → ℝ) 1) := by
  have hcard := card_le_coveringNumber (D := D)
    (fun b : Bool ↦ fun _ : Fin D → ℝ ↦ if b then (1 : ℝ) else -1)
    (fun b ↦ const_mem_holderClass s (by split_ifs <;> norm_num)) hε0 ?_
  · rw [Fintype.card_bool] at hcard
    exact_mod_cast log_le_metricEntropy (by norm_num) hcard
  · intro b b' hne
    refine ⟨0, Set.left_mem_Icc.mpr zero_le_one, ?_⟩
    revert hne
    cases b <;> cases b' <;> norm_num <;> linarith

/-- For `ε > a / 2` the claimed lower bound is at most `log 2`. -/
private lemma entropy_bound_le_log_two {D : ℕ} {s a ε : ℝ} (hs : 0 < s) (ha2 : 0 < a / 2)
    (hbig : a / 2 < ε) :
    Real.log 2 * (1 / 2) ^ D * (a / 2) ^ ((D : ℝ) / s) * ε ^ (-((D : ℝ) / s)) ≤
      Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hDs : 0 ≤ (D : ℝ) / s := by positivity
  have h1 : ε ^ (-((D : ℝ) / s)) ≤ (a / 2) ^ (-((D : ℝ) / s)) :=
    Real.rpow_le_rpow_of_nonpos ha2 hbig.le (by linarith)
  have h2 : (a / 2) ^ ((D : ℝ) / s) * (a / 2) ^ (-((D : ℝ) / s)) = 1 := by
    rw [Real.rpow_neg ha2.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos ha2 _).ne']
  have h3 : (1 / 2 : ℝ) ^ D ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp : 0 ≤ (a / 2) ^ ((D : ℝ) / s) := Real.rpow_nonneg ha2.le _
  calc Real.log 2 * (1 / 2) ^ D * (a / 2) ^ ((D : ℝ) / s) * ε ^ (-((D : ℝ) / s))
      ≤ Real.log 2 * (1 / 2) ^ D * (a / 2) ^ ((D : ℝ) / s) * (a / 2) ^ (-((D : ℝ) / s)) := by
        gcongr
    _ = Real.log 2 * (1 / 2) ^ D := by rw [mul_assoc _ ((a / 2) ^ _), h2, mul_one]
    _ ≤ Real.log 2 := by nlinarith

/-- Lower entropy bound for the Hölder ball: for `s > 0` and `D ≥ 1` there is `c > 0` with
`log 𝒩(ε, 𝓗₁^s([0,1]^D), ‖·‖_∞) ≥ c ε^{-D/s}` for all `ε ∈ (0, 1)`. -/
theorem holderClass_metricEntropy_ge (s : ℝ) (hs : 0 < s) (D : ℕ) (hD : 1 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ((c * ε ^ (-((D : ℝ) / s)) : ℝ) : EReal) ≤
        metricEntropy ε (holderClass s 1 (0 : Fin D → ℝ) 1) := by
  obtain ⟨a, ha, hpack⟩ := packing_bound (D := D) hs
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha2 : 0 < a / 2 := by positivity
  refine ⟨Real.log 2 * (1 / 2) ^ D * (a / 2) ^ ((D : ℝ) / s), by positivity,
    fun ε hε0 hε1 ↦ ?_⟩
  have hDs : 0 ≤ (D : ℝ) / s := by positivity
  rcases lt_or_ge (a / 2) ε with hbig | hsmall
  · refine le_trans ?_ (log_two_le_metricEntropy s hε0.le hε1)
    exact EReal.coe_le_coe_iff.mpr (entropy_bound_le_log_two hs ha2 hbig)
  · set t := (a / 2 / ε) ^ s⁻¹ with ht_def
    have hq : 1 ≤ a / 2 / ε := by rw [le_div_iff₀ hε0]; linarith
    have ht1 : 1 ≤ t := Real.one_le_rpow hq (by positivity)
    set K := ⌊t⌋₊ with hK_def
    have hK1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast ht1)
    have hKt : (K : ℝ) ≤ t := Nat.floor_le (by linarith)
    have htK : t < K + 1 := Nat.lt_floor_add_one t
    have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have hK0 : (0 : ℝ) < K := by linarith
    have hts : t ^ s = a / 2 / ε := Real.rpow_inv_rpow (by linarith) hs.ne'
    have hKs : (K : ℝ) ^ s ≤ a / 2 / ε := hts ▸ Real.rpow_le_rpow hK0.le hKt hs.le
    have hKs0 : 0 < (K : ℝ) ^ s := Real.rpow_pos_of_pos hK0 s
    have hlt : ε < a * (K : ℝ) ^ (-s) := by
      rw [Real.rpow_neg hK0.le, ← div_eq_mul_inv, lt_div_iff₀ hKs0]
      rw [le_div_iff₀ hε0] at hKs
      linarith
    refine le_trans ?_ (hpack K hK1 ε hε0.le hlt)
    refine EReal.coe_le_coe_iff.mpr ?_
    have htD : t ^ D = (a / 2) ^ ((D : ℝ) / s) * ε ^ (-((D : ℝ) / s)) := by
      rw [ht_def, ← Real.rpow_mul_natCast (by positivity), Real.div_rpow ha2.le hε0.le,
        Real.rpow_neg hε0.le, div_eq_mul_inv, inv_mul_eq_div]
    have hKD : (t / 2) ^ D ≤ (K : ℝ) ^ D :=
      pow_le_pow_left₀ (by positivity) (by linarith) D
    rw [div_pow, htD] at hKD
    rw [Nat.cast_pow]
    calc Real.log 2 * (1 / 2) ^ D * (a / 2) ^ ((D : ℝ) / s) * ε ^ (-((D : ℝ) / s))
        = Real.log 2 * ((a / 2) ^ ((D : ℝ) / s) * ε ^ (-((D : ℝ) / s)) / 2 ^ D) := by
          rw [one_div_pow]; ring
      _ ≤ Real.log 2 * (K : ℝ) ^ D := by gcongr
      _ = (K : ℝ) ^ D * Real.log 2 := mul_comm _ _

end Papers.arxiv_2610_22693
