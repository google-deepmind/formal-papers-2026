/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EffectiveTraceRows
public import Papers.arxiv_2612_50207.EffectiveTraceRowError
public import Papers.arxiv_2612_50207.EffectiveTraceContinuousLimit
public import Papers.arxiv_2612_50207.EffectiveTraceTails
public import Papers.arxiv_2612_50207.GaussianBulkTraceConvergence
import Mathlib.Tactic.Linarith

/-! # The four normalized bulk traces in the empirical signal Schur complement -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- The replacement by F evaluated at the two observed marginal traces has the same
finite-sample mean absolute error bound in every entry. Both traces use divisor n. -/
theorem gaussian_effectiveBlock_trace_mean_le {p q m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n) (hm : 0 < m)
    (Z : Ω → Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (hZ : HasLaw (fun ω (k : Fin m × (Fin p ⊕ Fin q)) ↦ Z ω k.1 k.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) P) (a b : Fin 2)
    {x y ℓ t D : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 < t)
    (hD : (p : ℝ) + q ≤ D*n) :
    let err := fun ω ↦
      let u := bulkResolventTraces n (Z ω) x y t
      |(effectiveBlock n x y t a b (Z ω)).trace/n - ((m : ℝ)/n)*dysonTraceMatrix t u.1 u.2 a b|
    Integrable err P ∧ (∫ ω, err ω ∂P) ≤ ((m : ℝ)/n) *
      (effectiveRowErrorConstant t ℓ D / Real.sqrt (n : ℝ)) := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ r =>
    have heq (ω : Ω) : (effectiveBlock n x y t a b (Z ω)).trace/n -
        (((r+1 : ℕ) : ℝ)/n)*dysonTraceMatrix t (bulkResolventTraces n (Z ω) x y t).1
        (bulkResolventTraces n (Z ω) x y t).2 a b = effectiveRowError n (Z ω) x y t a b :=
      effectiveBlock_trace_sub_dyson_eq n (Z ω) (hℓ.trans_le hx) (hℓ.trans_le hy) ht.le a b
    simpa only [heq] using gaussian_effectiveRowError_mean_le n hn Z hZ a b hℓ hx hy ht hD

variable {p q m : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "K" n => Fin (p n) ⊕ Fin (q n)

/-- At a fixed level above one each normalized effective-block trace converges in
probability to its entry of the exterior Dyson matrix F. -/
theorem gaussian_effectiveBlock_trace_tendsto (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (Z : ∀ n, Ω n → Matrix (Fin (m n)) (K n) ℝ)
    (hZ : ∀ᶠ n in atTop, HasLaw (fun ω (k : Fin (m n) × K n) ↦ Z n ω k.1 k.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) (P n))
    {g k x y t : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (ht : 1 < t)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (hm : Tendsto (fun n ↦ (m n : ℝ)/n) atTop (𝓝 1)) (i j : Fin 2) :
    let u := exteriorTracePair g k x y t
    TendsToZeroInProbability P (fun n ω ↦
      (effectiveBlock n x y t i j (Z n ω)).trace/n - dysonTraceMatrix t u.1 u.2 i j) := by
  let ℓ := min x y
  let D := g+k+1
  let C := effectiveRowErrorConstant t ℓ D
  let z := fun n (ω : Ω n) ↦ bulkResolventTraces n (Z n ω) x y t
  let A := fun n (ω : Ω n) ↦ (effectiveBlock n x y t i j (Z n ω)).trace/n
  let B := fun n (ω : Ω n) ↦ ((m n : ℝ)/n) * dysonTraceMatrix t (z n ω).1 (z n ω).2 i j
  have hs := (hp.add hq).eventually_lt_const (show g+k < D by dsimp [D]; linarith)
  have hf : ∀ᶠ n in atTop,
      Integrable (fun ω ↦ |A n ω-B n ω|) (P n) ∧
      (∫ ω, |A n ω-B n ω| ∂P n) ≤ ((m n : ℝ)/n) * (C / Real.sqrt (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0, hm.eventually_const_lt zero_lt_one, hs, hZ]
      with n hn hrow hdim hlaw
    have hpos : 0 < m n := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hrow
    have hd : (p n : ℝ) + q n ≤ D*n :=
      (div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))).mp (by rw [add_div]; exact hdim.le)
    exact gaussian_effectiveBlock_trace_mean_le n hn hpos (Z n) hlaw i j
      (lt_min hx hy) (min_le_left x y) (min_le_right x y) ht hd
  have hsqrt : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ ↦ ((m n : ℝ)/n) * (C / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hm.mul (hsqrt.const_mul C)
  have hpairs := gaussian_bulkResolventTraces_tendsto_exterior P Z hZ hg hk hx hy ht hp hq hm
  apply trace_tendsto_of_mean_replacement P A B _ (hf.mono fun _ h ↦ h.1) _
    (dysonTraceMatrix_entry_tendsto_exterior P z hpairs hm hg hk hx hy ht i j)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (hf.mono fun _ h ↦ h.2)

/-- Simultaneous convergence of the four traces. The event tests all entries of
the empirical matrix computed from the same bulk design. -/
theorem gaussian_effectiveBlock_traces_joint (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (Z : ∀ n, Ω n → Matrix (Fin (m n)) (K n) ℝ)
    (hZ : ∀ᶠ n in atTop, HasLaw (fun ω (k : Fin (m n) × K n) ↦ Z n ω k.1 k.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) (P n))
    {g k x y t : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (ht : 1 < t)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (hm : Tendsto (fun n ↦ (m n : ℝ)/n) atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    let u := exteriorTracePair g k x y t
    Tendsto (fun n ↦ P n {ω | ∃ i j, ε ≤ |(effectiveBlock n x y t i j (Z n ω)).trace/n -
      dysonTraceMatrix t u.1 u.2 i j|}) atTop (𝓝 0) :=
  four_trace_tails P _ (gaussian_effectiveBlock_trace_tendsto P Z hZ hg hk hx hy ht hp hq hm) hε

/-- For either centering convention the Gaussian model supplies both inputs for the
exterior Schur theorem at this level, with margin t−1 and the original divisor n. -/
theorem PairedBulkRestoration.effective_trace_limits {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (Fin (p n+1) ⊕ Fin (q n+1)) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) {g k x y t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (ht : 1 < t)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (c : Bool) :
    let u := exteriorTracePair g k x y t
    HasExteriorBulkLimits P (B.noise c) x y t (t-1) (dysonTraceMatrix t u.1 u.2) := by
  have hlaw : ∀ᶠ n in atTop, HasLaw
      (fun ω (k : Fin (bulkRowCount c n) × K n) ↦ B.noise c n ω k.1 k.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) (P n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    obtain ⟨H, hH⟩ := B.restore c n hn
    simpa only [← hH] using H.noise_law
  constructor
  · convert (tendsto_const_nhds (x := (0 : ENNReal))) using 1
    funext n
    have hempty : {ω | ¬ BulkExterior n x y t (t-1) (B.noise c n ω)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun ω h ↦ h (bulkExterior_above_one n _ hx hy ht).2)
    rw [hempty, measure_empty]
  · intro i j ε hε
    have h := gaussian_effectiveBlock_trace_tendsto P (B.noise c) hlaw hg hk hx hy ht hp hq
      (bulkRowCount_div_tendsto_one c) i j ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      (fun _ ↦ measure_mono fun _ hw ↦ hw.2)

/-- For proportional noise dimensions, an exterior margin and the four bulk trace
limits give the Schur limit for the original observations under either centering convention. -/
theorem PairedBulkRestoration.schur_limit_of_bulk_limits {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (Fin (p n+1) ⊕ Fin (q n+1)) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) (hρ : |ρ| ≤ 1) {g k x y t δ : ℝ}
    {F : Matrix (Fin 2) (Fin 2) ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (c : Bool) (hδ : 0 < δ)
    (hl : HasExteriorBulkLimits P (B.noise c) x y t δ F) :
    HasExteriorSchurLimit P (T c) B.rotation (fun n ↦ order (p n) (q n)) x y t
      (schurFromTraces x y t ρ F) := by
  let D := g+k+1
  have hD : 0 < D := by dsimp [D]; positivity
  have hs := (hp.add hq).eventually_lt_const (show g+k < D by dsimp [D]; linarith)
  have hdim : ∀ᶠ n in atTop, 0 < Fintype.card (K n) ∧
      (Fintype.card (K n) : ℝ) ≤ (2*D) * bulkRowCount c n := by
    filter_upwards [hp.eventually_const_lt hg, hs, eventually_ge_atTop (2 : ℕ)] with n hpos hn hn₂
    have hp₀ : 0 < p n := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hpos
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum : (p n : ℝ) + q n ≤ D*n :=
      (div_le_iff₀ hn₀).mp (by rw [add_div]; exact hn.le)
    have hr : n ≤ 2 * bulkRowCount c n := by cases c <;> simp [bulkRowCount] <;> omega
    have hr' : (n : ℝ) ≤ 2 * (bulkRowCount c n : ℝ) := by exact_mod_cast hr
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    exact ⟨by omega, hsum.trans ((mul_le_mul_of_nonneg_left hr' hD.le).trans_eq (by ring))⟩
  have hr (n : ℕ) : bulkRowCount c n ≤ n := by cases c <;> simp [bulkRowCount]
  have hrgrow : Tendsto (bulkRowCount c) atTop atTop := by
    cases c
    · exact tendsto_id
    · exact tendsto_sub_atTop_nat 1
  exact hl.schur_limit ((eventually_gt_atTop 0).mono fun n hn ↦ B.restore c n hn)
    hρ hx hy hδ (.of_forall hr) hrgrow (by positivity) hdim

/-- Above one, every fixed pair of positive penalties gives the exterior Schur
limit for both centering conventions on a common restoration. -/
theorem PairedBulkRestoration.schur_limit_above_one {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {T : Bool → ∀ n, Ω n → Matrix (Fin n) (Fin (p n+1) ⊕ Fin (q n+1)) ℝ} {ρ : ℝ}
    (B : PairedBulkRestoration P T ρ) (hρ : |ρ| ≤ 1) {g k x y t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (ht : 1 < t)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (c : Bool) :
    let u := exteriorTracePair g k x y t
    HasExteriorSchurLimit P (T c) B.rotation (fun n ↦ order (p n) (q n)) x y t
      (schurFromTraces x y t ρ (dysonTraceMatrix t u.1 u.2)) :=
  B.schur_limit_of_bulk_limits hρ hg hk hx hy hp hq c (sub_pos.mpr ht)
    (B.effective_trace_limits hg hk hx hy ht hp hq c)

/-- For independent observations from the spherical one-pair Gaussian model, a single
restoration realizes the exterior Schur limits for both choices of centering. -/
theorem gaussian_paired_schur_limit_above_one (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
    (μ : ∀ n, EuclideanSpace ℝ (Fin (p n+1) ⊕ Fin (q n+1)))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n a, HasLaw (R n a) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n)) :
    ∃ B : PairedBulkRestoration P (fun c n ↦ ccaAnalysisRows (R n) (μ n) c) ρ,
      ∀ {g k x y t : ℝ}, 0 < g → 0 < k → 0 < x → 0 < y → 1 < t →
        Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g) →
        Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k) →
        ∀ c, let z := exteriorTracePair g k x y t
          HasExteriorSchurLimit P (fun n ↦ ccaAnalysisRows (R n) (μ n) c) B.rotation
            (fun n ↦ order (p n) (q n)) x y t
            (schurFromTraces x y t ρ (dysonTraceMatrix t z.1 z.2)) := by
  obtain ⟨B⟩ := gaussian_paired_bulk_restoration P R μ u v hu hv hρ hi hl
  exact ⟨B, fun {_ _ _ _ _} hg hk hx hy ht hp hq c ↦
    B.schur_limit_above_one hρ.le hg hk hx hy ht hp hq c⟩

end Papers.arxiv_2612_50207.SphericalDesign
