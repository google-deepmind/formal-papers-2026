module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.PlantedPinningConc
public import Papers.arxiv_2610_40510.PlantedPinningProfiles
public import Papers.arxiv_2610_40510.RSMeasureProperties

/-!
# Discrete Entropy, Pinsker's Inequality, Pinned PMFs, and Chain Rule (Appendix E.2)

Information-theoretic foundation for **Lemma E.4 (`lem:rsb-finite-pinning`)** of
Chen–Wang–Zhang, *Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking
Threshold* (arXiv:2610.40510v2):

1. Discrete Shannon entropy, KL divergence, and Pinsker's inequality (`discrete_pinsker`).
2. Pinned conditional PMFs (`pinnedPMF`), tower property, and conditional site entropy
   (`condSiteEntropy`, `condSiteEntropy_insert_le`).
3. Exact chain rule for `k`-point KL divergence on injective vertex tuples
   (`discreteKL_marginalK_chain_rule`).
-/

public section

namespace Papers.arxiv_2610_40510

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators ENNReal Finset Nat ProbabilityTheory

/-! ### 1. Discrete Shannon entropy, KL divergence, and Pinsker's inequality -/

section DiscreteInfoTheory

/-- Discrete Shannon entropy `H(p) = - ∑_x p(x) log p(x)` (natural logarithm; `0 log 0 = 0`). -/
@[expose] noncomputable def discreteEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  -∑ x : α, p x * Real.log (p x)

/-- Discrete Kullback–Leibler divergence `D_KL(p ‖ q) = ∑_x p(x) log(p(x) / q(x))`. -/
@[expose] noncomputable def discreteKL {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x : α, p x * Real.log (p x / q x)

/-- Discrete Shannon entropy of a finite PMF is nonnegative. -/
theorem discreteEntropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : α, p x = 1) : 0 ≤ discreteEntropy p := by
  rw [discreteEntropy, neg_nonneg]
  refine Finset.sum_nonpos fun x _ => ?_
  by_cases hx : p x = 0
  · simp [hx]
  · have hpos : 0 < p x := lt_of_le_of_ne (hp0 x) (Ne.symm hx)
    have hle1 : p x ≤ 1 := hp1 ▸ Finset.single_le_sum (fun y _ => hp0 y) (Finset.mem_univ x)
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hle1)

/-- Discrete Shannon entropy of a finite PMF on `α` is at most `log |α|`. -/
theorem discreteEntropy_le_log_card {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : α, p x = 1) :
    discreteEntropy p ≤ Real.log (Fintype.card α : ℝ) := by
  have hc : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ x : α, -(p x * Real.log (p x)) - p x * Real.log (Fintype.card α : ℝ) ≤
      1 / (Fintype.card α : ℝ) - p x := fun x => by
    by_cases hx : p x = 0
    · simp only [hx, zero_mul, neg_zero, sub_zero, sub_self]; positivity
    · have hpos : 0 < p x := lt_of_le_of_ne (hp0 x) (Ne.symm hx)
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / ((Fintype.card α : ℝ) * p x))
      rw [one_div, Real.log_inv, Real.log_mul hc.ne' hpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hrhs : p x * (((Fintype.card α : ℝ) * p x)⁻¹ - 1) =
          1 / (Fintype.card α : ℝ) - p x := by field_simp [hc.ne', hpos.ne']
      linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib, hp1, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [mul_one_div_cancel hc.ne', sub_self] at hsum
  rw [discreteEntropy]; linarith

/-- A point-mass PMF has zero discrete Shannon entropy. -/
theorem discreteEntropy_eq_zero_of_pointMass {α : Type*} [Fintype α] {p : α → ℝ} {a : α}
    (ha : p a = 1) (h0 : ∀ x, x ≠ a → p x = 0) : discreteEntropy p = 0 := by
  rw [discreteEntropy, neg_eq_zero]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hxa : x = a
  · subst hxa; simp [ha]
  · simp [h0 x hxa]

private lemma discrete_donsker_varadhan {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : α, p x = 1)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x : α, q x = 1)
    (hac : ∀ x, 0 < p x → 0 < q x) (f : α → ℝ) :
    (∑ x : α, p x * f x) - Real.log (∑ x : α, q x * Real.exp (f x)) ≤ discreteKL p q := by
  let Z : ℝ := ∑ x : α, q x * Real.exp (f x)
  have hZ : 0 < Z := by
    obtain ⟨x₀, -, hx₀⟩ : ∃ x ∈ (Finset.univ : Finset α), 0 < q x := by
      by_contra hall; push Not at hall
      have h0 : ∑ x : α, q x = 0 :=
        Finset.sum_eq_zero fun x _ => le_antisymm (hall x (Finset.mem_univ x)) (hq0 x)
      linarith
    exact Finset.sum_pos' (fun x _ => mul_nonneg (hq0 x) (Real.exp_pos _).le)
      ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (Real.exp_pos _)⟩
  let r : α → ℝ := fun x => q x * Real.exp (f x) / Z
  have hr_sum : ∑ x : α, r x = 1 := by simp only [r, ← Finset.sum_div]; exact div_self hZ.ne'
  have hterm : ∀ x : α, p x * f x - p x * Real.log Z - p x * Real.log (p x / q x) ≤
      r x - p x := fun x => by
    by_cases hx : p x = 0
    · simp only [hx, zero_mul, sub_zero]
      exact div_nonneg (mul_nonneg (hq0 x) (Real.exp_pos _).le) hZ.le
    · have hpx : 0 < p x := lt_of_le_of_ne (hp0 x) (Ne.symm hx)
      have hqx : 0 < q x := hac x hpx
      have hrx : 0 < r x := div_pos (mul_pos hqx (Real.exp_pos _)) hZ
      have hlog := Real.log_le_sub_one_of_pos (div_pos hrx hpx)
      have hlog_eq : Real.log (r x / p x) = f x - Real.log Z - Real.log (p x / q x) := by
        rw [show r x / p x = Real.exp (f x) / (Z * (p x / q x)) by
          dsimp only [r]; field_simp [hZ.ne', hpx.ne', hqx.ne'],
          Real.log_div (Real.exp_pos _).ne' (mul_pos hZ (div_pos hpx hqx)).ne',
          Real.log_exp, Real.log_mul hZ.ne' (div_pos hpx hqx).ne']
        ring
      have hmul := mul_le_mul_of_nonneg_left (hlog_eq ▸ hlog) hpx.le
      have hrhs : p x * (r x / p x - 1) = r x - p x := by field_simp [hpx.ne']
      linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, hr_sum, sub_self] at hsum
  rw [discreteKL]; linarith

/-- **Discrete Pinsker's inequality**: for finite PMFs `p, q` with `p ≪ q`,
`2 * tvDist p q ^ 2 ≤ discreteKL p q`. -/
theorem discrete_pinsker {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : α, p x = 1)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x : α, q x = 1)
    (hac : ∀ x, 0 < p x → 0 < q x) :
    2 * tvDist p q ^ 2 ≤ discreteKL p q := by
  classical
  let X : α → ℝ := fun x => if q x ≤ p x then 1 else 0
  let μp : ℝ := ∑ x : α, p x * X x
  let μq : ℝ := ∑ x : α, q x * X x
  have htv : tvDist p q = μp - μq := by
    let A := Finset.univ.filter fun x : α => q x ≤ p x
    have hsplit : (∑ x ∈ A, (p x - q x)) + (∑ x ∈ Finset.univ.filter (fun x : α => ¬ q x ≤ p x),
        (p x - q x)) = 0 := by
      rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_sub_distrib, hp1, hq1, sub_self]
    have habs : ∑ x : α, |p x - q x| = 2 * ∑ x ∈ A, (p x - q x) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : α => q x ≤ p x)]
      have h1 : ∑ x ∈ A, |p x - q x| = ∑ x ∈ A, (p x - q x) :=
        Finset.sum_congr rfl fun x hx => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
      have h2 : ∑ x ∈ Finset.univ.filter (fun x : α => ¬ q x ≤ p x), |p x - q x| =
          -(∑ x ∈ Finset.univ.filter (fun x : α => ¬ q x ≤ p x), (p x - q x)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x hx => by
          have hlt : p x < q x := not_le.mp (Finset.mem_filter.mp hx).2
          rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      rw [h1, h2]; linarith
    have hA : ∑ x ∈ A, (p x - q x) = μp - μq := by
      simp only [A, μp, μq, X, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
        Finset.sum_sub_distrib]
    rw [tvDist, habs, hA]; ring
  let t : ℝ := 4 * (μp - μq)
  have hdv := discrete_donsker_varadhan hp0 hp1 hq0 hq1 hac (fun x => t * (X x - μq))
  have hmgf : ∑ x : α, q x * Real.exp (t * (X x - μq)) ≤ Real.exp (((1 : ℝ) / 2) ^ 2 * t ^ 2 / 2) :=
    mgf_oscillation_le hq0 hq1 zero_le_one (fun x y _ _ => by
      dsimp only [X]; split_ifs <;> norm_num) t
  have hZ : 0 < ∑ x : α, q x * Real.exp (t * (X x - μq)) := by
    obtain ⟨x₀, -, hx₀⟩ : ∃ x ∈ (Finset.univ : Finset α), 0 < q x := by
      by_contra hall; push Not at hall
      have h0 : ∑ x : α, q x = 0 := Finset.sum_eq_zero fun x _ =>
        le_antisymm (hall x (Finset.mem_univ x)) (hq0 x)
      linarith
    exact Finset.sum_pos' (fun x _ => mul_nonneg (hq0 x) (Real.exp_pos _).le)
      ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (Real.exp_pos _)⟩
  have hlog_mgf : Real.log (∑ x : α, q x * Real.exp (t * (X x - μq))) ≤ t ^ 2 / 8 := by
    have h1 := Real.log_le_log hZ hmgf
    rw [Real.log_exp] at h1; linarith
  have hlin : ∑ x : α, p x * (t * (X x - μq)) = t * (μp - μq) := by
    calc ∑ x : α, p x * (t * (X x - μq))
        = t * ∑ x : α, (p x * X x - p x * μq) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      _ = t * (μp - μq) := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  rw [htv]; dsimp only [t] at hdv hlog_mgf hlin; linarith

/-- Discrete KL divergence is nonnegative for finite PMFs with `p ≪ q`. -/
theorem discreteKL_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : α, p x = 1)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x : α, q x = 1)
    (hac : ∀ x, 0 < p x → 0 < q x) : 0 ≤ discreteKL p q :=
  (by positivity : (0 : ℝ) ≤ 2 * tvDist p q ^ 2).trans (discrete_pinsker hp0 hp1 hq0 hq1 hac)

end DiscreteInfoTheory

/-! ### 2. Pinned conditional PMFs and conditional site entropy -/

section PinnedPMFs

/-- The event `{σ : Fin n → Ω | ∀ v ∈ U, σ v = τ v}` of configurations matching `τ` on `U`. -/
@[expose] def pinningEvent {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (U : Finset (Fin n))
    (τ : Fin n → Ω) : Finset (Fin n → Ω) :=
  Finset.univ.filter fun σ : Fin n → Ω => ∀ v ∈ U, σ v = τ v

/-- Total probability `μ({σ | σ_U = τ_U})` of the pinning event for `τ` on `U`. -/
@[expose] def pinningProb {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : (Fin n → Ω) → ℝ) (U : Finset (Fin n)) (τ : Fin n → Ω) : ℝ :=
  ∑ σ ∈ pinningEvent U τ, μ σ

/-- Conditional spin PMF `μ^U = μ(· | σ_U = τ_U)`, falling back to `μ` on zero-mass events. -/
@[expose] noncomputable def pinnedPMF {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : (Fin n → Ω) → ℝ) (U : Finset (Fin n)) (τ : Fin n → Ω) : (Fin n → Ω) → ℝ :=
  fun σ =>
    if pinningProb μ U τ = 0 then μ σ
    else if ∀ v ∈ U, σ v = τ v then μ σ / pinningProb μ U τ else 0

private lemma pinningProb_nonneg {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) (U : Finset (Fin n)) (τ : Fin n → Ω) :
    0 ≤ pinningProb μ U τ := Finset.sum_nonneg fun σ _ => hμ.1 σ

private lemma le_pinningProb {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) (U : Finset (Fin n)) (τ : Fin n → Ω) :
    μ τ ≤ pinningProb μ U τ :=
  Finset.single_le_sum (fun σ _ => hμ.1 σ)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, fun _ _ => rfl⟩)

private lemma pinningProb_pos_of_pos {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) (U : Finset (Fin n)) {τ : Fin n → Ω}
    (hτ : 0 < μ τ) : 0 < pinningProb μ U τ := hτ.trans_le (le_pinningProb hμ U τ)

private lemma pinningEvent_congr {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {U : Finset (Fin n)} {τ₁ τ₂ : Fin n → Ω} (h : ∀ v ∈ U, τ₁ v = τ₂ v) :
    pinningEvent U τ₁ = pinningEvent U τ₂ := by
  ext σ; simp only [pinningEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h₁ v hv => (h₁ v hv).trans (h v hv), fun h₂ v hv => (h₂ v hv).trans (h v hv).symm⟩

private lemma pinningProb_congr {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : (Fin n → Ω) → ℝ) {U : Finset (Fin n)} {τ₁ τ₂ : Fin n → Ω}
    (h : ∀ v ∈ U, τ₁ v = τ₂ v) : pinningProb μ U τ₁ = pinningProb μ U τ₂ := by
  simp only [pinningProb, pinningEvent_congr h]

/-- Every pinned conditional distribution `pinnedPMF μ U τ` is a valid spin PMF. -/
theorem isSpinPMF_pinnedPMF {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) (U : Finset (Fin n)) (τ : Fin n → Ω) :
    IsSpinPMF (pinnedPMF μ U τ) := by
  refine ⟨fun σ => ?_, ?_⟩
  · dsimp only [pinnedPMF]
    split_ifs
    · exact hμ.1 σ
    · exact div_nonneg (hμ.1 σ) (pinningProb_nonneg hμ U τ)
    · exact le_rfl
  · by_cases h0 : pinningProb μ U τ = 0
    · simp only [pinnedPMF, h0, ↓reduceIte, hμ.2]
    · simp only [pinnedPMF, h0, ↓reduceIte, ← Finset.sum_filter]
      change ∑ σ ∈ pinningEvent U τ, μ σ / pinningProb μ U τ = 1
      rw [← Finset.sum_div]; exact div_self h0

private lemma sum_pinnedPMF_mul_eq {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) (U : Finset (Fin n)) (f : (Fin n → Ω) → ℝ) :
    ∑ τ : Fin n → Ω, μ τ * ∑ σ : Fin n → Ω, pinnedPMF μ U τ σ * f σ =
      ∑ σ : Fin n → Ω, μ σ * f σ := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hrew : ∑ τ : Fin n → Ω, μ τ * (pinnedPMF μ U τ σ * f σ) =
      (∑ τ : Fin n → Ω, μ τ * pinnedPMF μ U τ σ) * f σ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun τ _ => by ring
  rw [hrew]; congr 1
  by_cases hσ0 : pinningProb μ U σ = 0
  · have hμσ : μ σ = 0 := le_antisymm ((le_pinningProb hμ U σ).trans_eq hσ0) (hμ.1 σ)
    rw [hμσ]
    refine Finset.sum_eq_zero fun τ _ => ?_
    by_cases hτ0 : pinningProb μ U τ = 0
    · have hμτ : μ τ = 0 := le_antisymm ((le_pinningProb hμ U τ).trans_eq hτ0) (hμ.1 τ)
      simp [hμτ]
    · simp only [pinnedPMF, hτ0, ↓reduceIte]
      split_ifs <;> simp [hμσ]
  · have hsum : ∑ τ : Fin n → Ω, μ τ * pinnedPMF μ U τ σ =
        ∑ τ ∈ pinningEvent U σ, μ τ * (μ σ / pinningProb μ U σ) := by
      simp only [pinningEvent, Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases heq : ∀ v ∈ U, τ v = σ v
      · have heq' : ∀ v ∈ U, σ v = τ v := fun v hv => (heq v hv).symm
        have hp : pinningProb μ U τ = pinningProb μ U σ := pinningProb_congr μ heq
        simp only [pinnedPMF, hp, hσ0, ↓reduceIte]
        split_ifs; rfl
      · have heq' : ¬ ∀ v ∈ U, σ v = τ v := fun h => heq fun v hv => (h v hv).symm
        by_cases hτ0 : pinningProb μ U τ = 0
        · have hμτ : μ τ = 0 := le_antisymm ((le_pinningProb hμ U τ).trans_eq hτ0) (hμ.1 τ)
          simp [heq, hμτ]
        · simp [heq, heq', pinnedPMF, hτ0]
    rw [hsum, ← Finset.sum_mul]; change pinningProb μ U σ * (μ σ / pinningProb μ U σ) = μ σ
    field_simp [hσ0]

private lemma pinnedPMF_union_tower {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) (U S : Finset (Fin n)) {τ σ : Fin n → Ω}
    (hmatch : ∀ v ∈ U, σ v = τ v) (hpos : 0 < pinningProb μ (U ∪ S) σ) :
    pinnedPMF (pinnedPMF μ U τ) S σ = pinnedPMF μ (U ∪ S) σ := by
  have hUpos : 0 < pinningProb μ U τ := by
    rw [← pinningProb_congr μ hmatch]
    exact hpos.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun v hv =>
        (Finset.mem_filter.mp hx).2 v (Finset.mem_union_left S hv)⟩) fun x _ _ => hμ.1 x)
  have hprob : pinningProb (pinnedPMF μ U τ) S σ =
      pinningProb μ (U ∪ S) σ / pinningProb μ U τ := by
    calc pinningProb (pinnedPMF μ U τ) S σ
        = ∑ x ∈ pinningEvent S σ,
            if ∀ v ∈ U, x v = τ v then μ x / pinningProb μ U τ else 0 :=
          Finset.sum_congr rfl fun x _ => by simp only [pinnedPMF, hUpos.ne', ↓reduceIte]
      _ = (∑ x ∈ (pinningEvent S σ).filter (fun x => ∀ v ∈ U, x v = τ v), μ x) /
            pinningProb μ U τ := by rw [← Finset.sum_filter, ← Finset.sum_div]
      _ = pinningProb μ (U ∪ S) σ / pinningProb μ U τ := by
          congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x
          simp only [pinningEvent, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          exact ⟨fun ⟨hS, hU⟩ v hv => hv.elim (fun hu => (hU v hu).trans (hmatch v hu).symm) (hS v),
            fun h => ⟨fun v hv => h v (.inr hv), fun v hv => (h v (.inl hv)).trans (hmatch v hv)⟩⟩
  have hprob_pos : 0 < pinningProb (pinnedPMF μ U τ) S σ := by rw [hprob]; exact div_pos hpos hUpos
  funext x
  simp only [pinnedPMF, hprob_pos.ne', hpos.ne', hUpos.ne', ↓reduceIte]
  rw [hprob]
  split_ifs with hS hU hUS hUS hUS
  · field_simp [hUpos.ne', hpos.ne']
  · exact absurd (fun v hv => (Finset.mem_union.mp hv).elim
      (fun hu => (hU v hu).trans (hmatch v hu).symm) (hS v)) hUS
  · exact absurd (fun v hv => (hUS v (Finset.mem_union_left S hv)).trans (hmatch v hv)) hU
  · simp
  · exact absurd (fun v hv => hUS v (Finset.mem_union_right U hv)) hS
  · rfl

/-- Conditional single-site entropy `H(σ_v | σ_U)` under a spin PMF `μ`. -/
@[expose] noncomputable def condSiteEntropy {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : (Fin n → Ω) → ℝ) (U : Finset (Fin n)) (v : Fin n) : ℝ :=
  ∑ τ : Fin n → Ω, μ τ * discreteEntropy (marginal1 (pinnedPMF μ U τ) v)

/-- Every single-site marginal `marginal1 μ v` of a spin PMF `μ` is a PMF on `Ω`. -/
theorem isPMF_marginal1 {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) (v : Fin n) :
    (∀ a, 0 ≤ marginal1 μ v a) ∧ ∑ a : Ω, marginal1 μ v a = 1 :=
  ⟨fun a => Finset.sum_nonneg fun σ _ => hμ.1 σ, by
    simp only [marginal1]
    rw [Finset.sum_fiberwise_of_maps_to (g := fun σ : Fin n → Ω => σ v) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), hμ.2]⟩

/-- Conditional site entropy `H(σ_v | σ_U)` is nonnegative. -/
theorem condSiteEntropy_nonneg {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) (U : Finset (Fin n)) (v : Fin n) :
    0 ≤ condSiteEntropy μ U v :=
  Finset.sum_nonneg fun τ _ => mul_nonneg (hμ.1 τ) (by
    have hm := isPMF_marginal1 (isSpinPMF_pinnedPMF hμ U τ) v
    exact discreteEntropy_nonneg hm.1 hm.2)

/-- Conditional site entropy `H(σ_v | σ_U)` is at most `log |Ω|`. -/
theorem condSiteEntropy_le_log_card {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) (U : Finset (Fin n)) (v : Fin n) :
    condSiteEntropy μ U v ≤ Real.log (Fintype.card Ω : ℝ) :=
  (Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (by
    have hm := isPMF_marginal1 (isSpinPMF_pinnedPMF hμ U τ) v
    exact discreteEntropy_le_log_card hm.1 hm.2) (hμ.1 τ)).trans_eq
    (by rw [← Finset.sum_mul, hμ.2, one_mul])

/-- If `v ∈ U`, the conditional site entropy `H(σ_v | σ_U)` vanishes. -/
theorem condSiteEntropy_of_mem {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) {U : Finset (Fin n)} {v : Fin n} (hv : v ∈ U) :
    condSiteEntropy μ U v = 0 := by
  refine Finset.sum_eq_zero fun τ _ => ?_
  by_cases hτ : μ τ = 0
  · simp [hτ]
  · have hpos : 0 < pinningProb μ U τ :=
      pinningProb_pos_of_pos hμ U (lt_of_le_of_ne (hμ.1 τ) (Ne.symm hτ))
    have h0 : ∀ a : Ω, a ≠ τ v → marginal1 (pinnedPMF μ U τ) v a = 0 := fun a ha => by
      refine Finset.sum_eq_zero fun σ hσ => ?_
      have hσa : σ v = a := (Finset.mem_filter.mp hσ).2
      have hne : ¬ ∀ u ∈ U, σ u = τ u := fun h => ha (hσa.symm.trans (h v hv))
      simp [pinnedPMF, hpos.ne', hne]
    have h1 : marginal1 (pinnedPMF μ U τ) v (τ v) = 1 := by
      have hm := (isPMF_marginal1 (isSpinPMF_pinnedPMF hμ U τ) v).2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (τ v)),
        Finset.sum_eq_zero fun a ha => h0 a (Finset.mem_erase.mp ha).1, add_zero] at hm
      exact hm
    rw [discreteEntropy_eq_zero_of_pointMass h1 h0, mul_zero]

/-- Tower property for conditional site entropy: averaging `H_{μ^U}(σ_v | σ_S)` over `τ ~ μ`
yields `H_μ(σ_v | σ_{U ∪ S})`. -/
theorem sum_condSiteEntropy_pinnedPMF {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) (U S : Finset (Fin n)) (v : Fin n) :
    ∑ τ : Fin n → Ω, μ τ * condSiteEntropy (pinnedPMF μ U τ) S v =
      condSiteEntropy μ (U ∪ S) v := by
  have hrew : ∀ τ : Fin n → Ω, μ τ * condSiteEntropy (pinnedPMF μ U τ) S v =
      μ τ * ∑ σ : Fin n → Ω, pinnedPMF μ U τ σ *
        discreteEntropy (marginal1 (pinnedPMF μ (U ∪ S) σ) v) := fun τ => by
    by_cases hτ : μ τ = 0
    · simp [hτ]
    · congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases hσ : pinnedPMF μ U τ σ = 0
      · simp [hσ]
      · have hUpos : 0 < pinningProb μ U τ :=
          pinningProb_pos_of_pos hμ U (lt_of_le_of_ne (hμ.1 τ) (Ne.symm hτ))
        have hmatch : ∀ u ∈ U, σ u = τ u := by
          by_contra hne; simp [pinnedPMF, hUpos.ne', hne] at hσ
        have hμσ : 0 < μ σ := by
          have hne : μ σ ≠ 0 :=
            (by simpa [pinnedPMF, hUpos.ne'] using hσ : (∀ v ∈ U, σ v = τ v) ∧ μ σ ≠ 0).2
          exact lt_of_le_of_ne (hμ.1 σ) (Ne.symm hne)
        rw [pinnedPMF_union_tower hμ U S hmatch (pinningProb_pos_of_pos hμ (U ∪ S) hμσ)]
  simp_rw [hrew]
  exact sum_pinnedPMF_mul_eq hμ U fun σ => discreteEntropy (marginal1 (pinnedPMF μ (U ∪ S) σ) v)

private lemma condSiteEntropy_singleton_le {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {ν : (Fin n → Ω) → ℝ} (hν : IsSpinPMF ν) (u v : Fin n) :
    condSiteEntropy ν {u} v ≤ discreteEntropy (marginal1 ν v) := by
  have hm_v := isPMF_marginal1 hν v
  have hstep : ∀ τ : Fin n → Ω, 0 < ν τ →
      discreteEntropy (marginal1 (pinnedPMF ν {u} τ) v) ≤
        -∑ b : Ω, marginal1 (pinnedPMF ν {u} τ) v b * Real.log (marginal1 ν v b) := fun τ hτ => by
    have hp := isPMF_marginal1 (isSpinPMF_pinnedPMF hν {u} τ) v
    have hUpos : 0 < pinningProb ν {u} τ := pinningProb_pos_of_pos hν {u} hτ
    have hac : ∀ b : Ω, 0 < marginal1 (pinnedPMF ν {u} τ) v b → 0 < marginal1 ν v b :=
      fun b hb => by
        obtain ⟨σ, hσm, hσp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb.ne'
        have hμσ : 0 < ν σ := by
          dsimp only [pinnedPMF] at hσp
          split_ifs at hσp with h1 h2
          · exact absurd h1 hUpos.ne'
          · exact lt_of_le_of_ne (hν.1 σ) fun h => hσp (by simp [← h])
          · exact absurd rfl hσp
        exact hμσ.trans_le (Finset.single_le_sum (fun x _ => hν.1 x) hσm)
    have hkl := discreteKL_nonneg hp.1 hp.2 hm_v.1 hm_v.2 hac
    have hsplit : discreteKL (marginal1 (pinnedPMF ν {u} τ) v) (marginal1 ν v) =
        -discreteEntropy (marginal1 (pinnedPMF ν {u} τ) v) -
          ∑ b : Ω, marginal1 (pinnedPMF ν {u} τ) v b * Real.log (marginal1 ν v b) := by
      rw [discreteKL, discreteEntropy, neg_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : marginal1 (pinnedPMF ν {u} τ) v b = 0
      · simp [hb]
      · have hbpos : 0 < marginal1 (pinnedPMF ν {u} τ) v b :=
          lt_of_le_of_ne (hp.1 b) (Ne.symm hb)
        rw [Real.log_div hbpos.ne' (hac b hbpos).ne', mul_sub]
    linarith
  have hsum : condSiteEntropy ν {u} v ≤
      ∑ τ : Fin n → Ω, ν τ * (-∑ b : Ω, marginal1 (pinnedPMF ν {u} τ) v b *
        Real.log (marginal1 ν v b)) := Finset.sum_le_sum fun τ _ => by
    by_cases hτ : ν τ = 0
    · simp [hτ]
    · exact mul_le_mul_of_nonneg_left (hstep τ (lt_of_le_of_ne (hν.1 τ) (Ne.symm hτ))) (hν.1 τ)
  refine hsum.trans_eq ?_
  have havg : ∀ b : Ω, ∑ τ : Fin n → Ω, ν τ * marginal1 (pinnedPMF ν {u} τ) v b =
      marginal1 ν v b := fun b => by
    have h1 := sum_pinnedPMF_mul_eq hν {u} (fun σ => if σ v = b then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h1
    exact h1
  calc ∑ τ : Fin n → Ω, ν τ * (-∑ b : Ω, marginal1 (pinnedPMF ν {u} τ) v b *
          Real.log (marginal1 ν v b))
      = -∑ b : Ω, (∑ τ : Fin n → Ω, ν τ * marginal1 (pinnedPMF ν {u} τ) v b) *
          Real.log (marginal1 ν v b) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun τ _ => by ring
    _ = discreteEntropy (marginal1 ν v) := by simp_rw [havg]; rfl

/-- Conditioning reduces entropy: `H(σ_v | σ_{U ∪ {u}}) ≤ H(σ_v | σ_U)`. -/
theorem condSiteEntropy_insert_le {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ : (Fin n → Ω) → ℝ} (hμ : IsSpinPMF μ) (U : Finset (Fin n)) (u v : Fin n) :
    condSiteEntropy μ (insert u U) v ≤ condSiteEntropy μ U v := by
  rw [show insert u U = U ∪ {u} by ext x; simp, ← sum_condSiteEntropy_pinnedPMF hμ U {u} v]
  exact Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left
    (condSiteEntropy_singleton_le (isSpinPMF_pinnedPMF hμ U τ) u v) (hμ.1 τ)

end PinnedPMFs

/-! ### 3. Chain rule for `k`-point KL divergence on injective tuples -/

section ChainRule

/-- Vertices `{vs t | t < i}` strictly preceding index `i` in a tuple `vs : Fin r → Fin n`. -/
@[expose] def prefixSet {n r : ℕ} (vs : Fin r → Fin n) (i : Fin r) : Finset (Fin n) :=
  (Finset.univ.filter fun t : Fin r => t < i).image vs

/-- Every `k`-vertex joint marginal `marginalK ν vs` of a spin PMF `ν` is a PMF on `Fin k → Ω`. -/
theorem isPMF_marginalK {n k : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {ν : (Fin n → Ω) → ℝ} (hν : IsSpinPMF ν) (vs : Fin k → Fin n) :
    (∀ as, 0 ≤ marginalK ν vs as) ∧ ∑ as : Fin k → Ω, marginalK ν vs as = 1 :=
  ⟨fun as => Finset.sum_nonneg fun σ _ => hν.1 σ, by
    have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin k → Ω))) (g := fun σ : Fin n → Ω => fun i => σ (vs i))
      (fun _ _ => Finset.mem_univ _) ν
    rw [hν.2] at h; rw [← h]
    exact Finset.sum_congr rfl fun as _ =>
      Finset.sum_congr (by ext σ; simp [funext_iff]) fun _ _ => rfl⟩

/-- Every product of single-site marginals `prodMarginal1 ν vs` is a PMF on `Fin k → Ω`. -/
theorem isPMF_prodMarginal1 {n k : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {ν : (Fin n → Ω) → ℝ} (hν : IsSpinPMF ν) (vs : Fin k → Fin n) :
    (∀ as, 0 ≤ prodMarginal1 ν vs as) ∧ ∑ as : Fin k → Ω, prodMarginal1 ν vs as = 1 :=
  ⟨fun as => Finset.prod_nonneg fun i _ => (isPMF_marginal1 hν (vs i)).1 (as i), by
    simp only [prodMarginal1]
    rw [← Fintype.prod_sum (fun (i : Fin k) (a : Ω) => marginal1 ν (vs i) a)]
    exact Finset.prod_eq_one fun i _ => (isPMF_marginal1 hν (vs i)).2⟩

/-- Absolute continuity of the `k`-vertex marginal with respect to its product of marginals. -/
theorem marginalK_ac_prodMarginal1 {n k : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {ν : (Fin n → Ω) → ℝ} (hν : IsSpinPMF ν) (vs : Fin k → Fin n) {as : Fin k → Ω}
    (hpos : 0 < marginalK ν vs as) : 0 < prodMarginal1 ν vs as := by
  obtain ⟨σ, hσm, hσne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hσp : 0 < ν σ := lt_of_le_of_ne (hν.1 σ) (Ne.symm hσne)
  exact Finset.prod_pos fun i _ => hσp.trans_le (Finset.single_le_sum (fun x _ => hν.1 x)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, (Finset.mem_filter.mp hσm).2 i⟩))

/-- **Chain rule for `k`-point KL divergence**: for any spin PMF `ν` and injective tuple
`vs : Fin r → Fin n`,
`D_KL(ν_{vs} ‖ ⊗_i ν_{vs i}) = ∑_i (H(ν_{vs i}) - H(ν_{vs i} | {vs t : t < i}))`. -/
theorem discreteKL_marginalK_chain_rule {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    ∀ (r : ℕ) {ν : (Fin n → Ω) → ℝ}, IsSpinPMF ν →
      ∀ (vs : Fin r → Fin n), Function.Injective vs →
        discreteKL (marginalK ν vs) (prodMarginal1 ν vs) =
          ∑ i : Fin r, (discreteEntropy (marginal1 ν (vs i)) -
            condSiteEntropy ν (prefixSet vs i) (vs i)) := by
  intro r; induction r with
  | zero =>
    intro ν hν vs _
    rw [Fin.sum_univ_zero, discreteKL]
    have h1 : ∀ as : Fin 0 → Ω, marginalK ν vs as = 1 := fun as => by simp [marginalK, hν.2]
    have h2 : ∀ as : Fin 0 → Ω, prodMarginal1 ν vs as = 1 := fun as => by simp [prodMarginal1]
    simp [h1, h2]
  | succ r ih =>
    intro ν hν vs hinj
    let vs' : Fin r → Fin n := fun i => vs i.castSucc
    let v : Fin n := vs (Fin.last r)
    let S : Finset (Fin n) := Finset.univ.image vs'
    have hinj' : Function.Injective vs' := fun a b h => Fin.castSucc_inj.mp (hinj h)
    have hpref_last : prefixSet vs (Fin.last r) = S := by
      ext x
      simp only [prefixSet, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨t, ht, htx⟩ => ?_, fun ⟨t, htx⟩ => ⟨t.castSucc, Fin.castSucc_lt_last t, htx⟩⟩
      exact ⟨t.castPred (ne_of_lt ht), by simpa [vs'] using htx⟩
    have hpref_cast : ∀ i : Fin r, prefixSet vs i.castSucc = prefixSet vs' i := fun i => by
      ext x
      simp only [prefixSet, vs', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨t, ht, htx⟩ => ?_,
        fun ⟨t, ht, htx⟩ => ⟨t.castSucc, by exact_mod_cast ht, htx⟩⟩
      have hlt : t.1 < i.1 := ht
      exact ⟨⟨t.1, lt_trans hlt i.isLt⟩, hlt, by simpa [Fin.castSucc] using htx⟩
    rw [Fin.sum_univ_castSucc, hpref_last]
    have hih := ih hν vs' hinj'
    simp_rw [hpref_cast]
    rw [← hih]
    let e : (Fin r → Ω) × Ω ≃ (Fin (r + 1) → Ω) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun as => (fun i => as i.castSucc, as (Fin.last r))
        left_inv := fun ⟨as', b⟩ => Prod.ext (funext fun i => by simp) (by simp)
        right_inv := fun as => funext fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
    have hsnoc_marg : ∀ (as' : Fin r → Ω),
        ∑ b : Ω, marginalK ν vs (Fin.snoc as' b) = marginalK ν vs' as' := fun as' => by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter fun σ : Fin n → Ω => ∀ i : Fin r, σ (vs' i) = as' i)
        (t := (Finset.univ : Finset Ω)) (g := fun σ : Fin n → Ω => σ v)
        (fun _ _ => Finset.mem_univ _) ν
      simp only [marginalK]; rw [← hfib]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => ⟨fun i => by simpa [vs'] using h i.castSucc,
          by simpa [v] using h (Fin.last r)⟩,
        fun ⟨h1, h2⟩ i => Fin.lastCases (by simpa [v] using h2)
          (fun j => by simpa [vs'] using h1 j) i⟩
    have hsnoc_v : ∀ (b : Ω), ∑ as' : Fin r → Ω, marginalK ν vs (Fin.snoc as' b) =
        marginal1 ν v b := fun b => by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter fun σ : Fin n → Ω => σ v = b)
        (t := (Finset.univ : Finset (Fin r → Ω))) (g := fun σ : Fin n → Ω => fun i => σ (vs' i))
        (fun _ _ => Finset.mem_univ _) ν
      simp only [marginalK, marginal1]; rw [← hfib]
      refine Finset.sum_congr rfl fun as' _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
      refine ⟨fun h => ⟨by simpa [v] using h (Fin.last r),
          fun i => by simpa [vs'] using h i.castSucc⟩,
        fun ⟨h2, h1⟩ i => Fin.lastCases (by simpa [v] using h2)
          (fun j => by simpa [vs'] using h1 j) i⟩
    have hprod_snoc : ∀ (as' : Fin r → Ω) (b : Ω),
        prodMarginal1 ν vs (Fin.snoc as' b) = prodMarginal1 ν vs' as' * marginal1 ν v b :=
      fun as' b => by
        simp only [prodMarginal1, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; rfl
    have hcond_eq : ∀ (as' : Fin r → Ω) (τ : Fin n → Ω), (∀ i : Fin r, τ (vs' i) = as' i) →
        pinningEvent S τ =
          Finset.univ.filter (fun σ : Fin n → Ω => ∀ i : Fin r, σ (vs' i) = as' i) :=
      fun as' τ hτ => by
        ext σ; simp only [pinningEvent, S, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        exact ⟨fun h i => (h (vs' i) ⟨i, rfl⟩).trans (hτ i),
          fun h u ⟨i, hi⟩ => hi ▸ (h i).trans (hτ i).symm⟩
    have hcond_ent : condSiteEntropy ν S v =
        -∑ as' : Fin r → Ω, ∑ b : Ω,
          marginalK ν vs (Fin.snoc as' b) *
            Real.log (marginalK ν vs (Fin.snoc as' b) / marginalK ν vs' as') := by
      rw [condSiteEntropy, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin r → Ω))) (g := fun τ : Fin n → Ω => fun i => τ (vs' i))
        (fun _ _ => Finset.mem_univ _), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun as' _ => ?_
      by_cases h0 : marginalK ν vs' as' = 0
      · have hL : ∑ τ ∈ Finset.univ.filter (fun τ : Fin n → Ω => (fun i => τ (vs' i)) = as'),
            ν τ * discreteEntropy (marginal1 (pinnedPMF ν S τ) v) = 0 :=
          Finset.sum_eq_zero fun τ hτ => by
            have hτm : τ ∈ Finset.univ.filter
                (fun σ : Fin n → Ω => ∀ i : Fin r, σ (vs' i) = as' i) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ τ, congrFun (Finset.mem_filter.mp hτ).2⟩
            have hντ : ν τ = 0 := le_antisymm
              ((Finset.single_le_sum (fun x _ => hν.1 x) hτm).trans_eq h0) (hν.1 τ)
            simp [hντ]
        have hR : ∑ b : Ω, marginalK ν vs (Fin.snoc as' b) *
            Real.log (marginalK ν vs (Fin.snoc as' b) / marginalK ν vs' as') = 0 := by
          simp [h0]
        rw [hL, hR, neg_zero]
      · have hpos : 0 < marginalK ν vs' as' :=
          lt_of_le_of_ne ((isPMF_marginalK hν vs').1 as') (Ne.symm h0)
        have hterm : ∀ τ ∈ Finset.univ.filter (fun τ : Fin n → Ω => (fun i => τ (vs' i)) = as'),
            marginal1 (pinnedPMF ν S τ) v =
              fun b => marginalK ν vs (Fin.snoc as' b) / marginalK ν vs' as' := fun τ hτ => by
          have hτeq : ∀ i : Fin r, τ (vs' i) = as' i := congrFun (Finset.mem_filter.mp hτ).2
          have hpp : pinningProb ν S τ = marginalK ν vs' as' := by
            simp only [pinningProb, hcond_eq as' τ hτeq]; rfl
          funext b
          simp only [marginal1, pinnedPMF, hpp, hpos.ne', ↓reduceIte, ← Finset.sum_filter,
            ← Finset.sum_div]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image]
          refine ⟨fun ⟨hb, hS⟩ i => Fin.lastCases (by simpa [v] using hb)
              (fun j => by simpa [vs'] using (hS (vs' j) ⟨j, rfl⟩).trans (hτeq j)) i,
            fun h => ⟨by simpa [v] using h (Fin.last r),
              fun u ⟨j, hj⟩ => hj ▸ (by simpa [vs'] using h j.castSucc : σ (vs' j) = as' j).trans
                (hτeq j).symm⟩⟩
        rw [Finset.sum_congr rfl fun τ hτ => by rw [hterm τ hτ], ← Finset.sum_mul]
        have hfib : ∑ τ ∈ Finset.univ.filter (fun τ : Fin n → Ω => (fun i => τ (vs' i)) = as'),
            ν τ = marginalK ν vs' as' :=
          Finset.sum_congr (by ext τ; simp [funext_iff]) fun _ _ => rfl
        rw [hfib, discreteEntropy, mul_neg, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun b _ => ?_
        field_simp [hpos.ne']
    rw [discreteKL, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hsplit : ∑ as' : Fin r → Ω, ∑ b : Ω,
        marginalK ν vs (Fin.snoc as' b) *
          Real.log (marginalK ν vs (Fin.snoc as' b) / prodMarginal1 ν vs (Fin.snoc as' b)) =
        (∑ as' : Fin r → Ω, ∑ b : Ω, marginalK ν vs (Fin.snoc as' b) *
          Real.log (marginalK ν vs' as' / prodMarginal1 ν vs' as')) +
        (∑ as' : Fin r → Ω, ∑ b : Ω, marginalK ν vs (Fin.snoc as' b) *
          Real.log (marginalK ν vs (Fin.snoc as' b) / marginalK ν vs' as')) -
        (∑ as' : Fin r → Ω, ∑ b : Ω,
          marginalK ν vs (Fin.snoc as' b) * Real.log (marginal1 ν v b)) := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun as' _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h0 : marginalK ν vs (Fin.snoc as' b) = 0
      · simp [h0]
      · have hpos : 0 < marginalK ν vs (Fin.snoc as' b) :=
          lt_of_le_of_ne ((isPMF_marginalK hν vs).1 _) (Ne.symm h0)
        have hpos' : 0 < marginalK ν vs' as' := hsnoc_marg as' ▸ hpos.trans_le
          (Finset.single_le_sum (f := fun b' : Ω => marginalK ν vs (Fin.snoc as' b'))
            (fun b' _ => (isPMF_marginalK hν vs).1 _) (Finset.mem_univ b))
        have hpm1 : 0 < prodMarginal1 ν vs' as' := marginalK_ac_prodMarginal1 hν vs' hpos'
        have hm1 : 0 < marginal1 ν v b := hsnoc_v b ▸ hpos.trans_le
          (Finset.single_le_sum (f := fun a' : Fin r → Ω => marginalK ν vs (Fin.snoc a' b))
            (fun a' _ => (isPMF_marginalK hν vs).1 _) (Finset.mem_univ as'))
        rw [hprod_snoc as' b,
          show marginalK ν vs (Fin.snoc as' b) / (prodMarginal1 ν vs' as' * marginal1 ν v b) =
            (marginalK ν vs' as' / prodMarginal1 ν vs' as') *
              (marginalK ν vs (Fin.snoc as' b) / marginalK ν vs' as') / marginal1 ν v b by
            field_simp [hpos'.ne', hpm1.ne', hm1.ne'],
          Real.log_div (mul_pos (div_pos hpos' hpm1) (div_pos hpos hpos')).ne' hm1.ne',
          Real.log_mul (div_pos hpos' hpm1).ne' (div_pos hpos hpos').ne']
        ring
    have h1 : ∑ as' : Fin r → Ω, ∑ b : Ω,
        marginalK ν vs (Fin.snoc as' b) *
          Real.log (marginalK ν vs' as' / prodMarginal1 ν vs' as') =
        discreteKL (marginalK ν vs') (prodMarginal1 ν vs') := by
      simp_rw [← Finset.sum_mul, hsnoc_marg]; rfl
    have h3 : ∑ as' : Fin r → Ω, ∑ b : Ω,
        marginalK ν vs (Fin.snoc as' b) * Real.log (marginal1 ν v b) =
        -discreteEntropy (marginal1 ν v) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hsnoc_v]; rw [discreteEntropy, neg_neg]
    have he_app : ∀ (x : Fin r → Ω) (y : Ω), e (x, y) = Fin.snoc x y := fun _ _ => rfl
    simp_rw [he_app]
    rw [hsplit, h1, h3, hcond_ent]; ring

end ChainRule

end Papers.arxiv_2610_40510
