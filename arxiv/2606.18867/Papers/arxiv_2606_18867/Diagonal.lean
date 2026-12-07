/-
Copyright (c) 2026 Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson,
Michael I. Jordan, Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jivat Neet Kaur, Pratik Patil, Divya Shanmugam, Emma Pierson, Michael I. Jordan,
  Nika Haghtalab, Meena Jagadeesan, Ahmed Alaa, Serena Wang
-/
module

public import Papers.arxiv_2606_18867.Algorithm
public import PaperLib.Optimization.Submodular.LovaszEdmondsGreedy.LovaszEdmondsBase
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Mul

/-!
# The diagonal case (Appendix D.4 and D.5: Propositions D.3, D.4, D.5)

Assume the feature covariance is diagonal, `Σ = diag(v)` (so `v i > 0` by `Σ ≻ 0`).

* Eq. (21): the weighted ridge coefficients decouple,
  `θ_{λ,i}(w) = v_i w_i / (v_i w_i + λ) · θ*_i` (`diag_weightedRidge`).
* Eqs. (22)–(24): the reparametrisation `r_i = v_i w_i/(v_i w_i + λ)` (`rOfW`) with inverse
  `w_i = λ r_i/(v_i(1 − r_i))` (`wOfR`), a bijection between `𝒲_s` and the feasible set of (25)
  (`rFeas`), carrying the budget `𝟏ᵀw ≤ s` to `∑ λ r_i/(v_i(1 − r_i)) ≤ s`.
* **Proposition D.3** (Eq. (25)): the weighted relaxation is exactly the convex program
  `min_{r ∈ rFeas} ∑ v_i θ*_i² (1 − r_i)² + ((θ* ⊙ r)ᵀ K (θ* ⊙ r))²` (up to `σ²`).
* When also `K = H⁻¹ = diag(ω)`: **Proposition D.4** (`Φ(S, λ) = Φ(∅, λ) − G_λ(S)`) and
  **Proposition D.5** (`G_λ` is submodular).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_18867

open Matrix PaperLib.Optimization.Submodular

/-! ### Diagonal matrices -/

/-- A quadratic form of a diagonal matrix. -/
theorem qf_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d x : n → ℝ) :
    qf (diagonal d) x = ∑ i, d i * x i ^ 2 := by
  rw [qf_def]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Inverse of a diagonal matrix with nonzero entries, applied to a vector. -/
theorem inv_diagonal_mulVec_apply {n : Type*} [Fintype n] [DecidableEq n] {e : n → ℝ}
    (he : ∀ i, e i ≠ 0) (y : n → ℝ) (i : n) :
    ((diagonal e)⁻¹ *ᵥ y) i = (e i)⁻¹ * y i := by
  have h : (diagonal e)⁻¹ = diagonal fun j => (e j)⁻¹ := by
    apply inv_eq_left_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    exact inv_mul_cancel₀ (he j)
  rw [h, mulVec_diagonal]

/-- A principal block of a diagonal matrix is diagonal. -/
theorem bSS_diag {ι : Type*} [DecidableEq ι] (d : ι → ℝ) (S : Finset ι) :
    bSS (diagonal d) S = diagonal fun i : S => d i := by
  ext i j
  rw [bSS_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : (i : ι) ≠ j := fun e => h (Subtype.ext e)
    simp [diagonal_apply_ne _ h, diagonal_apply_ne _ h']

/-! ### Scalar facts for the reparametrisation and for convexity -/

/-- Scalar form of (22): `w ∈ [0, 1]` gives `r ∈ [0, v/(v + λ)]`. -/
theorem r_mem_of_w {lam v w : ℝ} (hlam : 0 < lam) (hv : 0 < v) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ v * w / (v * w + lam) ∧ v * w / (v * w + lam) ≤ v / (v + lam) := by
  have h1 : 0 < v * w + lam := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ h1 (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hw1 (le_of_lt (mul_pos hv hlam))]

/-- Scalar form of (23): `w ↦ r ↦ w` is the identity for `w ≥ 0`. -/
theorem w_of_r_of_w {lam v w : ℝ} (hlam : 0 < lam) (hv : 0 < v) (hw0 : 0 ≤ w) :
    lam * (v * w / (v * w + lam)) / (v * (1 - v * w / (v * w + lam))) = w := by
  have h1 : 0 < v * w + lam := by positivity
  have h2 : 1 - v * w / (v * w + lam) = lam / (v * w + lam) := by
    field_simp; ring
  rw [h2]
  field_simp

/-- On the box, `r < 1`. -/
theorem r_lt_one {lam v r : ℝ} (hlam : 0 < lam) (hv : 0 < v) (hr : r ≤ v / (v + lam)) :
    r < 1 :=
  lt_of_le_of_lt hr ((div_lt_one (by linarith)).2 (by linarith))

/-- Scalar form of (23): `r ↦ w ↦ r` is the identity on `[0, v/(v + λ)]`. -/
theorem r_of_w_of_r {lam v r : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hr1 : r ≤ v / (v + lam)) :
    v * (lam * r / (v * (1 - r))) / (v * (lam * r / (v * (1 - r))) + lam) = r := by
  have h1 : 0 < 1 - r := by linarith [r_lt_one hlam hv hr1]
  have h3 : v * (lam * r / (v * (1 - r))) = lam * r / (1 - r) := by
    field_simp
  rw [h3]
  have h4 : lam * r / (1 - r) + lam = lam / (1 - r) := by
    field_simp; ring
  rw [h4]
  field_simp

/-- Scalar form of (23): `r ∈ [0, v/(v + λ)]` gives `w ∈ [0, 1]`. -/
theorem w_mem_of_r {lam v r : ℝ} (hlam : 0 < lam) (hv : 0 < v) (hr0 : 0 ≤ r)
    (hr1 : r ≤ v / (v + lam)) :
    0 ≤ lam * r / (v * (1 - r)) ∧ lam * r / (v * (1 - r)) ≤ 1 := by
  have h1 : 0 < 1 - r := by linarith [r_lt_one hlam hv hr1]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  rw [le_div_iff₀ (by linarith)] at hr1
  nlinarith

/-- Convexity of `x ↦ x/(1 − x)` on `(−∞, 1)`, along a convex combination. -/
theorem frac_one_sub_convex {x y a b : ℝ} (hx : x < 1) (hy : y < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (a * x + b * y) / (1 - (a * x + b * y)) ≤ a * (x / (1 - x)) + b * (y / (1 - y)) := by
  have hP : 0 < 1 - x := by linarith
  have hQ : 0 < 1 - y := by linarith
  have key := (convexOn_zpow (𝕜 := ℝ) (-1)).2 (Set.mem_Ioi.2 hP) (Set.mem_Ioi.2 hQ) ha hb hab
  simp only [smul_eq_mul, _root_.zpow_neg_one] at key
  have e : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
    linear_combination -hab
  have t : ∀ z : ℝ, z < 1 → z / (1 - z) = (1 - z)⁻¹ - 1 := by
    intro z hz
    have : (1 - z) ≠ 0 := by linarith
    field_simp
    ring
  have hz : a * x + b * y < 1 := by
    rw [← sub_pos, e]
    rcases eq_or_lt_of_le ha with h | h
    · subst h
      have : b = 1 := by linarith
      subst this
      linarith
    · nlinarith [mul_pos h hP, mul_nonneg hb hQ.le]
  rw [t _ hz, t _ hx, t _ hy, e]
  linear_combination key + hab

/-- Convexity of the square along a convex combination. -/
theorem sq_convex_comb {a b u w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * w) ^ 2 ≤ a * u ^ 2 + b * w ^ 2 := by
  have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - w))
  obtain rfl : b = 1 - a := by linarith
  nlinarith

namespace StratData

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : StratData ι)

/-- Under `Σ = diag(v)`, the variances are positive (`Σ ≻ 0`). -/
theorem diag_pos_of_Sig {v : ι → ℝ} (hSig : D.Sig = diagonal v) (i : ι) : 0 < v i := by
  have h := D.Sig_posDef
  rw [hSig] at h
  exact posDef_diagonal_iff.1 h i

/-- Under `K = diag(ω)`, the inverse costs are positive (`K ≻ 0`). -/
theorem diag_pos_of_K {ω : ι → ℝ} (hK : D.K = diagonal ω) (i : ι) : 0 < ω i := by
  have h := D.K_posDef
  rw [hK] at h
  exact posDef_diagonal_iff.1 h i

/-- Under `Σ = diag(v)`, `(Σ_Sy)_i = v_i θ*_i`. -/
theorem SigSy_diag {v : ι → ℝ} (hSig : D.Sig = diagonal v) (S : Finset ι) (i : S) :
    D.SigSy S i = v i * D.thetaStar i := by
  rw [SigSy_def, vS_apply, hSig, mulVec_diagonal]

/-! ### Eq. (21): decoupling of the weighted ridge -/

/-- **Eq. (21)** (Appendix D.4). Under `Σ = diag(v)`, for `λ ≥ 0` and `w ≥ 0` (in particular
for `λ > 0` and `w ∈ 𝒲_s`), `θ_{λ,i}(w) = v_i w_i/(v_i w_i + λ) · θ*_i` for every `i`, both for
`w_i > 0` and for `w_i = 0`. -/
theorem diag_weightedRidge {v : ι → ℝ} (hSig : D.Sig = diagonal v) {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (i : ι) :
    D.weightedRidge lam w i = v i * w i / (v i * w i + lam) * D.thetaStar i := by
  rw [weightedRidge_def]
  by_cases hi : w i = 0
  · rw [extend_apply_not_mem _ _ (fun h => (mem_wSupp.1 h) hi), hi]
    simp
  · have hm : i ∈ wSupp w := mem_wSupp.2 hi
    have hmat : bSS D.Sig (wSupp w) + lam • diagonal (fun j : wSupp w => (w j)⁻¹) =
        diagonal fun j : wSupp w => v j + lam * (w j)⁻¹ := by
      rw [hSig, bSS_diag, ← diagonal_smul, diagonal_add]
      rfl
    have hne : ∀ j : wSupp w, v j + lam * (w j)⁻¹ ≠ 0 := by
      intro j
      have hwj : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm (mem_wSupp.1 j.2))
      have := D.diag_pos_of_Sig hSig j
      positivity
    rw [extend_apply_mem _ _ hm, hmat, inv_diagonal_mulVec_apply hne, SigSy_diag D hSig]
    have hv := D.diag_pos_of_Sig hSig i
    have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hi)
    change (v i + lam * (w i)⁻¹)⁻¹ * (v i * D.thetaStar i) = _
    have : v i + lam * (w i)⁻¹ = (v i * w i + lam) / w i := by
      field_simp
    rw [this, inv_div]
    ring

/-! ### Eqs. (22)–(24): the reparametrisation -/

/-- The retained fractions `r_i = v_i w_i/(v_i w_i + λ)` (Eq. (22)). -/
def rOfW (lam : ℝ) (v w : ι → ℝ) : ι → ℝ := fun i => v i * w i / (v i * w i + lam)

omit [Fintype ι] [DecidableEq ι] in
theorem rOfW_def (lam : ℝ) (v w : ι → ℝ) :
    rOfW lam v w = fun i => v i * w i / (v i * w i + lam) := (rfl)

/-- The inverse map `w_i = λ r_i/(v_i(1 − r_i))` (Eq. (23)). -/
def wOfR (lam : ℝ) (v r : ι → ℝ) : ι → ℝ := fun i => lam * r i / (v i * (1 - r i))

omit [Fintype ι] [DecidableEq ι] in
theorem wOfR_def (lam : ℝ) (v r : ι → ℝ) :
    wOfR lam v r = fun i => lam * r i / (v i * (1 - r i)) := (rfl)

/-- The feasible set of (25): the box `0 ≤ r_i ≤ v_i/(v_i + λ)` and the budget (24)
`∑ λ r_i/(v_i(1 − r_i)) ≤ s`. -/
def rFeas (lam s : ℝ) (v : ι → ℝ) : Set (ι → ℝ) :=
  {r | (∀ i, 0 ≤ r i ∧ r i ≤ v i / (v i + lam)) ∧ ∑ i, lam * r i / (v i * (1 - r i)) ≤ s}

omit [DecidableEq ι] in
theorem mem_rFeas {lam s : ℝ} {v r : ι → ℝ} :
    r ∈ rFeas lam s v ↔
      (∀ i, 0 ≤ r i ∧ r i ≤ v i / (v i + lam)) ∧ ∑ i, lam * r i / (v i * (1 - r i)) ≤ s :=
  (Iff.rfl)

/-- With `θ_λ(w) = θ* ⊙ r`, Eq. (21) in vector form. -/
theorem diag_weightedRidge_eq {v : ι → ℝ} (hSig : D.Sig = diagonal v) {lam : ℝ}
    (hlam : 0 ≤ lam) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    D.weightedRidge lam w = D.thetaStar * rOfW lam v w := by
  funext i
  rw [D.diag_weightedRidge hSig hlam hw, Pi.mul_apply, rOfW_def, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- `wOfR ∘ rOfW = id` on `w ≥ 0` (`λ > 0`, `v > 0`). -/
theorem wOfR_rOfW {lam : ℝ} {v w : ι → ℝ} (hlam : 0 < lam) (hv : ∀ i, 0 < v i)
    (hw : ∀ i, 0 ≤ w i) : wOfR lam v (rOfW lam v w) = w := by
  funext i
  exact w_of_r_of_w hlam (hv i) (hw i)

omit [Fintype ι] [DecidableEq ι] in
/-- `rOfW ∘ wOfR = id` on the box `0 ≤ r_i ≤ v_i/(v_i + λ)` (`λ > 0`, `v > 0`). -/
theorem rOfW_wOfR {lam : ℝ} {v r : ι → ℝ} (hlam : 0 < lam) (hv : ∀ i, 0 < v i)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ v i / (v i + lam)) : rOfW lam v (wOfR lam v r) = r := by
  funext i
  exact r_of_w_of_r hlam (hv i) (hr i).2

omit [DecidableEq ι] in
/-- **Eq. (24)** (budget equivalence): for `w ≥ 0` and `r = rOfW w`,
`𝟏ᵀ w ≤ s ↔ ∑ λ r_i/(v_i(1 − r_i)) ≤ s`. -/
theorem budget_iff {lam s : ℝ} {v w : ι → ℝ} (hlam : 0 < lam) (hv : ∀ i, 0 < v i)
    (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i ≤ s ↔
      ∑ i, lam * rOfW lam v w i / (v i * (1 - rOfW lam v w i)) ≤ s := by
  have h' : ∀ i, lam * rOfW lam v w i / (v i * (1 - rOfW lam v w i)) = w i :=
    fun i => w_of_r_of_w hlam (hv i) (hw i)
  simp only [h']

omit [DecidableEq ι] in
/-- `rOfW` maps `𝒲_s` into the feasible set of (25). -/
theorem rOfW_mapsTo {lam s : ℝ} {v : ι → ℝ} (hlam : 0 < lam) (hv : ∀ i, 0 < v i) :
    Set.MapsTo (rOfW lam v) (Wpoly s) (rFeas lam s v) := by
  intro w hw
  rw [mem_Wpoly] at hw
  refine ⟨fun i => r_mem_of_w hlam (hv i) (hw.1 i).1 (hw.1 i).2, ?_⟩
  exact (budget_iff hlam hv fun i => (hw.1 i).1).1 hw.2

omit [DecidableEq ι] in
/-- `wOfR` maps the feasible set of (25) into `𝒲_s`. -/
theorem wOfR_mapsTo {lam s : ℝ} {v : ι → ℝ} (hlam : 0 < lam) (hv : ∀ i, 0 < v i) :
    Set.MapsTo (wOfR lam v) (rFeas lam s v) (Wpoly s) := by
  intro r hr
  refine mem_Wpoly.2 ⟨fun i => w_mem_of_r hlam (hv i) (hr.1 i).1 (hr.1 i).2, ?_⟩
  exact hr.2

/-- **Proposition D.3** (feasible sets, Eqs. (22)–(24)): for `λ > 0` the change of variables
`r = rOfW w` is a bijection from `𝒲_s` onto the feasible set of (25), with inverse `wOfR`. -/
theorem propD3_bijOn {v : ι → ℝ} (hSig : D.Sig = diagonal v) {lam s : ℝ} (hlam : 0 < lam) :
    Set.BijOn (rOfW lam v) (Wpoly s) (rFeas lam s v) ∧
      Set.InvOn (wOfR lam v) (rOfW lam v) (Wpoly s) (rFeas lam s v) := by
  have hv := D.diag_pos_of_Sig hSig
  have hinv : Set.InvOn (wOfR lam v) (rOfW lam v) (Wpoly s) (rFeas lam s v) :=
    ⟨fun w hw => wOfR_rOfW hlam hv fun i => ((mem_Wpoly.1 hw).1 i).1,
      fun r hr => rOfW_wOfR hlam hv hr.1⟩
  exact ⟨hinv.bijOn (rOfW_mapsTo hlam hv) (wOfR_mapsTo hlam hv), hinv⟩

/-- **Proposition D.3** (feasible sets): `rOfW` maps `𝒲_s` onto the feasible set of (25). -/
theorem propD3_feasible_iff {v : ι → ℝ} (hSig : D.Sig = diagonal v) {lam s : ℝ}
    (hlam : 0 < lam) : rOfW lam v '' Wpoly s = rFeas lam s v :=
  (D.propD3_bijOn hSig hlam).1.image_eq

/-! ### Proposition D.3: the objective -/

/-- The objective of (25):
`F(r) = ∑ v_i θ*_i² (1 − r_i)² + ((θ* ⊙ r)ᵀ K (θ* ⊙ r))²`. -/
def Fdiag (v r : ι → ℝ) : ℝ :=
  ∑ i, v i * D.thetaStar i ^ 2 * (1 - r i) ^ 2 + (qf D.K (D.thetaStar * r)) ^ 2

theorem Fdiag_def (v r : ι → ℝ) :
    D.Fdiag v r =
      ∑ i, v i * D.thetaStar i ^ 2 * (1 - r i) ^ 2 + (qf D.K (D.thetaStar * r)) ^ 2 := (rfl)

/-- **Proposition D.3** (value): under `Σ = diag(v)`, for `λ ≥ 0` and `w ≥ 0` (in particular
for `w ∈ 𝒲_s`), `MSE_strat(θ_λ(w)) = σ² + F(r)` with `r = rOfW w`. -/
theorem propD3_value_eq {v : ι → ℝ} (hSig : D.Sig = diagonal v) {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    D.mse0 (D.weightedRidge lam w) = D.sigmaSq + D.Fdiag v (rOfW lam v w) := by
  rw [mse0_def, D.diag_weightedRidge_eq hSig hlam hw, Fdiag_def, hSig, qf_diagonal]
  have : ∑ i, v i * (D.thetaStar * rOfW lam v w - D.thetaStar) i ^ 2 =
      ∑ i, v i * D.thetaStar i ^ 2 * (1 - rOfW lam v w i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply, Pi.mul_apply]; ring
  rw [this]
  ring

/-- The objective of (25) is nonnegative. -/
theorem Fdiag_nonneg {v : ι → ℝ} (hv : ∀ i, 0 < v i) (r : ι → ℝ) : 0 ≤ D.Fdiag v r := by
  rw [Fdiag_def]
  have : 0 ≤ ∑ i, v i * D.thetaStar i ^ 2 * (1 - r i) ^ 2 :=
    Finset.sum_nonneg fun i _ => by have := hv i; positivity
  positivity

/-- `inf (c + A) = c + inf A` for a nonempty set bounded below. -/
theorem sInf_const_add_image {A : Set ℝ} (hne : A.Nonempty) (hbdd : BddBelow A) (c : ℝ) :
    sInf ((fun x => c + x) '' A) = c + sInf A := by
  have hne' : ((fun x => c + x) '' A).Nonempty := hne.image _
  obtain ⟨m, hm⟩ := hbdd
  have hbdd' : BddBelow ((fun x => c + x) '' A) := by
    refine ⟨c + m, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    simp only
    linarith [hm ha]
  apply le_antisymm
  · have : sInf ((fun x => c + x) '' A) - c ≤ sInf A := by
      apply le_csInf hne
      intro a ha
      have := csInf_le hbdd' ⟨a, ha, rfl⟩
      simp only at this
      linarith
    linarith
  · apply le_csInf hne'
    rintro _ ⟨a, ha, rfl⟩
    simp only
    linarith [csInf_le ⟨m, hm⟩ ha]

/-- **Proposition D.3** (exact equivalence, optimal values): for `λ > 0`,
`L^wt_{λ,s} = σ² + min_{r ∈ rFeas} F(r)`. -/
theorem propD3_Lwt_eq {v : ι → ℝ} (hSig : D.Sig = diagonal v) {lam : ℝ} (hlam : 0 < lam)
    (s : ℕ) : D.Lwt lam s = D.sigmaSq + sInf (D.Fdiag v '' rFeas lam s v) := by
  have hv := D.diag_pos_of_Sig hSig
  have hfun : Set.EqOn (fun w => D.mse0 (D.weightedRidge lam w))
      ((fun x => D.sigmaSq + x) ∘ D.Fdiag v ∘ rOfW lam v) (Wpoly s) := by
    intro w hw
    exact D.propD3_value_eq hSig hlam.le fun i => ((mem_Wpoly.1 hw).1 i).1
  rw [Lwt_def, hfun.image_eq, Set.image_comp, Set.image_comp, D.propD3_feasible_iff hSig hlam]
  apply sInf_const_add_image
  · refine ⟨D.Fdiag v 0, 0, ⟨fun i => ⟨le_rfl, by have := hv i; positivity⟩, ?_⟩, rfl⟩
    simp
  · exact ⟨0, by rintro _ ⟨r, _, rfl⟩; exact D.Fdiag_nonneg hv r⟩

/-- **Proposition D.3** (exact equivalence, minimisers): for `λ > 0` and `w ∈ 𝒲_s`, `w`
minimises the weighted relaxation over `𝒲_s` iff `r = rOfW w` minimises (25). -/
theorem propD3_isMinOn_iff {v : ι → ℝ} (hSig : D.Sig = diagonal v) {lam s : ℝ}
    (hlam : 0 < lam) {w : ι → ℝ} (hw : w ∈ Wpoly s) :
    IsMinOn (fun w => D.mse0 (D.weightedRidge lam w)) (Wpoly s) w ↔
      IsMinOn (D.Fdiag v) (rFeas lam s v) (rOfW lam v w) := by
  have hv := D.diag_pos_of_Sig hSig
  have hval : ∀ u ∈ Wpoly s, D.mse0 (D.weightedRidge lam u) =
      D.sigmaSq + D.Fdiag v (rOfW lam v u) :=
    fun u hu => D.propD3_value_eq hSig hlam.le fun i => ((mem_Wpoly.1 hu).1 i).1
  constructor
  · intro h r hr
    have hu := wOfR_mapsTo hlam hv hr
    have := h hu
    simp only [Set.mem_ofPred_eq, hval _ hu, hval _ hw, rOfW_wOfR hlam hv hr.1] at this
    change _ ≤ _
    linarith
  · intro h u hu
    have := h (rOfW_mapsTo hlam hv hu)
    simp only [Set.mem_ofPred_eq] at this ⊢
    rw [hval _ hu, hval _ hw]
    linarith

/-! ### Proposition D.3: convexity -/

omit [Fintype ι] [DecidableEq ι] in
/-- The box `0 ≤ r_i ≤ v_i/(v_i + λ)`. -/
theorem convex_box (lam : ℝ) (v : ι → ℝ) :
    Convex ℝ {r : ι → ℝ | ∀ i, 0 ≤ r i ∧ r i ≤ v i / (v i + lam)} := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := hx i
  have h2 := hy i
  constructor
  · nlinarith [mul_nonneg ha h1.1, mul_nonneg hb h2.1]
  · nlinarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h2.2 hb]

omit [DecidableEq ι] in
/-- The budget function `r ↦ ∑ λ r_i/(v_i(1 − r_i))` is convex on the box (`λ > 0`, `v > 0`). -/
theorem convexOn_budget {lam : ℝ} {v : ι → ℝ} (hlam : 0 < lam) (hv : ∀ i, 0 < v i) :
    ConvexOn ℝ {r : ι → ℝ | ∀ i, 0 ≤ r i ∧ r i ≤ v i / (v i + lam)}
      (fun r => ∑ i, lam * r i / (v i * (1 - r i))) := by
  refine ⟨convex_box lam v, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_div_mul_comm, mul_div_mul_comm, mul_div_mul_comm]
  have hk : 0 ≤ lam / v i := (div_pos hlam (hv i)).le
  have := frac_one_sub_convex (r_lt_one hlam (hv i) (hx i).2) (r_lt_one hlam (hv i) (hy i).2)
    ha hb hab
  calc lam / v i * ((a * x i + b * y i) / (1 - (a * x i + b * y i)))
      ≤ lam / v i * (a * (x i / (1 - x i)) + b * (y i / (1 - y i))) :=
        mul_le_mul_of_nonneg_left this hk
    _ = _ := by ring

/-- **Proposition D.3** (convexity of the feasible set of (25)). -/
theorem propD3_convex_feasible {v : ι → ℝ} (hSig : D.Sig = diagonal v) {lam : ℝ}
    (hlam : 0 < lam) (s : ℝ) : Convex ℝ (rFeas lam s v) :=
  (convexOn_budget hlam (D.diag_pos_of_Sig hSig)).convex_le s

/-- Convexity of `r ↦ qf K (θ* ⊙ r)` along convex combinations, and its nonnegativity. -/
theorem qf_K_convex_comb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y : ι → ℝ) :
    qf D.K (D.thetaStar * (a • x + b • y)) ≤
      a * qf D.K (D.thetaStar * x) + b * qf D.K (D.thetaStar * y) := by
  set X := D.thetaStar * x
  set Y := D.thetaStar * y
  have he : D.thetaStar * (a • x + b • y) = a • X + b • Y := by
    funext i
    simp only [X, Y, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hS := D.K_isSymm
  have h1 : qf D.K (a • X + b • Y) =
      a ^ 2 * qf D.K X + 2 * (a * b) * (X ⬝ᵥ (D.K *ᵥ Y)) + b ^ 2 * qf D.K Y := by
    rw [qf_add hS, qf_smul, qf_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]
    ring
  have h2 := qf_nonneg D.K_posDef.posSemidef (X - Y)
  rw [qf_sub hS] at h2
  rw [he, h1]
  have h3 := mul_nonneg (mul_nonneg ha hb) h2
  obtain rfl : b = 1 - a := by linarith
  nlinarith

/-- **Proposition D.3** (convexity of the objective of (25)): under `Σ = diag(v)` and `λ > 0`,
`F` is convex on the (convex) feasible set; hence (25) is a convex program. -/
theorem propD3_convex {v : ι → ℝ} (hSig : D.Sig = diagonal v) {lam : ℝ} (hlam : 0 < lam)
    (s : ℝ) : ConvexOn ℝ (rFeas lam s v) (D.Fdiag v) := by
  have hv := D.diag_pos_of_Sig hSig
  refine ⟨D.propD3_convex_feasible hSig hlam s, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [Fdiag_def, smul_eq_mul]
  -- the prediction term
  have hA : ∑ i, v i * D.thetaStar i ^ 2 * (1 - (a • x + b • y) i) ^ 2 ≤
      a * ∑ i, v i * D.thetaStar i ^ 2 * (1 - x i) ^ 2 +
        b * ∑ i, v i * D.thetaStar i ^ 2 * (1 - y i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc : 0 ≤ v i * D.thetaStar i ^ 2 := by have := hv i; positivity
    have e : 1 - (a * x i + b * y i) = a * (1 - x i) + b * (1 - y i) := by
      linear_combination -hab
    rw [e]
    have := mul_le_mul_of_nonneg_left (sq_convex_comb (u := 1 - x i) (w := 1 - y i) ha hb hab)
      hc
    linarith
  -- the strategic term
  have hq := D.qf_K_convex_comb ha hb hab x y
  have hq0 := qf_nonneg D.K_posDef.posSemidef (D.thetaStar * (a • x + b • y))
  have hB : qf D.K (D.thetaStar * (a • x + b • y)) ^ 2 ≤
      a * qf D.K (D.thetaStar * x) ^ 2 + b * qf D.K (D.thetaStar * y) ^ 2 :=
    (pow_le_pow_left₀ hq0 hq 2).trans (sq_convex_comb ha hb hab)
  linarith

/-! ### The diagonal set function (Propositions D.4, D.5) -/

/-- The predictive benefit `b_i(λ) = v_i²(v_i + 2λ)/(v_i + λ)² · θ*_i²`. -/
def bDiag (v : ι → ℝ) (lam : ℝ) (i : ι) : ℝ :=
  v i ^ 2 * (v i + 2 * lam) / (v i + lam) ^ 2 * D.thetaStar i ^ 2

theorem bDiag_def (v : ι → ℝ) (lam : ℝ) (i : ι) :
    D.bDiag v lam i = v i ^ 2 * (v i + 2 * lam) / (v i + lam) ^ 2 * D.thetaStar i ^ 2 := (rfl)

/-- The exposure `c_i(λ) = ω_i (v_i/(v_i + λ))² θ*_i²`. -/
def cDiag (v ω : ι → ℝ) (lam : ℝ) (i : ι) : ℝ :=
  ω i * (v i / (v i + lam)) ^ 2 * D.thetaStar i ^ 2

theorem cDiag_def (v ω : ι → ℝ) (lam : ℝ) (i : ι) :
    D.cDiag v ω lam i = ω i * (v i / (v i + lam)) ^ 2 * D.thetaStar i ^ 2 := (rfl)

/-- The gain `G_λ(S) = ∑_{i ∈ S} b_i(λ) − (∑_{i ∈ S} c_i(λ))²`. -/
def Gdiag (v ω : ι → ℝ) (lam : ℝ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, D.bDiag v lam i - (∑ i ∈ S, D.cDiag v ω lam i) ^ 2

theorem Gdiag_def (v ω : ι → ℝ) (lam : ℝ) (S : Finset ι) :
    D.Gdiag v ω lam S = ∑ i ∈ S, D.bDiag v lam i - (∑ i ∈ S, D.cDiag v ω lam i) ^ 2 := (rfl)

/-- Under `Σ = diag(v)` and `λ ≥ 0`, `θ^OR_i(S, λ) = v_i/(v_i + λ) θ*_i` on `S`, `0` off `S`. -/
theorem diag_thetaORS {v : ι → ℝ} (hSig : D.Sig = diagonal v) (S : Finset ι) {lam : ℝ}
    (hlam : 0 ≤ lam) (i : ι) :
    D.thetaORS S lam i = if i ∈ S then v i / (v i + lam) * D.thetaStar i else 0 := by
  rw [thetaORS_def]
  by_cases hi : i ∈ S
  · rw [extend_apply_mem _ _ hi, ite_eq_left_of_eq_true _ _ (eq_true hi), thetaORSS_def]
    have hmat : bSS D.Sig S + lam • (1 : Matrix S S ℝ) = diagonal fun j : S => v j + lam := by
      rw [hSig, bSS_diag, ← diagonal_one, ← diagonal_smul, diagonal_add]
      congr 1
      funext j
      simp
    have hne : ∀ j : S, v j + lam ≠ 0 := fun j => by
      have := D.diag_pos_of_Sig hSig j; positivity
    rw [hmat, inv_diagonal_mulVec_apply hne, SigSy_diag D hSig]
    change (v i + lam)⁻¹ * (v i * D.thetaStar i) = _
    ring
  · rw [extend_apply_not_mem _ _ hi, ite_eq_right_of_eq_false _ _ (eq_false hi)]

/-- **Proposition D.4** (exact diagonal fixed-`λ` objective). Under `Σ = diag(v)`,
`K = H⁻¹ = diag(ω)` and `λ ≥ 0`: `Φ_λ(S) = Φ_λ(∅) − G_λ(S)` and
`Φ_λ(∅) = σ² + ∑ᵢ v_i θ*_i²`. -/
theorem propD4_set_function {v ω : ι → ℝ} (hSig : D.Sig = diagonal v) (hK : D.K = diagonal ω)
    {lam : ℝ} (hlam : 0 ≤ lam) (S : Finset ι) :
    D.Phi S lam = D.Phi ∅ lam - D.Gdiag v ω lam S ∧
      D.Phi ∅ lam = D.sigmaSq + ∑ i, v i * D.thetaStar i ^ 2 := by
  have hv := D.diag_pos_of_Sig hSig
  have key : ∀ T : Finset ι, D.Phi T lam =
      D.sigmaSq + ∑ i, v i * D.thetaStar i ^ 2 - D.Gdiag v ω lam T := by
    intro T
    have hp : ∀ i, v i * (D.thetaORS T lam - D.thetaStar) i ^ 2 =
        v i * D.thetaStar i ^ 2 - if i ∈ T then D.bDiag v lam i else 0 := by
      intro i
      have := hv i
      have : v i + lam ≠ 0 := by positivity
      rw [Pi.sub_apply, D.diag_thetaORS hSig T hlam, bDiag_def]
      split_ifs
      · field_simp; ring
      · ring
    have hs : ∀ i, ω i * D.thetaORS T lam i ^ 2 = if i ∈ T then D.cDiag v ω lam i else 0 := by
      intro i
      rw [D.diag_thetaORS hSig T hlam, cDiag_def]
      split_ifs
      · ring
      · ring
    rw [Phi_def, mse0_def, hSig, hK, qf_diagonal, qf_diagonal, Finset.sum_congr rfl
      fun i _ => hp i, Finset.sum_congr rfl fun i _ => hs i, Finset.sum_sub_distrib,
      Finset.sum_ite_mem, Finset.sum_ite_mem, Gdiag_def]
    simp only [Finset.univ_inter]
    ring
  have h0 : D.Gdiag v ω lam ∅ = 0 := by simp [Gdiag_def]
  refine ⟨?_, by rw [key, h0, sub_zero]⟩
  rw [key S, key ∅, h0, sub_zero]

/-- **Proposition D.4** (consequence): under the diagonal setup with `λ ≥ 0`, `S` minimises
`Φ_λ` over `{|S| ≤ s}` iff it maximises `G_λ` over the same family. -/
theorem propD4_argmin_iff {v ω : ι → ℝ} (hSig : D.Sig = diagonal v) (hK : D.K = diagonal ω)
    {lam : ℝ} (hlam : 0 ≤ lam) (s : ℕ) (S : Finset ι) :
    IsMinOn (fun T => D.Phi T lam) {T | T.card ≤ s} S ↔
      IsMaxOn (D.Gdiag v ω lam) {T | T.card ≤ s} S := by
  have h := fun T => (D.propD4_set_function hSig hK hlam T).1
  rw [isMinOn_iff, isMaxOn_iff]
  refine forall₂_congr fun T _ => ?_
  rw [h S, h T]
  constructor <;> intro <;> linarith

/-- **Proposition D.4** (consequence, as sets): `argmin_{|S| ≤ s} Φ_λ = argmax_{|S| ≤ s} G_λ`. -/
theorem propD4_argmin_eq {v ω : ι → ℝ} (hSig : D.Sig = diagonal v) (hK : D.K = diagonal ω)
    {lam : ℝ} (hlam : 0 ≤ lam) (s : ℕ) :
    {S : Finset ι | S.card ≤ s ∧ IsMinOn (fun T => D.Phi T lam) {T | T.card ≤ s} S} =
      {S : Finset ι | S.card ≤ s ∧ IsMaxOn (D.Gdiag v ω lam) {T | T.card ≤ s} S} := by
  ext S
  simp only [Set.mem_ofPred_eq, D.propD4_argmin_iff hSig hK hlam s S]

/-- **Proposition D.5** (submodularity of the diagonal gain): under `K = H⁻¹ = diag(ω)`
(so `c_i(λ) ≥ 0`), `G_λ` is submodular for every `λ` (in particular every `λ ≥ 0`). -/
theorem propD5_submodular {v ω : ι → ℝ} (hK : D.K = diagonal ω) (lam : ℝ) :
    IsSubmodularSetFn (D.Gdiag v ω lam) := by
  have hc : ∀ i, 0 ≤ D.cDiag v ω lam i := fun i => by
    have := D.diag_pos_of_K hK i
    rw [cDiag_def]; positivity
  rw [isSubmodularSetFn_iff_diminishingReturns]
  intro S T hST e he
  have heS : e ∉ S := fun h => he (hST h)
  simp only [Gdiag_def, Finset.sum_insert he, Finset.sum_insert heS]
  have hC : ∑ i ∈ S, D.cDiag v ω lam i ≤ ∑ i ∈ T, D.cDiag v ω lam i :=
    Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ => hc i
  nlinarith [mul_le_mul_of_nonneg_left hC (hc e)]

end StratData

/-! ### Non-vacuity: an explicit diagonal instance -/

/-- An explicit instance: `Σ = diag(1, 2)`, `K = diag(1, 1)`, `θ* = (1, 1)`, `σ² = 1`. -/
def exDiag : StratData (Fin 2) where
  Sig := diagonal ![1, 2]
  K := diagonal ![1, 1]
  thetaStar := ![1, 1]
  sigmaSq := 1
  Sig_posDef := posDef_diagonal_iff.2 fun i => by fin_cases i <;> simp
  K_posDef := posDef_diagonal_iff.2 fun i => by fin_cases i <;> simp

/-- Proposition D.4 applies to `exDiag`: `Φ_1(∅) = 1 + 1 + 2 = 4`. -/
example : exDiag.Phi ∅ 1 = 4 := by
  rw [(exDiag.propD4_set_function (v := ![1, 2]) (ω := ![1, 1]) rfl rfl zero_le_one ∅).2]
  change (1 : ℝ) + ∑ i : Fin 2, ![(1 : ℝ), 2] i * ![(1 : ℝ), 1] i ^ 2 = 4
  rw [Fin.sum_univ_two]
  norm_num

/-- Proposition D.5 applies to `exDiag`. -/
example : IsSubmodularSetFn (exDiag.Gdiag ![1, 2] ![1, 1] 1) :=
  exDiag.propD5_submodular rfl 1

/-- Proposition D.3 applies to `exDiag`: the feasible sets correspond and (25) is convex. -/
example : StratData.rOfW 1 ![1, 2] '' StratData.Wpoly 1 = StratData.rFeas 1 1 ![1, 2] ∧
    ConvexOn ℝ (StratData.rFeas 1 1 ![1, 2]) (exDiag.Fdiag ![1, 2]) :=
  ⟨exDiag.propD3_feasible_iff rfl one_pos, exDiag.propD3_convex rfl one_pos 1⟩

end Papers.arxiv_2606_18867
