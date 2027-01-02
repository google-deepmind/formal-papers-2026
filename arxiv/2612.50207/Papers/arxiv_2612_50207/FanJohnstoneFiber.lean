/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FanJohnstoneInput
public import Papers.arxiv_2612_50207.FanJohnstoneDeletedWeight
public import Papers.arxiv_2612_50207.FanJohnstoneSchurMatrix
import Mathlib.Tactic

/-! # Conditional fluctuation bound for a fixed second view -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory Set

/-- Effective hat spectrum in the signed covariance representation at level `t`.
The centered fit removes the constant observation direction indexed by `j`. -/
noncomputable abbrev effectiveSchurHat {n : ℕ} (c : Bool) (h : Fin n → ℝ) (j : Fin n)
    (t : ℝ) : Fin n → ℝ :=
  if c then Function.update h j (t^2) else h

/-- Conditions on a fixed second view used for the conditional Gaussian estimate. -/
def FanJohnstoneRegularAt {n : ℕ} (p : ℕ) (x : ℝ) (c : Bool) (h : Fin n → ℝ)
    (j : Fin n) (b B K t : ℝ) : Prop :=
  0 < t ∧ t < Real.sqrt (⨆ i, h i) ∧ t ≤ K ∧
  SchurEdgeRegularAt p x (effectiveSchurHat c h j t) b B t ∧
  ∀ i, |finiteSchurWeights (effectiveSchurHat c h j t) t i| ≤ K

/-- The conditional estimate has constants independent of the realized second view
and of the evaluation level within the stated regularity bounds. -/
theorem fanJohnstone_fixed_design_tail (hFJ : FanJohnstoneGaussianLeftEdgeEstimate)
    {lo hi b B K ε : ℝ} (hlo : 0 < lo) (hb : 0 < b) (hK : 0 < K) (hε : 0 < ε) :
    ∃ D > (0 : ℝ), ∃ n₀ : ℕ, ∀ {n p q : ℕ} (_ : 0 < n) (hp : 0 < p),
      n₀ ≤ n → (p : ℝ) / n ∈ Icc lo hi →
      ∀ (c : Bool) (Y : Matrix (Fin n) (Fin q) ℝ) (x y t : ℝ) (h : Fin n → ℝ) (j : Fin n),
      (c = true → h j = 0) → FanJohnstoneRegularAt p x c h j b B K t →
      (fanJohnstoneSchurWeight n c Y y t).charpoly =
        (diagonal (finiteSchurWeights (effectiveSchurHat c h j t) t)).charpoly →
      (gaussianDesignLaw n p).real {X | D * (n : ℝ)^(-(2/3 : ℝ)) <
        |signedSampleSchurMinEigenvalue n (schurObservationProjection n c * X)
          (schurObservationProjection n c * Y) x y hp t - finiteShiftedEdge p x h t|} ≤ ε := by
  obtain ⟨A,hA,n₀,hfj⟩ := hFJ lo hi b B K ε hlo hb hε
  refine ⟨A * lo^(-(2/3 : ℝ)) + K, by positivity, n₀, ?_⟩
  intro n p q hn hp hcut hratio c Y x y t h j hj hg hspec
  obtain ⟨ht,htop,htK,hreg,hw⟩ := hg
  let k := effectiveSchurHat c h j t
  have htail := hfj n p hp hcut hn hratio k x t hreg hw (fanJohnstoneSchurWeight n c Y y t)
    (fanJohnstoneSchurWeight_isHermitian n c Y y t) hspec
    (fun X ↦ fanJohnstoneSignedCovariance_isHermitian n c X Y y t)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hscale : (p : ℝ)^(-(2/3 : ℝ)) ≤ lo^(-(2/3 : ℝ)) * (n : ℝ)^(-(2/3 : ℝ)) := by
    rw [← Real.mul_rpow hlo.le hn'.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hlo hn') ((le_div_iff₀ hn').mp hratio.1) (by norm_num)
  have hinv : (n : ℝ)⁻¹ ≤ (n : ℝ)^(-(2/3 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  have hchange : |finiteShiftedEdge p x h t - finiteShiftedEdge p x k t| ≤ t/n := by
    cases c with
    | false => simpa only [k,effectiveSchurHat,Bool.false_eq_true,ite_false,sub_self,abs_zero]
        using div_nonneg ht.le hn'.le
    | true =>
      obtain ⟨h₁,h₂⟩ := finiteShiftedEdge_delete_zero_mode hp x h j (hj rfl) ht htop
      exact (abs_of_nonneg h₁).le.trans h₂
  have htwidth : t/n ≤ K * (n : ℝ)^(-(2/3 : ℝ)) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul htK hinv (inv_nonneg.mpr hn'.le) hK.le
  apply (measureReal_mono ?_).trans htail
  intro X he
  rw [Set.mem_ofPred_eq, signedSampleSchurMinEigenvalue_eq_fanJohnstone] at he
  let v := (fanJohnstoneSignedCovariance_isHermitian n c X Y y t).eigenvalues₀
    ⟨p-1, by simpa using Nat.sub_lt hp zero_lt_one⟩
  change A * (p : ℝ)^(-(2/3 : ℝ)) < |v - finiteShiftedEdge p 0 k t|
  have hdiff : finiteShiftedEdge p x k t = t*x + finiteShiftedEdge p 0 k t := by
    simp [finiteShiftedEdge]
  have htri := abs_sub_le (t*x+v) (finiteShiftedEdge p x k t) (finiteShiftedEdge p x h t)
  rw [hdiff, add_sub_add_left_eq_sub] at htri
  rw [abs_sub_comm (t*x + finiteShiftedEdge p 0 k t), ← hdiff] at htri
  change (A * lo^(-(2/3 : ℝ)) + K) * (n : ℝ)^(-(2/3 : ℝ)) <
    |t*x+v - finiteShiftedEdge p x h t| at he
  have ha := mul_le_mul_of_nonneg_left hscale hA.le
  linarith only [ha, htri, hchange.trans htwidth, he]

end Papers.arxiv_2612_50207
