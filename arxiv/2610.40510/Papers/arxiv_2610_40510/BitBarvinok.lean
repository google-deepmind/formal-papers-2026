module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.BitCountingTime

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A rational implementation of Barvinok interpolation

A positive relative sleeve width fixes a single rational polynomial and a single integer
multiplier. The program needs only the bit length of an integer to choose the degree. To apply
Lemma 5.8 at precisely this degree, we exhibit a tighter real tolerance for which the analytic
degree formula agrees with the integer rule.
-/

public section

namespace Papers.arxiv_2610_40510.BitCounting

open scoped Polynomial

open RationalSleeve

private lemma log_size {x : ℝ} (hx : 0 < x) {n : ℕ} (h : x ≤ (n : ℝ)) :
    Real.log x ≤ (n.size : ℝ) := by
  have hpow : (n : ℝ) ≤ 2 ^ n.size := by exact_mod_cast (Nat.lt_size_self n).le
  refine (Real.log_le_log hx (h.trans hpow)).trans ?_
  rw [Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  exact mul_le_of_le_one_right (by positivity) hlog2

private noncomputable def sleeveBound (δ : ℝ) : ℝ :=
  max (4 * (RationalSleeve.scale δ : ℝ) * (RationalSleeve.deg δ : ℝ))
    (4 * (1 + 1 / δ))

private lemma sleeveBound_le (δ : ℝ) :
    sleeveBound δ ≤ (degreePrefactor (index δ) : ℝ) := by
  have hk : 1 / δ ≤ (index δ : ℝ) := Nat.le_ceil _
  rw [sleeveBound]
  refine max_le ?_ ?_
  · exact_mod_cast (le_max_left (4 * order (index δ) * order (index δ))
      (4 * (1 + index δ)))
  · refine (mul_le_mul_of_nonneg_left (add_le_add_right hk 1) (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
    exact_mod_cast (le_max_right (4 * order (index δ) * order (index δ))
      (4 * (1 + index δ)))

/-- The integer rule gives precisely the analytic order at a tighter tolerance. -/
lemma adjusted_tolerance {δ : ℝ} (hδ : 0 < δ) :
    ∀ N : ℕ, 0 < N → ∀ ε : ℚ, 0 < (ε : ℝ) → ∀ z : ℝ, 0 < z →
      ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ (ε : ℝ) ∧
        barvinokDeg N z (z * δ) ε' = degree (degreeFactor (index δ)) N (precision ε) := by
  let S := RationalSleeve.scale δ
  let B := sleeveBound δ
  have hs : 0 < (S : ℝ) := Nat.cast_pos.mpr (RationalSleeve.scale_pos δ)
  have hb : 0 < B := (by positivity : 0 < 4 * (1 + 1 / δ)).trans_le (le_max_right _ _)
  let L := degreeFactor (index δ)
  have hL : (S : ℝ) * (Real.log B + 1) ≤ (L : ℝ) := by
    unfold L degreeFactor
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (log_size hb (sleeveBound_le δ)) 1) hs.le
  intro N hN ε hε z hz
  let X := (N + 1) * precision ε
  have hεq : 0 < ε := by exact_mod_cast hε
  have hprec : 1 / (ε : ℝ) ≤ (precision ε : ℝ) := by
    exact_mod_cast (Nat.le_ceil (1 / ε))
  have hx : 0 < X := Nat.mul_pos (Nat.succ_pos _) (Nat.ceil_pos.mpr (by positivity))
  have hsize : 1 ≤ (X.size : ℝ) := by
    have h : 0 < X.size := Nat.lt_size.mpr (by rw [pow_zero]; exact hx)
    exact_mod_cast (show 1 ≤ X.size from h)
  have hlogX := log_size (Nat.cast_pos.mpr hx) le_rfl
  have hb1 : 1 ≤ B := le_trans (by have := one_div_pos.mpr hδ; linarith :
      1 ≤ 4 * (1 + 1 / δ)) (le_max_right _ _)
  have hlog : Real.log (B * ((N + 1 : ℕ) : ℝ) / ε) ≤ ((L * X.size : ℕ) : ℝ) / S := by
    have hx' : (X : ℝ) = ((N + 1 : ℕ) : ℝ) * (precision ε : ℝ) := Nat.cast_mul _ _
    have hle : B * ((N + 1 : ℕ) : ℝ) / ε ≤ B * X := by
      rw [hx', ← mul_assoc, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hprec (by positivity)
    refine (Real.log_le_log (by positivity) hle).trans ?_
    rw [Real.log_mul hb.ne' (by positivity), le_div_iff₀ hs, Nat.cast_mul L X.size]
    have hle' : Real.log B + Real.log X ≤ (Real.log B + 1) * X.size := by
      nlinarith [Real.log_nonneg hb1]
    calc
      _ ≤ (Real.log B + 1) * X.size * S := mul_le_mul_of_nonneg_right hle' hs.le
      _ = (S : ℝ) * (Real.log B + 1) * X.size := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hL (by positivity)
  let Y := Real.exp (((L * X.size : ℕ) : ℝ) / S)
  have hy : 0 < Y := Real.exp_pos _
  have hy' : B * ((N + 1 : ℕ) : ℝ) / ε ≤ Y := by
    rw [← Real.exp_log (by positivity : 0 < B * ((N + 1 : ℕ) : ℝ) / ε)]
    exact Real.exp_le_exp.mpr hlog
  let e := B * ((N + 1 : ℕ) : ℝ) / Y
  have he : 0 < e := by dsimp only [e]; positivity
  refine ⟨e, he, (div_le_iff₀ hy).mpr ?_, ?_⟩
  · rw [mul_comm (ε : ℝ)]; exact (div_le_iff₀ hε).mp hy'
  have heq : B * ((N + 1 : ℕ) : ℝ) / e = Y := by
    dsimp only [e]
    field_simp
  rw [barvinokDeg, ite_eq_left ⟨hz, mul_pos hz hδ, he, hN⟩, mul_div_cancel_left₀ _ hz.ne']
  change ⌈(S : ℝ) * Real.log (B * ((N + 1 : ℕ) : ℝ) / e)⌉₊ + 2 = L * X.size + 2
  rw [heq, show Y = _ from rfl, Real.log_exp, mul_div_cancel₀ _ hs.ne', Nat.ceil_natCast]

private lemma base_eq (p : Plan) (δ : ℝ)
    (hp : ∀ j, (p.denominator : ℚ)⁻¹ * (p.numerators.getD j 0 : ℚ) = (changePoly δ).coeff j)
    {m : ℕ} (hm : m ≠ 0) (z : ℚ) (a : List ℚ) (f : ℕ → ℚ)
    (ha : ∀ j ≤ m, a.getD j 0 = f j) :
    estimateBase p m z a = barvinokSeed z δ m f := by
  let scaled := (List.range (m + 1)).map fun j : ℕ => z ^ j * a.getD j 0
  have hs : ∀ j ≤ m, scaled.getD j 0 = z ^ j * f j := fun j hj => by
    rw [show scaled = _ from rfl, get_range_map _ _ hj, ha j hj]
  have hsum : ((List.range m).map fun k =>
      composeCoeff m scaled p.numerators p.denominator (k + 1)).sum =
      ∑ k ∈ Finset.Icc 1 m, (truncSeriesComp m (fun j => z ^ j * f j)
        (fun j => algebraMap ℚ ℚ ((changePoly δ).coeff j))) k := by
    rw [sum_one_to m (composeCoeff m scaled p.numerators p.denominator)]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact composeCoeff_spec _ _ _ _ (changePoly δ) hs (fun j _ => hp j) (Finset.mem_Icc.mp hk).2
  rw [estimateBase, ite_eq_right hm]
  change expStart m _ = _
  rw [hsum, barvinokSeed, ite_eq_right hm]
  simp only [expStart, sum_range_list, expSeed, changePoly]

private lemma seed_ratCast_congr (z₀ : ℚ) (δ : ℝ) (m : ℕ)
    (ℓQ : ℕ → ℚ) (ℓR : ℕ → ℝ) (hℓ : ∀ k ≤ m, (ℓQ k : ℝ) = ℓR k) :
    ((barvinokSeed z₀ δ m ℓQ : ℚ) : ℝ) = barvinokSeed (z₀ : ℝ) δ m ℓR := by
  by_cases hm : m = 0
  · simp [barvinokSeed, hm]
  · simp only [barvinokSeed, hm, ↓reduceIte]
    set ψ : ℚ[X] := (RationalSleeve.poly δ).comp
      (Polynomial.C (RationalSleeve.target δ) * Polynomial.X)
    have hcoeffQ : (fun k ↦ algebraMap ℚ ℚ (ψ.coeff k)) = fun k ↦ ψ.coeff k := rfl
    have hcoeffR : (fun k ↦ algebraMap ℚ ℝ (ψ.coeff k)) =
        fun k ↦ (ψ.map (algebraMap ℚ ℝ)).coeff k := funext fun k ↦ by simp
    have hcompQ := (truncSeriesComp_spec m (fun j ↦ z₀ ^ j * ℓQ j) ψ)
    have hcompR := (truncSeriesComp_spec m (fun j ↦ (z₀ : ℝ) ^ j * ℓR j)
      (ψ.map (algebraMap ℚ ℝ)))
    have hhatL : ((∑ k ∈ Finset.Icc 1 m,
          (truncSeriesComp m (fun j ↦ z₀ ^ j * ℓQ j)
            (fun k ↦ algebraMap ℚ ℚ (ψ.coeff k))) k : ℚ) : ℝ) =
        ∑ k ∈ Finset.Icc 1 m,
          (truncSeriesComp m (fun j ↦ (z₀ : ℝ) ^ j * ℓR j)
            (fun k ↦ algebraMap ℚ ℝ (ψ.coeff k))) k := by
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      rw [hcoeffQ, hcoeffR, hcompQ k hkm, hcompR k hkm]
      let S : ℚ[X] := ∑ j ∈ Finset.Icc 1 m, Polynomial.C (z₀ ^ j * ℓQ j) * ψ ^ j
      have hmap : (S.map (algebraMap ℚ ℝ)).coeff k =
          (∑ j ∈ Finset.Icc 1 m, Polynomial.C ((z₀ : ℝ) ^ j * ℓR j) *
            (ψ.map (algebraMap ℚ ℝ)) ^ j).coeff k := by
        dsimp only [S]; rw [Polynomial.map_sum]
        refine congrArg (fun p : ℝ[X] ↦ p.coeff k) (Finset.sum_congr rfl fun j hj ↦ ?_)
        have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
        simp [hℓ j hjm]
      have hcm : ((S.coeff k : ℚ) : ℝ) = (S.map (algebraMap ℚ ℝ)).coeff k :=
        (Polynomial.coeff_map (algebraMap ℚ ℝ) k).symm
      exact hcm.trans hmap
    dsimp only [expSeed]
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast,
      hhatL]

/-- One fixed rational coefficient vector works for every order and target. -/
theorem plan_base (δ : ℝ) :
    let p := makePlan (index δ)
    ∀ (m : ℕ) (z : ℚ) (a : List ℚ) (f : ℕ → ℝ),
      (∀ j ≤ m, (a.getD j 0 : ℝ) = f j) →
      (estimateBase p m z a : ℝ) = barvinokSeed (z : ℝ) δ m f := by
  intro p m z a f ha
  by_cases hm : m = 0
  · simp [estimateBase, barvinokSeed, hm]
  rw [base_eq p δ (makePlan_coeff δ) hm z a (fun j => a.getD j 0) (fun _ _ => rfl)]
  exact seed_ratCast_congr z δ m _ _ ha

/-- For a fixed sleeve width one finite plan suffices for all targets in `(0, 1]`,
all degree bounds, and all requested rational accuracies. -/
theorem plan_correct {δ : ℝ} (hδ : 0 < δ) :
    let p := makePlan (index δ)
    ∀ N : ℕ, 0 < N → ∀ z : ℚ, 0 < (z : ℝ) → (z : ℝ) ≤ 1 →
    ∀ ε : ℚ, 0 < (ε : ℝ) → (ε : ℝ) < 1 →
    ∀ P : ℚ[X], P.natDegree ≤ N → P.eval 0 = 1 →
    (∀ w ∈ complexNbhd (realIccC 0 (z : ℝ)) δ, (P.map (algebraMap ℚ ℂ)).eval w ≠ 0) →
    let m := degree p.factor N (precision ε)
    ∀ a : List ℚ, (∀ j ≤ m, a.getD j 0 = logSeriesCoeff P j) →
      (1 - (ε : ℝ)) * (P.map (algebraMap ℚ ℝ)).eval (z : ℝ) ≤ (estimate p m z a : ℝ) ∧
      (estimate p m z a : ℝ) ≤ (1 + (ε : ℝ)) * (P.map (algebraMap ℚ ℝ)).eval (z : ℝ) := by
  intro p N hN z hz hz1 ε hε hε1 P hdeg h0 hnz m a ha
  obtain ⟨e, he, heε, heq⟩ := adjusted_tolerance hδ N hN ε hε z hz
  let R := P.map (algebraMap ℚ ℝ)
  have hR0 : R.eval 0 = 1 := by
    simpa [R, h0] using Polynomial.eval_map_apply (p := P) (algebraMap ℚ ℝ) 0
  have hwidth : (z : ℝ) * δ ≤ δ := mul_le_of_le_one_left hδ.le hz1
  have hRnz : ∀ w ∈ complexNbhd (realIccC 0 (z : ℝ)) ((z : ℝ) * δ),
      (R.map (algebraMap ℝ ℂ)).eval w ≠ 0 := by
    intro w hw
    have hmap : R.map (algebraMap ℝ ℂ) = P.map (algebraMap ℚ ℂ) := by
      rw [show R = _ from rfl, Polynomial.map_map]
      congr 1
    rw [hmap]
    exact hnz _ (lt_of_lt_of_le hw hwidth)
  obtain ⟨_, _, hBI⟩ := barvinok_taylor_interpolation hz.le (mul_pos hz hδ)
  have hres := hBI N e he (heε.trans_lt hε1) R
    (Polynomial.natDegree_map_le.trans hdeg) (by rw [hR0]; exact one_pos) hRnz
  change barvinokDeg N (z : ℝ) ((z : ℝ) * δ) e = m at heq
  simp only [heq, hR0, inv_one, map_one, one_mul, mul_div_cancel_left₀ _ hz.ne'] at hres
  have hlog : ∀ j ≤ m, ((logSeriesCoeff P j : ℚ) : ℝ) = logSeriesCoeff R j := by
    intro j _
    have h := logSeriesCoeffFrom_map (algebraMap ℚ ℝ) (fun i => P.coeff i) j
    have hc : (fun i => (algebraMap ℚ ℝ) (P.coeff i)) = fun i => R.coeff i :=
      funext fun i => by simp [R]
    rw [hc] at h
    exact h
  have hv : (estimate p m z a : ℝ) =
      barvinokTaylorEval (1 : ℝ) (z : ℝ) δ m (logSeriesCoeff R) := by
    rw [estimate, Rat.cast_pow, barvinokTaylorEval, one_mul]
    exact congrArg (· ^ (2 ^ m : ℕ)) (plan_base δ m z a _ (fun j hj => by rw [ha j hj, hlog j hj]))
  rw [hv]
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith : 1 - (ε : ℝ) ≤ 1 - e / 2)
      hres.1.le).trans hres.2.2.1,
    hres.2.2.2.1.trans (mul_le_mul_of_nonneg_right (add_le_add_right heε 1) hres.1.le)⟩

end Papers.arxiv_2610_40510.BitCounting
