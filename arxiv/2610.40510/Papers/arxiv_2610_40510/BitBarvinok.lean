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

private lemma integer_polynomial (P : ℚ[X]) :
    ∃ b : List ℤ, ∃ D : ℕ, 0 < D ∧ ∀ i : ℕ, (D : ℚ)⁻¹ * (b.getD i 0 : ℚ) = P.coeff i := by
  let D := ∏ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).den
  have hD : 0 < D := Finset.prod_pos fun _ _ => Rat.den_pos _
  let f : ℕ → ℤ := fun i => (P.coeff i).num * ((D / (P.coeff i).den : ℕ) : ℤ)
  refine ⟨(List.range (P.natDegree + 1)).map f, D, hD, fun i => ?_⟩
  by_cases hi : i ≤ P.natDegree
  · rw [get_range_map _ _ hi]
    have hd : (P.coeff i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (P.coeff j).den)
      (Finset.mem_range_succ_iff.mpr hi)
    have hmul : (D : ℚ) = ((P.coeff i).den : ℚ) * ((D / (P.coeff i).den : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd).symm
    have hne : (D : ℚ) ≠ 0 := by positivity
    dsimp only [f]
    rw [Int.cast_mul, Int.cast_natCast, ← div_eq_inv_mul, div_eq_iff hne]
    conv_rhs => rhs; rw [hmul]
    have hv := (div_eq_iff (by exact_mod_cast (P.coeff i).den_ne_zero :
      ((P.coeff i).den : ℚ) ≠ 0)).mp (Rat.num_div_den (P.coeff i))
    rw [hv]; ring
  · rw [List.getD_eq_default _ _ (by simp; omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private noncomputable def changePoly (δ : ℝ) : ℚ[X] :=
  (Complex.intervalConformalPoly δ).comp
    (Polynomial.C (Complex.intervalConformalTarget δ) * Polynomial.X)

private noncomputable def sleeveBound (δ : ℝ) : ℝ :=
  max (4 * (Complex.intervalConformalScale δ : ℝ) * (Complex.intervalConformalDeg δ : ℝ))
    (4 * (1 + 1 / δ))

private lemma adjusted_tolerance {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, ∀ N : ℕ, 0 < N → ∀ ε : ℚ, 0 < (ε : ℝ) → ∀ z : ℝ, 0 < z →
      ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ (ε : ℝ) ∧
        barvinokDeg N z (z * δ) ε' = degree L N (precision ε) := by
  let S := Complex.intervalConformalScale δ
  let B := sleeveBound δ
  have hs : 0 < (S : ℝ) := Nat.cast_pos.mpr (Complex.intervalConformalScale_pos hδ)
  have hb : 0 < B := (by positivity : 0 < 4 * (1 + 1 / δ)).trans_le (le_max_right _ _)
  obtain ⟨L, hL⟩ := exists_nat_gt ((S : ℝ) * (Real.log B + 1))
  refine ⟨L, fun N hN ε hε z hz => ?_⟩
  let X := (N + 1) * precision ε
  have hεq : 0 < ε := by exact_mod_cast hε
  have hprec : 1 / (ε : ℝ) ≤ (precision ε : ℝ) := by
    exact_mod_cast (Nat.le_ceil (1 / ε))
  have hx : 0 < X := Nat.mul_pos (Nat.succ_pos _) (Nat.ceil_pos.mpr (by positivity))
  have hsize : 1 ≤ (X.size : ℝ) := by
    have h : 0 < X.size := Nat.lt_size.mpr (by rw [pow_zero]; exact hx)
    exact_mod_cast (show 1 ≤ X.size from h)
  have hlogX : Real.log (X : ℝ) ≤ (X.size : ℝ) := by
    have hX2 : (X : ℝ) ≤ 2 ^ X.size := by exact_mod_cast (Nat.lt_size_self X).le
    refine (Real.log_le_log (by positivity) hX2).trans ?_
    rw [Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
    exact mul_le_of_le_one_right (by positivity) hlog2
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
      _ ≤ _ := mul_le_mul_of_nonneg_right hL.le (by positivity)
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
    set ψ : ℚ[X] := (Complex.intervalConformalPoly δ).comp
      (Polynomial.C (Complex.intervalConformalTarget δ) * Polynomial.X)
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
theorem plan_base (δ : ℝ) (L : ℕ) :
    ∃ p : Plan, 0 < p.denominator ∧ p.factor = L ∧
      ∀ (m : ℕ) (z : ℚ) (a : List ℚ) (f : ℕ → ℝ),
        (∀ j ≤ m, (a.getD j 0 : ℝ) = f j) →
        (estimateBase p m z a : ℝ) = barvinokSeed (z : ℝ) δ m f := by
  obtain ⟨b, D, hD, hb⟩ := integer_polynomial (changePoly δ)
  let p : Plan := ⟨L, b, D⟩
  refine ⟨p, hD, rfl, fun m z a f ha => ?_⟩
  by_cases hm : m = 0
  · simp [estimateBase, barvinokSeed, hm]
  rw [base_eq p δ hb hm z a (fun j => a.getD j 0) (fun _ _ => rfl)]
  exact seed_ratCast_congr z δ m _ _ ha

/-- For a fixed sleeve width one finite plan suffices for all targets in `(0, 1]`,
all degree bounds, and all requested rational accuracies. -/
theorem exists_plan {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Plan, 0 < p.denominator ∧
      ∀ N : ℕ, 0 < N → ∀ z : ℚ, 0 < (z : ℝ) → (z : ℝ) ≤ 1 →
      ∀ ε : ℚ, 0 < (ε : ℝ) → (ε : ℝ) < 1 →
      ∀ P : ℚ[X], P.natDegree ≤ N → P.eval 0 = 1 →
      (∀ w ∈ complexNbhd (realIccC 0 (z : ℝ)) δ, (P.map (algebraMap ℚ ℂ)).eval w ≠ 0) →
      let m := degree p.factor N (precision ε)
      ∀ a : List ℚ, (∀ j ≤ m, a.getD j 0 = logSeriesCoeff P j) →
        (1 - (ε : ℝ)) * (P.map (algebraMap ℚ ℝ)).eval (z : ℝ) ≤ (estimate p m z a : ℝ) ∧
        (estimate p m z a : ℝ) ≤ (1 + (ε : ℝ)) * (P.map (algebraMap ℚ ℝ)).eval (z : ℝ) := by
  obtain ⟨L, hL⟩ := adjusted_tolerance hδ
  obtain ⟨p, hD, rfl, hb⟩ := plan_base δ L
  refine ⟨p, hD, fun N hN z hz hz1 ε hε hε1 P hdeg h0 hnz => ?_⟩
  intro m a ha
  obtain ⟨e, he, heε, heq⟩ := hL N hN ε hε z hz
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
    exact congrArg (· ^ (2 ^ m : ℕ)) (hb m z a _ (fun j hj => by rw [ha j hj, hlog j hj]))
  rw [hv]
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith : 1 - (ε : ℝ) ≤ 1 - e / 2)
      hres.1.le).trans hres.2.2.1,
    hres.2.2.2.1.trans (mul_le_mul_of_nonneg_right (add_le_add_right heε 1) hres.1.le)⟩

end Papers.arxiv_2610_40510.BitCounting
