module

/-
Source attribution:
Formalizes Lemma 5.8 (Barvinok Taylor interpolation and truncated log-series algebra) of
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold"
by Zejia Chen, Chunyang Wang, and Xinyuan Zhang (arXiv:2610.40510v2).
-/

public import PaperLib.Analysis.Complex.LogTaylorSleeve
public import PaperLib.Analysis.Complex.ZeroFreePoly.LogApprox
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Barvinok Taylor Interpolation and Truncated Log-Series Algebra

Formalizes Lemma 5.8 (`barvinok_taylor_interpolation`) of arXiv:2610.40510v2 together with
the step-counted computation model `Costed`, truncated log-series algebra (`logSeriesCoeff`,
`truncPolyMul`, `truncSeriesComp`, `truncSeriesInv`), and the bridge `barvinok_logApprox_bridge`
to `PaperLib.Analysis.Complex.ZeroFreePoly.LogApprox` and `LogTaylorSleeve`.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2610_40510

/-! ### 1. Complex Neighborhoods, Step-Counted Computation, and Log-Series Coefficients -/

section BarvinokCore

/-- Open `η`-neighborhood `D(S, η) = {z ∈ ℂ | dist(z, S) < η}` of a complex subset `S`. -/
@[expose] noncomputable def complexNbhd (S : Set ℂ) (η : ℝ) : Set ℂ :=
  {z : ℂ | Metric.infDist z S < η}

/-- Closed real interval `[a, b]` embedded into `ℂ`. -/
@[expose] def realIccC (a b : ℝ) : Set ℂ :=
  ((↑) : ℝ → ℂ) '' Set.Icc a b


/-- Explicit deterministic computation pairing a value `val : α` with its total step count
`steps : ℕ`. -/
structure Costed (α : Type*) where
  /-- The deterministic output value. -/
  val : α
  /-- Total step count charged during the deterministic computation. -/
  steps : ℕ

/-- Return a value with zero additional step charge. -/
@[expose] def Costed.pure {α : Type*} (a : α) : Costed α := ⟨a, 0⟩

/-- Sequential composition of step-counted computations, summing step counts. -/
@[expose] def Costed.bind {α β : Type*} (c : Costed α) (f : α → Costed β) : Costed β :=
  let r := f c.val
  ⟨r.val, c.steps + r.steps⟩

/-- Add an explicit bookkeeping/arithmetic step charge `k` to a step-counted computation. -/
@[expose] def Costed.charge {α : Type*} (k : ℕ) (c : Costed α) : Costed α :=
  ⟨c.val, c.steps + k⟩

/-- Exact degree-`k` Taylor coefficient of `log P` at `0` from the coefficient sequence
`a : ℕ → K` (with `a 0 = 1`), via Newton's recurrence
`ℓ_k = a_k - k⁻¹ ∑_{j=1}^{k-1} j ℓ_j a_{k-j}`. -/
@[expose] def logSeriesCoeffFrom {K : Type*} [Field K] (a : ℕ → K) : ℕ → K
  | 0 => 0
  | k + 1 =>
      a (k + 1) -
        ((k + 1 : ℕ) : K)⁻¹ *
          ∑ j ∈ (Finset.Icc 1 k).attach,
            (j.1 : K) * logSeriesCoeffFrom a j.1 * a (k + 1 - j.1)
termination_by k => k
decreasing_by
  have hj := (Finset.mem_Icc.mp j.2).2
  omega

/-- Exact `k`-th Taylor coefficient of `log P` at `0` for `P : K[X]`. -/
@[expose] noncomputable def logSeriesCoeff {K : Type*} [Field K] (P : K[X]) (k : ℕ) : K :=
  logSeriesCoeffFrom (fun j ↦ P.coeff j) k

lemma logSeriesCoeffFrom_zero {K : Type*} [Field K] (a : ℕ → K) :
    logSeriesCoeffFrom a 0 = 0 := by
  rw [logSeriesCoeffFrom]

lemma logSeriesCoeffFrom_succ {K : Type*} [Field K] (a : ℕ → K) (k : ℕ) :
    logSeriesCoeffFrom a (k + 1) =
      a (k + 1) -
        ((k + 1 : ℕ) : K)⁻¹ *
          ∑ j ∈ Finset.Icc 1 k, (j : K) * logSeriesCoeffFrom a j * a (k + 1 - j) := by
  conv_lhs => rw [logSeriesCoeffFrom]
  congr 2
  exact Finset.sum_attach (Finset.Icc 1 k)
    fun j ↦ (j : K) * logSeriesCoeffFrom a j * a (k + 1 - j)

end BarvinokCore

section LogSeriesAndBarvinok

lemma logSeriesCoeffFrom_congr {K : Type*} [Field K] {a b : ℕ → K} {k : ℕ}
    (h : ∀ j ≤ k, a j = b j) : logSeriesCoeffFrom a k = logSeriesCoeffFrom b k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [logSeriesCoeffFrom_zero]
    | succ n =>
      rw [logSeriesCoeffFrom_succ, logSeriesCoeffFrom_succ, h (n + 1) le_rfl]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Icc.mp hj
      rw [ih j (by omega) (fun i hi ↦ h i (by omega)), h (n + 1 - j) (by omega)]

lemma logSeriesCoeffFrom_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (a : ℕ → K) (k : ℕ) :
    φ (logSeriesCoeffFrom a k) = logSeriesCoeffFrom (fun j ↦ φ (a j)) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [logSeriesCoeffFrom_zero]
    | succ n =>
      rw [logSeriesCoeffFrom_succ, logSeriesCoeffFrom_succ, map_sub, map_mul, map_inv₀,
        map_natCast, map_sum]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Icc.mp hj
      rw [map_mul, map_mul, map_natCast, ih j (by omega)]

private lemma logSeriesCoeff_unique {K : Type*} [Field K] [CharZero K] {P : K[X]}
    (hP0 : P.coeff 0 = 1) {f : ℕ → K} {m : ℕ}
    (hrec : ∀ k, 1 ≤ k → k ≤ m →
      (k : K) * P.coeff k = ∑ j ∈ Finset.Icc 1 k, (j : K) * f j * P.coeff (k - j)) :
    ∀ k, 1 ≤ k → k ≤ m → logSeriesCoeff P k = f k := by
  intro k hk1 hkm
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hn_ne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hrec_n := hrec (n + 1) (by omega) hkm
    rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, hP0, mul_one] at hrec_n
    have hsum_eq : ∑ j ∈ Finset.Icc 1 n, (j : K) * f j * P.coeff (n + 1 - j) =
        ∑ j ∈ Finset.Icc 1 n, (j : K) * logSeriesCoeff P j * P.coeff (n + 1 - j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj' := Finset.mem_Icc.mp hj; rw [ih j (by omega) hj'.1 (by omega)]
    rw [hsum_eq] at hrec_n
    rw [logSeriesCoeff, logSeriesCoeffFrom_succ]
    apply mul_left_cancel₀ hn_ne
    change ((n + 1 : ℕ) : K) * (P.coeff (n + 1) - ((n + 1 : ℕ) : K)⁻¹ *
      ∑ j ∈ Finset.Icc 1 n, (j : K) * logSeriesCoeff P j * P.coeff (n + 1 - j)) =
      ((n + 1 : ℕ) : K) * f (n + 1)
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, hrec_n]; ring

private lemma logSeriesCoeff_rec {K : Type*} [Field K] [CharZero K] {P : K[X]}
    (hP0 : P.coeff 0 = 1) {k : ℕ} (hk : 1 ≤ k) :
    (k : K) * P.coeff k =
      ∑ j ∈ Finset.Icc 1 k, (j : K) * logSeriesCoeff P j * P.coeff (k - j) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn_ne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, hP0, mul_one]
  have hdef : logSeriesCoeff P (n + 1) = P.coeff (n + 1) - ((n + 1 : ℕ) : K)⁻¹ *
      ∑ j ∈ Finset.Icc 1 n, (j : K) * logSeriesCoeff P j * P.coeff (n + 1 - j) :=
    logSeriesCoeffFrom_succ _ n
  rw [hdef, mul_sub, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]; ring

/-- Degree-`m` truncated logarithmic Taylor polynomial `∑_{k=1}^m ℓ_k(P) X^k`. -/
@[expose] noncomputable def logSeriesPoly {K : Type*} [Field K] (P : K[X]) (m : ℕ) : K[X] :=
  ∑ j ∈ Finset.Icc 1 m, Polynomial.C (logSeriesCoeff P j) * Polynomial.X ^ j

private lemma coeff_logSeriesPoly {K : Type*} [Field K] (P : K[X]) (m k : ℕ) :
    (logSeriesPoly P m).coeff k = if 1 ≤ k ∧ k ≤ m then logSeriesCoeff P k else 0 := by
  rw [logSeriesPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp

private lemma X_pow_dvd_mul_deriv_logSeriesPoly_sub {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (hP0 : P.coeff 0 = 1) (m : ℕ) :
    Polynomial.X ^ m ∣ P * (logSeriesPoly P m).derivative - P.derivative := by
  rw [Polynomial.X_pow_dvd_iff]; intro k hk
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_derivative]
  have hderiv : ∀ r, (logSeriesPoly P m).derivative.coeff r =
      if r < m then ((r + 1 : ℕ) : K) * logSeriesCoeff P (r + 1) else 0 := fun r ↦ by
    rw [Polynomial.coeff_derivative, coeff_logSeriesPoly]
    by_cases hr : r < m
    · have : 1 ≤ r + 1 ∧ r + 1 ≤ m := ⟨by omega, by omega⟩
      simp [hr, this, mul_comm]
    · have : ¬(1 ≤ r + 1 ∧ r + 1 ≤ m) := by omega
      simp [hr]
  have hsum : ∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * (logSeriesPoly P m).derivative.coeff x.2 =
      ∑ j ∈ Finset.Icc 1 (k + 1), (j : K) * logSeriesCoeff P j * P.coeff (k + 1 - j) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      P.coeff a * (logSeriesPoly P m).derivative.coeff b)]
    refine Finset.sum_bij (fun a _ ↦ k + 1 - a)
      (fun a ha ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp ha; omega,
        by have := Finset.mem_range.mp ha; omega⟩)
      (fun a₁ ha₁ a₂ ha₂ h ↦ by
        have := Finset.mem_range.mp ha₁; have := Finset.mem_range.mp ha₂; omega)
      (fun j hj ↦ ⟨k + 1 - j, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun a ha ↦ by
        have ha' : a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
        have hlt : k - a < m := by omega
        rw [hderiv (k - a)]; simp only [hlt, ↓reduceIte]
        rw [show k - a + 1 = k + 1 - a by omega, show k + 1 - (k + 1 - a) = a by omega]; ring)
  rw [hsum, ← logSeriesCoeff_rec hP0 (Nat.succ_pos k)]
  push_cast; ring

private lemma logSeriesCoeff_eq_of_X_pow_dvd {K : Type*} [Field K] [CharZero K]
    {P L : K[X]} (hP0 : P.coeff 0 = 1) {m : ℕ}
    (hdvd : Polynomial.X ^ m ∣ P * L.derivative - P.derivative) :
    ∀ k, 1 ≤ k → k ≤ m → logSeriesCoeff P k = L.coeff k := by
  refine logSeriesCoeff_unique hP0 fun k hk1 hkm ↦ ?_
  have h0 := Polynomial.X_pow_dvd_iff.mp hdvd (k - 1) (by omega)
  rw [Polynomial.coeff_sub, sub_eq_zero, Polynomial.coeff_mul, Polynomial.coeff_derivative,
    Nat.sub_add_cancel hk1, mul_comm] at h0
  have hk_cast : (((k - 1 : ℕ) : K) + 1) = (k : K) := by
    exact_mod_cast Nat.sub_add_cancel hk1
  rw [hk_cast] at h0
  rw [← h0, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
    P.coeff a * L.derivative.coeff b)]
  refine Finset.sum_bij (fun a _ ↦ k - a)
    (fun a ha ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp ha; omega,
      by have := Finset.mem_range.mp ha; omega⟩)
    (fun a₁ ha₁ a₂ ha₂ h ↦ by
      have := Finset.mem_range.mp ha₁; have := Finset.mem_range.mp ha₂; omega)
    (fun j hj ↦ ⟨k - j, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
      by have := Finset.mem_Icc.mp hj; omega⟩)
    (fun a ha ↦ by
      have ha' : a ≤ k - 1 := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      rw [Polynomial.coeff_derivative, show k - 1 - a + 1 = k - a by omega,
        show k - (k - a) = a by omega]
      have hcast : ((k - 1 - a : ℕ) : K) + 1 = ((k - a : ℕ) : K) := by
        exact_mod_cast (show k - 1 - a + 1 = k - a by omega)
      rw [hcast]; ring)

lemma logSeriesCoeff_mul {K : Type*} [Field K] [CharZero K] {P Q : K[X]}
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1) (k : ℕ) :
    logSeriesCoeff (P * Q) k = logSeriesCoeff P k + logSeriesCoeff Q k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [logSeriesCoeff, logSeriesCoeffFrom_zero]
  · have hk1 : 1 ≤ k := hk
    have hPQ0 : (P * Q).coeff 0 = 1 := by simp [Polynomial.mul_coeff_zero, hP0, hQ0]
    have hdvd : Polynomial.X ^ k ∣
        (P * Q) * (logSeriesPoly P k + logSeriesPoly Q k).derivative - (P * Q).derivative := by
      have hid : (P * Q) * (logSeriesPoly P k + logSeriesPoly Q k).derivative -
          (P * Q).derivative =
          Q * (P * (logSeriesPoly P k).derivative - P.derivative) +
          P * (Q * (logSeriesPoly Q k).derivative - Q.derivative) := by
        rw [Polynomial.derivative_add, Polynomial.derivative_mul]; ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right (X_pow_dvd_mul_deriv_logSeriesPoly_sub hP0 k) Q)
        (dvd_mul_of_dvd_right (X_pow_dvd_mul_deriv_logSeriesPoly_sub hQ0 k) P)
    rw [logSeriesCoeff_eq_of_X_pow_dvd hPQ0 hdvd k hk1 le_rfl, Polynomial.coeff_add,
      coeff_logSeriesPoly, coeff_logSeriesPoly]
    simp [hk1]

lemma logSeriesCoeff_comp {K : Type*} [Field K] [CharZero K] {P ψ : K[X]}
    (hP0 : P.coeff 0 = 1) (hψ0 : ψ.coeff 0 = 0) {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    logSeriesCoeff (P.comp ψ) k = ((logSeriesPoly P m).comp ψ).coeff k := by
  have hcomp0 : (P.comp ψ).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      ← Polynomial.coeff_zero_eq_eval_zero, hψ0, ← Polynomial.coeff_zero_eq_eval_zero, hP0]
  obtain ⟨R, hR⟩ := X_pow_dvd_mul_deriv_logSeriesPoly_sub hP0 m
  have hXdvd : Polynomial.X ∣ ψ := Polynomial.X_dvd_iff.mpr hψ0
  have hdvd : Polynomial.X ^ m ∣
      (P.comp ψ) * ((logSeriesPoly P m).comp ψ).derivative - (P.comp ψ).derivative := by
    have hcomp_eq : (P.comp ψ) * ((logSeriesPoly P m).derivative.comp ψ) - P.derivative.comp ψ =
        ψ ^ m * R.comp ψ := by
      have := congrArg (fun q : K[X] ↦ q.comp ψ) hR
      simpa [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp] using this
    have hid : (P.comp ψ) * ((logSeriesPoly P m).comp ψ).derivative - (P.comp ψ).derivative =
        ψ ^ m * (R.comp ψ * ψ.derivative) := by
      rw [Polynomial.derivative_comp, Polynomial.derivative_comp]
      linear_combination ψ.derivative * hcomp_eq
    rw [hid]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXdvd m) _
  exact logSeriesCoeff_eq_of_X_pow_dvd hcomp0 hdvd k hk1 hkm

lemma logSeriesCoeff_eq_mercator {K : Type*} [Field K] [CharZero K] {P : K[X]}
    (hP0 : P.coeff 0 = 1) {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    logSeriesCoeff P k =
      (∑ r ∈ Finset.Icc 1 m,
        Polynomial.C ((-1 : K) ^ (r - 1) / (r : K)) * (P - 1) ^ r).coeff k := by
  set Q := P - 1
  have hQ0 : Q.coeff 0 = 0 := by simp [Q, hP0]
  have hP_eq : P = 1 + Q := by simp [Q]
  have hPderiv : P.derivative = Q.derivative := by rw [hP_eq]; simp
  set L : K[X] := ∑ r ∈ Finset.Icc 1 m, Polynomial.C ((-1 : K) ^ (r - 1) / (r : K)) * Q ^ r
  have hLderiv : L.derivative = Q.derivative * ∑ j ∈ Finset.range m, (-Q) ^ j := by
    rw [Polynomial.derivative_sum]
    have hterm : ∀ r ∈ Finset.Icc 1 m,
        (Polynomial.C ((-1 : K) ^ (r - 1) / (r : K)) * Q ^ r).derivative =
          Q.derivative * (-Q) ^ (r - 1) := fun r hr ↦ by
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr_ne : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
      have hneg : (-Q) ^ (r - 1) = Polynomial.C ((-1 : K) ^ (r - 1)) * Q ^ (r - 1) := by
        rw [neg_eq_neg_one_mul, mul_pow]; simp
      have hc : Polynomial.C ((-1 : K) ^ (r - 1) / (r : K)) * Polynomial.C (r : K) =
          Polynomial.C ((-1 : K) ^ (r - 1)) := by rw [← map_mul, div_mul_cancel₀ _ hr_ne]
      rw [hneg]; linear_combination (Q ^ (r - 1) * Q.derivative) * hc
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun r _ ↦ r - 1)
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩,
        by simp⟩) (fun _ _ ↦ rfl)
  have hdvd : Polynomial.X ^ m ∣ P * L.derivative - P.derivative := by
    have hgeom : (1 + Q) * ∑ j ∈ Finset.range m, (-Q) ^ j = 1 - (-Q) ^ m := by
      simpa [sub_neg_eq_add, mul_comm] using geom_sum_mul_neg (-Q) m
    have hid : P * L.derivative - P.derivative = -((-Q) ^ m * Q.derivative) := by
      rw [hLderiv, hPderiv, hP_eq]; linear_combination Q.derivative * hgeom
    rw [hid]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left
      (pow_dvd_pow_of_dvd (dvd_neg.mpr (Polynomial.X_dvd_iff.mpr hQ0)) m) _)
  exact logSeriesCoeff_eq_of_X_pow_dvd hP0 hdvd k hk1 hkm

lemma logSeriesCoeff_eq_iteratedDeriv {P : ℂ[X]} (hP0 : P.coeff 0 = 1)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hfg : Set.EqOn (Complex.exp ∘ f) P.eval U)
    {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k f 0 / (k.factorial : ℂ) = logSeriesCoeff P k := by
  symm
  refine logSeriesCoeff_unique hP0 (f := fun r ↦ iteratedDeriv r f 0 / (r.factorial : ℂ))
    (m := k) (fun r hr1 _ ↦ ?_) k hk le_rfl
  have hrec := Complex.iteratedDeriv_eq_sum_binomial_mul_iteratedDeriv_log hU h0 hf hfg hr1
  have hfac_r : ((r - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdiv := congrArg (· / ((r - 1).factorial : ℂ)) hrec
  have hlhs : iteratedDeriv r (fun z ↦ P.eval z) 0 / ((r - 1).factorial : ℂ) =
      (r : ℂ) * P.coeff r := by
    rw [Polynomial.iteratedDeriv_eval_zero]
    have hrf : (r.factorial : ℂ) = (r : ℂ) * ((r - 1).factorial : ℂ) := by
      exact_mod_cast (Nat.mul_factorial_pred (show r ≠ 0 by omega)).symm
    rw [hrf]; field_simp [hfac_r]
  rw [hlhs, Finset.sum_div] at hdiv; rw [hdiv]
  refine Finset.sum_bij (fun j _ ↦ r - j)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega,
      by have := Finset.mem_range.mp hj; omega⟩)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
    (fun i hi ↦ ⟨r - i, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
      by have := Finset.mem_Icc.mp hi; omega⟩)
    (fun j hj ↦ by
      have hjr : j < r := Finset.mem_range.mp hj
      have hchoose : (((r - 1).choose j : ℕ) : ℂ) * (j.factorial : ℂ) *
          ((r - 1 - j).factorial : ℂ) = ((r - 1).factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show j ≤ r - 1 by omega)
      have hfac_rj : ((r - j).factorial : ℂ) =
          ((r - j : ℕ) : ℂ) * ((r - 1 - j).factorial : ℂ) := by
        have := (Nat.mul_factorial_pred (show r - j ≠ 0 by omega)).symm
        rw [show r - j - 1 = r - 1 - j by omega] at this; exact_mod_cast this
      have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hrf2 : ((r - 1 - j).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hrj_ne : ((r - j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hch_ne : (((r - 1).choose j : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      rw [Polynomial.iteratedDeriv_eval_zero, show r - (r - j) = j by omega, hfac_rj, ← hchoose]
      field_simp [hjf, hrf2, hrj_ne, hch_ne])

/-- Step-counted truncated polynomial multiplication modulo `X^(m + 1)`. -/
@[expose] def truncPolyMul {K : Type*} [CommSemiring K] (m : ℕ) (a b : ℕ → K) : Costed (ℕ → K) :=
  ⟨fun k ↦ if k ≤ m then ∑ j ∈ Finset.range (k + 1), a j * b (k - j) else 0,
   (m + 1) * (m + 1)⟩

/-- Recursive accumulator for `truncSeriesComp`, accumulating
`∑_{j=m-r+1}^m ℓ_j ψ^j mod X^(m + 1)`. -/
@[expose] def truncSeriesCompGo {K : Type*} [CommSemiring K] (m : ℕ) (ℓ ψ : ℕ → K) :
    ℕ → (ℕ → K) → (ℕ → K) → Costed (ℕ → K)
  | 0, _, acc => Costed.pure acc
  | j + 1, curPow, acc =>
      let step1 := truncPolyMul m curPow ψ
      let nextAcc : ℕ → K := fun k ↦ acc k + ℓ (m - j) * step1.val k
      (truncSeriesCompGo m ℓ ψ j step1.val nextAcc).charge (step1.steps + (m + 1))

/-- Step-counted truncated series composition `(∑_{j=1}^m ℓ_j ψ^j) mod X^(m + 1)`. -/
@[expose] def truncSeriesComp {K : Type*} [CommSemiring K] (m : ℕ) (ℓ ψ : ℕ → K) : Costed (ℕ → K) :=
  truncSeriesCompGo m ℓ ψ m (fun k ↦ if k = 0 then 1 else 0) (fun _ ↦ 0)

/-- Exact truncated series inverse `a⁻¹ mod X^(m + 1)` for `a 0 = 1`. -/
@[expose] def truncSeriesInvAux {K : Type*} [CommRing K] (a : ℕ → K) : ℕ → K
  | 0 => 1
  | k + 1 =>
      -∑ j ∈ (Finset.Icc 1 (k + 1)).attach, a j.1 * truncSeriesInvAux a (k + 1 - j.1)
termination_by k => k
decreasing_by
  have hj := (Finset.mem_Icc.mp j.2).1
  omega

/-- Step-counted truncated series inverse modulo `X^(m + 1)` in `(m + 1)^2` steps. -/
@[expose] def truncSeriesInv {K : Type*} [CommRing K] (m : ℕ) (a : ℕ → K) : Costed (ℕ → K) :=
  ⟨fun k ↦ if k ≤ m then truncSeriesInvAux a k else 0, (m + 1) * (m + 1)⟩

private lemma truncPolyMul_val_eq {K : Type*} [CommSemiring K] (m : ℕ) (P Q : K[X]) {k : ℕ}
    (hk : k ≤ m) :
    (truncPolyMul m (fun j ↦ P.coeff j) (fun j ↦ Q.coeff j)).val k = (P * Q).coeff k := by
  simp only [truncPolyMul, hk, ↓reduceIte, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ P.coeff a * Q.coeff b)]

lemma truncSeriesComp_spec {K : Type*} [CommRing K] (m : ℕ) (ℓ : ℕ → K) (ψ : K[X]) :
    (∀ k ≤ m, (truncSeriesComp m ℓ (fun j ↦ ψ.coeff j)).val k =
      (∑ j ∈ Finset.Icc 1 m, Polynomial.C (ℓ j) * ψ ^ j).coeff k) ∧
    (truncSeriesComp m ℓ (fun j ↦ ψ.coeff j)).steps ≤ 2 * (m + 1) ^ 3 := by
  have hgo : ∀ (r : ℕ) (_hr : r ≤ m) (curPow acc : ℕ → K),
      (∀ k ≤ m, curPow k = (ψ ^ (m - r)).coeff k) →
      (∀ k ≤ m, (truncSeriesCompGo m ℓ (fun j ↦ ψ.coeff j) r curPow acc).val k =
        acc k + ∑ j ∈ Finset.Icc (m - r + 1) m, ℓ j * (ψ ^ j).coeff k) ∧
      (truncSeriesCompGo m ℓ (fun j ↦ ψ.coeff j) r curPow acc).steps =
        r * ((m + 1) * (m + 1) + (m + 1)) := by
    intro r
    induction r with
    | zero =>
      intro _ curPow acc _
      refine ⟨fun k _ ↦ by simp [truncSeriesCompGo, Costed.pure],
        by simp [truncSeriesCompGo, Costed.pure]⟩
    | succ r ih =>
      intro hr curPow acc hcur
      have hnext : ∀ k ≤ m,
          (truncPolyMul m curPow (fun j ↦ ψ.coeff j)).val k = (ψ ^ (m - r)).coeff k := by
        intro k hk
        rw [show ψ ^ (m - r) = ψ ^ (m - (r + 1)) * ψ by
          rw [← pow_succ, show m - (r + 1) + 1 = m - r by omega], ← truncPolyMul_val_eq m _ _ hk]
        simp only [truncPolyMul, hk, ↓reduceIte]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [hcur j (by have := Finset.mem_range.mp hj; omega)]
      have hih := ih (by omega) _ (fun k ↦ acc k + ℓ (m - r) *
        (truncPolyMul m curPow (fun j ↦ ψ.coeff j)).val k) hnext
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · simp only [truncSeriesCompGo, Costed.charge]
        rw [hih.1 k hk, hnext k hk]
        have hsplit : Finset.Icc (m - (r + 1) + 1) m =
            insert (m - r) (Finset.Icc (m - r + 1) m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), add_assoc]
      · simp only [truncSeriesCompGo, Costed.charge]
        rw [hih.2]; simp only [truncPolyMul]; ring
  have h0 := hgo m le_rfl (fun k ↦ if k = 0 then 1 else 0) (fun _ ↦ 0) (fun k _ ↦ by
    simp [Polynomial.coeff_one])
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [truncSeriesComp, h0.1 k hk, zero_add, Nat.sub_self, zero_add, Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.coeff_C_mul]
  · rw [truncSeriesComp, h0.2]; nlinarith

/-- Step-counted rational exponential approximation `(∑_{j=0}^t (x / 2^r)^j / j!)^(2^r)` using
`r` repeated squarings and degree-`t` Taylor evaluation. -/
@[expose] def barvinokExpApprox {K : Type*} [Field K] (r t : ℕ) (x : K) : Costed K :=
  let y : K := x / ((2 : K) ^ r)
  let s : K := ∑ j ∈ Finset.range (t + 1), y ^ j / (j.factorial : K)
  ⟨s ^ (2 ^ r), r + 2 * t + 3⟩

/-- Explicit truncation degree `m(N, z₀, η, ε)` for Lemma 5.8 (`lem:barvinok-interpolation`). -/
@[expose] noncomputable def barvinokDeg (N : ℕ) (z₀ η ε : ℝ) : ℕ :=
  if 0 < z₀ ∧ 0 < η ∧ 0 < ε ∧ 1 ≤ N then
    let δ := η / z₀
    let S := Complex.intervalConformalScale δ
    let D := Complex.intervalConformalDeg δ
    let B : ℝ := max (4 * (S : ℝ) * (D : ℝ)) (4 * (1 + 1 / δ))
    Nat.ceil ((S : ℝ) * Real.log (B * ((N + 1 : ℕ) : ℝ) / ε)) + 2
  else 0

/-- Purely algebraic/rational Barvinok evaluator computing `Ẑ` from `P(0)` and the degree-`m`
Taylor coefficients `ℓ` of `log P` at `0` in `≤ 15 * (m + 1)^3` arithmetic steps. -/
@[expose] noncomputable def barvinokTaylorEval {K : Type*} [Field K] [Algebra ℚ K]
    (P0 z₀ : K) (δ : ℝ) (m : ℕ) (ℓ : ℕ → K) : Costed K :=
  if m = 0 then ⟨P0, 1⟩
  else
    let φ := Complex.intervalConformalPoly δ
    let w₀ := Complex.intervalConformalTarget δ
    let ψ := φ.comp (Polynomial.C w₀ * Polynomial.X)
    let comp := truncSeriesComp m (fun j ↦ z₀ ^ j * ℓ j) (fun k ↦ algebraMap ℚ K (ψ.coeff k))
    let hatL : K := ∑ k ∈ Finset.Icc 1 m, comp.val k
    let expC := barvinokExpApprox m (2 * m + 4) hatL
    ⟨P0 * expC.val, comp.steps + expC.steps + 3 * m + 2⟩

private lemma barvinokExpApprox_rel_bounds {x ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {r t : ℕ} (hr : 2 * |x| ≤ (2 : ℝ) ^ r)
    (ht : (16 : ℝ) * (2 : ℝ) ^ r / ε ≤ (2 : ℝ) ^ t) :
    (1 - ε / 8) * Real.exp x ≤ (barvinokExpApprox r t x).val ∧
      (barvinokExpApprox r t x).val ≤ (1 + ε / 4) * Real.exp x := by
  set y : ℝ := x / (2 : ℝ) ^ r
  set s : ℝ := ∑ j ∈ Finset.range (t + 1), y ^ j / (j.factorial : ℝ)
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hy : |y| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h2r_pos, div_le_iff₀ h2r_pos]; linarith
  have hbound := Real.exp_bound (show |y| ≤ 1 by linarith) (Nat.succ_pos t)
  have hfac_ratio : (((t + 1).succ : ℕ) : ℝ) / (((t + 1).factorial : ℕ) * ((t + 1 : ℕ) : ℝ)) ≤
      2 := by
    have h1 : (1 : ℝ) ≤ ((t + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (t + 1)
    rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith
  have hrem : |Real.exp y - s| ≤ ((2 : ℝ) ^ t)⁻¹ := by
    have hpow : |y| ^ (t + 1) ≤ (1 / 2 : ℝ) ^ (t + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) hy (t + 1)
    calc
      |Real.exp y - s| ≤ |y| ^ (t + 1) *
          ((((t + 1).succ : ℕ) : ℝ) / (((t + 1).factorial : ℕ) * ((t + 1 : ℕ) : ℝ))) := hbound
      _ ≤ (1 / 2 : ℝ) ^ (t + 1) * 2 := by gcongr
      _ = ((2 : ℝ) ^ t)⁻¹ := by rw [pow_succ, one_div, inv_pow]; field_simp
  have hexp_y_ge : (1 / 2 : ℝ) ≤ Real.exp y :=
    (show (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]).trans
      (Real.exp_le_exp.mpr (abs_le.mp hy).1)
  set γ : ℝ := 2 * ((2 : ℝ) ^ t)⁻¹
  have hγ_le : γ ≤ ε / (8 * (2 : ℝ) ^ r) := by
    dsimp only [γ]; rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have := (div_le_iff₀ hε0).mp ht; nlinarith
  have hγ_2r : (2 : ℝ) ^ r * γ ≤ ε / 8 :=
    (mul_le_mul_of_nonneg_left hγ_le h2r_pos.le).trans_eq (by field_simp)
  have h2t_le : ((2 : ℝ) ^ t)⁻¹ ≤ γ * Real.exp y := by
    have hmul := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * Real.exp y by linarith)
      (show (0 : ℝ) ≤ ((2 : ℝ) ^ t)⁻¹ by positivity)
    dsimp only [γ]; linarith
  have hs_lo : (1 - γ) * Real.exp y ≤ s := by linarith [(abs_sub_le_iff.mp hrem).1]
  have hs_hi : s ≤ (1 + γ) * Real.exp y := by linarith [(abs_sub_le_iff.mp hrem).2]
  have hexp_pow : (Real.exp y) ^ (2 ^ r) = Real.exp x := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp only [y]; push_cast; field_simp
  have h1m_nn : 0 ≤ 1 - γ := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    have : 0 ≤ γ := by positivity
    nlinarith
  change (1 - ε / 8) * Real.exp x ≤ s ^ (2 ^ r) ∧ s ^ (2 ^ r) ≤ (1 + ε / 4) * Real.exp x
  constructor
  · have hbern : 1 - ((2 ^ r : ℕ) : ℝ) * γ ≤ (1 - γ) ^ (2 ^ r) := by
      simpa [sub_eq_add_neg, mul_comm] using
        one_add_mul_le_pow (show (-2 : ℝ) ≤ -γ by linarith) (2 ^ r)
    have hpow_lo := pow_le_pow_left₀ (mul_nonneg h1m_nn (Real.exp_pos _).le) hs_lo (2 ^ r)
    rw [mul_pow, hexp_pow] at hpow_lo; push_cast at hbern
    nlinarith [Real.exp_pos x]
  · have hpow_hi := pow_le_pow_left₀
      (le_trans (mul_nonneg h1m_nn (Real.exp_pos _).le) hs_lo) hs_hi (2 ^ r)
    rw [mul_pow, hexp_pow] at hpow_hi
    have h1p_exp : (1 + γ) ^ (2 ^ r) ≤ Real.exp (ε / 8) :=
      (pow_le_pow_left₀ (by positivity)
        (show 1 + γ ≤ Real.exp γ by linarith [Real.add_one_le_exp γ]) (2 ^ r)).trans
        (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; exact hγ_2r))
    have hexp_lin : Real.exp (ε / 8) ≤ 1 + ε / 4 := by
      have h1 : 1 - ε / 8 ≤ (Real.exp (ε / 8))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(ε / 8))]
      have hinv : Real.exp (ε / 8) ≤ (1 - ε / 8)⁻¹ := by
        rw [← inv_inv (Real.exp (ε / 8))]; exact inv_anti₀ (by linarith) h1
      exact hinv.trans ((inv_le_iff_one_le_mul₀' (by linarith)).mpr (by nlinarith))
    have h1p_le : (1 + γ) ^ (2 ^ r) ≤ 1 + ε / 4 := h1p_exp.trans hexp_lin
    nlinarith [Real.exp_pos x]

private lemma rescale_poly_props {N : ℕ} {z₀ η : ℝ} (hz₀ : 0 < z₀)
    {P : ℝ[X]} (hdeg : P.natDegree ≤ N) (hP0 : 0 < P.eval 0)
    (hPnz : ∀ z ∈ complexNbhd (realIccC 0 z₀) η, (P.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    let p : ℝ[X] := Polynomial.C (P.eval 0)⁻¹ * P.comp (Polynomial.C z₀ * Polynomial.X)
    p.natDegree ≤ N ∧ p.eval 0 = 1 ∧
      (∀ w ∈ Complex.unitIntervalNbhd (η / z₀), (p.map (algebraMap ℝ ℂ)).eval w ≠ 0) := by
  intro p
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_),
    by simp [p, inv_mul_cancel₀ hP0.ne'], fun w hw ↦ ?_⟩
  · have hlin : (Polynomial.C z₀ * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by simp)
    simpa using Nat.mul_le_mul hdeg hlin
  · rw [Complex.mem_unitIntervalNbhd_iff, Complex.infDist_unitInterval_eq] at hw
    set t₀ : ℝ := min (max w.re 0) 1
    have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
    have hz_mem : (z₀ : ℂ) * w ∈ complexNbhd (realIccC 0 z₀) η := by
      change Metric.infDist ((z₀ : ℂ) * w) (realIccC 0 z₀) < η
      refine (Metric.infDist_le_dist_of_mem (⟨z₀ * t₀,
        ⟨mul_nonneg hz₀.le ht₀.1, by nlinarith [ht₀.2]⟩, rfl⟩ :
        ((z₀ * t₀ : ℝ) : ℂ) ∈ realIccC 0 z₀)).trans_lt ?_
      rw [Complex.dist_eq] at hw ⊢
      rw [show (z₀ : ℂ) * w - ((z₀ * t₀ : ℝ) : ℂ) = (z₀ : ℂ) * (w - (t₀ : ℂ)) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz₀]
      exact (lt_div_iff₀' hz₀).mp hw
    have hev : (p.map (algebraMap ℝ ℂ)).eval w =
        (((P.eval 0)⁻¹ : ℝ) : ℂ) * (P.map (algebraMap ℝ ℂ)).eval ((z₀ : ℂ) * w) := by
      simp [p, Polynomial.map_mul, Polynomial.map_comp, Polynomial.eval_mul, Polynomial.eval_comp]
    rw [hev]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hP0.ne')) (hPnz _ hz_mem)

private lemma norm_multiset_prod_eq (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_prod_le_pow {s : Multiset ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ B) : s.prod ≤ B ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have ha := hs a (Multiset.mem_cons_self a s)
    exact mul_le_mul ha.2 (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))
      (Multiset.prod_nonneg fun x hx ↦ (hs x (Multiset.mem_cons_of_mem hx)).1) hB

private lemma pow_le_multiset_prod {s : Multiset ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ x ∈ s, b ≤ x) : b ^ s.card ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)) (pow_nonneg hb _)
      (hb.trans (hs a (Multiset.mem_cons_self a s)))

private lemma abs_log_eval_one_le {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {p : ℝ[X]}
    (hdeg : p.natDegree ≤ N) (hp0 : p.eval 0 = 1) (hp1_pos : 0 < p.eval 1)
    (hpnz : ∀ w ∈ Complex.unitIntervalNbhd δ, (p.map (algebraMap ℝ ℂ)).eval w ≠ 0) :
    |Real.log (p.eval 1)| ≤ (N : ℝ) * Real.log (1 + 1 / δ) := by
  set pC := p.map (algebraMap ℝ ℂ)
  have hpC0 : pC.eval 0 = 1 := by
    simpa [pC, hp0] using Polynomial.eval_map_apply (p := p) (algebraMap ℝ ℂ) 0
  have hpC_ne : pC ≠ 0 := fun h ↦ by rw [h, Polynomial.eval_zero] at hpC0; norm_num at hpC0
  have hev (z : ℂ) : pC.eval z = pC.leadingCoeff * (pC.roots.map fun a ↦ z - a).prod := by
    conv_lhs => rw [(IsAlgClosed.splits pC).eq_prod_roots]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map]
  have hroots_nz : ∀ a ∈ pC.roots, δ ≤ ‖a‖ ∧ δ ≤ ‖1 - a‖ := fun a ha ↦ by
    have hnot : a ∉ Complex.unitIntervalNbhd δ :=
      fun hmem ↦ hpnz a hmem ((Polynomial.mem_roots hpC_ne).mp ha)
    rw [Complex.mem_unitIntervalNbhd_iff, not_lt] at hnot
    exact ⟨hnot.trans (by simpa [Complex.dist_eq] using
        Metric.infDist_le_dist_of_mem Complex.zero_mem_unitInterval),
      hnot.trans (by simpa [Complex.dist_eq, norm_sub_rev] using
        Metric.infDist_le_dist_of_mem Complex.one_mem_unitInterval)⟩
  have hfac : pC.eval 1 = (pC.roots.map fun a ↦ 1 - 1 / a).prod := by
    have h0 := hev 0; rw [hpC0] at h0
    have hcongr : pC.roots.map (fun a ↦ (1 : ℂ) - a) =
        pC.roots.map (fun a ↦ ((0 : ℂ) - a) * (1 - 1 / a)) :=
      Multiset.map_congr rfl fun a ha ↦ by
        have ha0 : a ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hroots_nz a ha).1)
        field_simp [ha0]; ring
    rw [hev 1, hcongr, Multiset.prod_map_mul, ← mul_assoc, ← h0, one_mul]
  have hnorm_p1 : ‖pC.eval 1‖ = p.eval 1 := by
    have hcast : pC.eval 1 = ((p.eval 1 : ℝ) : ℂ) := by
      simpa [pC] using Polynomial.eval_map_apply (p := p) (algebraMap ℝ ℂ) 1
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp1_pos]
  have hroot_bd : ∀ a ∈ pC.roots, (1 + 1 / δ)⁻¹ ≤ ‖1 - 1 / a‖ ∧ ‖1 - 1 / a‖ ≤ 1 + 1 / δ := by
    intro a ha
    obtain ⟨ha0, ha1⟩ := hroots_nz a ha
    have ha_pos : 0 < ‖a‖ := hδ.trans_le ha0
    have hhi : ‖1 - 1 / a‖ ≤ 1 + 1 / δ :=
      (norm_sub_le _ _).trans (by simp only [norm_one, one_div, norm_inv]; gcongr)
    have hlo : (1 + 1 / δ)⁻¹ ≤ ‖1 - 1 / a‖ := by
      have heq : ‖1 - 1 / a‖ = ‖1 - a‖ / ‖a‖ := by
        have : (1 : ℂ) - 1 / a = -(1 - a) / a := by
          have := norm_pos_iff.mp ha_pos; field_simp; ring
        rw [this, norm_div, norm_neg]
      rw [heq, inv_le_iff_one_le_mul₀' (by positivity), mul_div_assoc', one_le_div ha_pos]
      have htri : ‖a‖ ≤ 1 + ‖1 - a‖ := by simpa using norm_sub_le (1 : ℂ) (1 - a)
      have h1 : 1 ≤ ‖1 - a‖ / δ := (one_le_div hδ).mpr ha1
      have h2 : (1 + 1 / δ) * ‖1 - a‖ = ‖1 - a‖ + ‖1 - a‖ / δ := by ring
      linarith
    exact ⟨hlo, hhi⟩
  have hcard_r : (pC.roots.card : ℝ) ≤ N := by
    exact_mod_cast (Polynomial.card_roots' pC).trans (Polynomial.natDegree_map_le.trans hdeg)
  have hprod_hi : p.eval 1 ≤ (1 + 1 / δ) ^ pC.roots.card := by
    rw [← hnorm_p1, hfac, norm_multiset_prod_eq, Multiset.map_map]
    have h := multiset_prod_le_pow (B := 1 + 1 / δ) (by positivity) fun x hx ↦ by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
      exact ⟨norm_nonneg _, (hroot_bd a ha).2⟩
    simpa using h
  have hprod_lo : ((1 + 1 / δ) ^ pC.roots.card)⁻¹ ≤ p.eval 1 := by
    rw [← hnorm_p1, hfac, norm_multiset_prod_eq, Multiset.map_map, ← inv_pow]
    have h := pow_le_multiset_prod (b := (1 + 1 / δ)⁻¹) (by positivity) fun x hx ↦ by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
      exact (hroot_bd a ha).1
    simpa using h
  have hlog_nn : 0 ≤ Real.log (1 + 1 / δ) :=
    Real.log_nonneg (by linarith [div_pos zero_lt_one hδ])
  rw [abs_le]
  exact ⟨by have := Real.log_le_log (by positivity) hprod_lo
            rw [Real.log_inv, Real.log_pow] at this; nlinarith,
         by have := Real.log_le_log hp1_pos hprod_hi
            rw [Real.log_pow] at this; nlinarith⟩

private lemma real_branch_eval_one_eq_log {gR : ℝ[X]} {β : ℝ} (hβ : 1 < β)
    (hg0 : gR.eval 0 = 1)
    (hg_nz : ∀ u : ℂ, ‖u‖ ≤ β → (gR.map (algebraMap ℝ ℂ)).eval u ≠ 0)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 β))
    (hf_exp : Set.EqOn (Complex.exp ∘ f) (gR.map (algebraMap ℝ ℂ)).eval (Metric.ball 0 β))
    (hf0 : f 0 = 0) :
    0 < gR.eval 1 ∧ f 1 = ((Real.log (gR.eval 1) : ℝ) : ℂ) := by
  have hcast : ∀ s : ℝ, (gR.map (algebraMap ℝ ℂ)).eval (s : ℂ) = ((gR.eval s : ℝ) : ℂ) :=
    fun s ↦ by simpa using Polynomial.eval_map_apply (p := gR) (algebraMap ℝ ℂ) s
  have hgR_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < gR.eval t := fun t ht ↦ by
    by_contra hle; push Not at hle
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 gR.continuous.continuousOn
      ⟨hle, by linarith⟩
    have hs_norm : ‖(s : ℂ)‖ ≤ β := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]; linarith [hs.2, ht.2]
    have hs0' : gR.eval s = 0 := hs0
    exact hg_nz (s : ℂ) hs_norm (by rw [hcast s, hs0', Complex.ofReal_zero])
  refine ⟨hgR_pos 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
  set u : ℝ → ℂ := fun t ↦ f (t : ℂ) - ((Real.log (gR.eval t) : ℝ) : ℂ)
  have hu_cont : ContinuousOn u (Set.Icc 0 1) :=
    (hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht.1]; linarith [ht.2]).sub
    (Complex.continuous_ofReal.continuousOn.comp
      (ContinuousOn.log gR.continuous.continuousOn fun t ht ↦ (hgR_pos t ht).ne')
      (Set.mapsTo_univ _ _))
  have hu0 : u 0 = 0 := by simp [u, hf0, hg0]
  have hu_exp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (u t) = 1 := fun t ht ↦ by
    have hball : (t : ℂ) ∈ Metric.ball 0 β := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht.1]; linarith [ht.2]
    have hft : Complex.exp (f (t : ℂ)) = (gR.map (algebraMap ℝ ℂ)).eval (t : ℂ) := hf_exp hball
    rw [Complex.exp_sub, hft, ← Complex.ofReal_exp, Real.exp_log (hgR_pos t ht), hcast t,
      div_self (Complex.ofReal_ne_zero.mpr (hgR_pos t ht).ne')]
  set h : ℝ → ℝ := fun t ↦ (u t).im / (2 * Real.pi)
  have hh_cont : ContinuousOn h (Set.Icc 0 1) :=
    (Complex.continuous_im.comp_continuousOn hu_cont).div_const _
  have hh0 : h 0 = 0 := by simp [h, hu0]
  have hh_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, h t = k := fun t ht ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hu_exp t ht)
    have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity [Real.pi_pos]
    exact ⟨k, by simp [h, hk, h2pi]⟩
  have hh1 : h 1 = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := hh_int 1 ⟨zero_le_one, le_rfl⟩
    have hk0 : k ≠ 0 := fun h0 ↦ hne (by simp [hk, h0])
    rcases Int.lt_or_lt_of_ne hk0 with hneg | hpos
    · have hk_le : h 1 ≤ -1 := by
        have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        linarith
      obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc' zero_le_one hh_cont
        (show (-1 / 2 : ℝ) ∈ Set.Icc (h 1) (h 0) by rw [hh0]; exact ⟨by linarith, by norm_num⟩)
      obtain ⟨ks, hks⟩ := hh_int s hs
      have : (2 : ℤ) * ks = -1 := by exact_mod_cast (show (2 : ℝ) * (ks : ℝ) = -1 by linarith)
      omega
    · have hk_ge : 1 ≤ h 1 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
        linarith
      obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc zero_le_one hh_cont
        (show (1 / 2 : ℝ) ∈ Set.Icc (h 0) (h 1) by rw [hh0]; exact ⟨by norm_num, by linarith⟩)
      obtain ⟨ks, hks⟩ := hh_int s hs
      have : (2 : ℤ) * ks = 1 := by exact_mod_cast (show (2 : ℝ) * (ks : ℝ) = 1 by linarith)
      omega
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hu_exp 1 ⟨zero_le_one, le_rfl⟩)
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity [Real.pi_pos]
  have hk_eq : k = 0 := by
    have him : (u 1).im = (k : ℝ) * (2 * Real.pi) := by rw [hk]; simp
    have h0im : (u 1).im = 0 := (div_eq_zero_iff.mp hh1).resolve_right h2pi
    exact_mod_cast (mul_eq_zero.mp (him.symm.trans h0im)).resolve_right h2pi
  have hu1 : u 1 = 0 := by rw [hk, hk_eq, Int.cast_zero, zero_mul]
  simpa [u] using sub_eq_zero.mp hu1

/-- Bridge to `PaperLib.Analysis.Complex.ZeroFreePoly.LogApprox`: rescaling `[0, z₀]` to `[0, 1]`
directly yields the `Complex.zeroFreeApproxDerivPoly` approximation and degree bound. -/
theorem barvinok_logApprox_bridge {N : ℕ} {z₀ η ε : ℝ} (hz₀ : 0 < z₀) (hη : 0 < η) (hε : 0 < ε)
    {P : ℝ[X]} (hdeg : P.natDegree ≤ N) (hP0 : 0 < P.eval 0)
    (hPnz : ∀ z ∈ complexNbhd (realIccC 0 z₀) η, (P.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    let δ := η / z₀
    let K := Complex.zeroFreeApproxDeg N δ ε
    let p : ℝ[X] := Polynomial.C (P.eval 0)⁻¹ * P.comp (Polynomial.C z₀ * Polynomial.X)
    0 < P.eval z₀ ∧
      |Real.log (P.eval z₀ / P.eval 0) - MvPolynomial.aeval
        (fun i : Fin K ↦ iteratedDeriv (i.1 + 1) (fun x ↦ p.eval x) 0)
        (Complex.zeroFreeApproxDerivPoly K δ)| ≤ ε := by
  intro δ K p
  obtain ⟨hp_deg, hp0, hp_nz⟩ := rescale_poly_props hz₀ hdeg hP0 hPnz
  have hmain := Complex.abs_log_sub_zeroFreeApproxDerivPoly_le (div_pos hη hz₀) hε hp_deg hp0 hp_nz
  have hp1 : p.eval 1 = P.eval z₀ / P.eval 0 := by simp [p, div_eq_inv_mul]
  rw [hp1] at hmain
  exact ⟨(div_pos_iff_of_pos_right hP0).mp hmain.1, hmain.2⟩

private lemma barvinok_combine_exp {P0 Pz0 ε hatL δ B : ℝ} {N m : ℕ}
    (hP0 : 0 < P0) (hPz0 : 0 < Pz0) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hB_ge4 : 4 ≤ B) (hB2 : 4 * (1 + 1 / δ) ≤ B)
    (h2m : B * ((N + 1 : ℕ) : ℝ) / ε ≤ (2 : ℝ) ^ m)
    (hlog_bd : |Real.log (Pz0 / P0)| ≤ (N : ℝ) * Real.log (1 + 1 / δ))
    (herr : |Real.log (Pz0 / P0) - hatL| ≤ ε / 4) :
    (1 - ε) * Pz0 ≤ P0 * (barvinokExpApprox m (2 * m + 4) hatL).val ∧
      P0 * (barvinokExpApprox m (2 * m + 4) hatL).val ≤ (1 + ε) * Pz0 := by
  have hr_pow : 2 * |hatL| ≤ (2 : ℝ) ^ m := by
    have hhat_abs : |hatL| ≤ (N : ℝ) * Real.log (1 + 1 / δ) + ε / 4 := by
      have := abs_sub_abs_le_abs_sub hatL (Real.log (Pz0 / P0))
      rw [abs_sub_comm] at this; linarith
    have hlog_lin : Real.log (1 + 1 / δ) ≤ 1 / δ := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / δ by positivity)]
    have hdiv_ge : B * ((N + 1 : ℕ) : ℝ) ≤ B * ((N + 1 : ℕ) : ℝ) / ε :=
      le_div_self (by positivity) hε0 hε1.le
    have hN_le : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hN1_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    nlinarith [div_pos zero_lt_one hδ]
  have ht_pow : (16 : ℝ) * (2 : ℝ) ^ m / ε ≤ (2 : ℝ) ^ (2 * m + 4) := by
    have h1e : 1 / ε ≤ (2 : ℝ) ^ m := by
      have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
      exact ((div_le_div_iff_of_pos_right hε0).mpr (by nlinarith)).trans h2m
    calc
      (16 : ℝ) * (2 : ℝ) ^ m / ε = 16 * (2 : ℝ) ^ m * (1 / ε) := by ring
      _ ≤ 16 * (2 : ℝ) ^ m * (2 : ℝ) ^ m := by gcongr
      _ = (2 : ℝ) ^ (2 * m + 4) := by rw [pow_add, two_mul, pow_add]; norm_num; ring
  have hexp_bd := barvinokExpApprox_rel_bounds hε0 hε1 hr_pow ht_pow
  have hrat : 0 < Pz0 / P0 := div_pos hPz0 hP0
  have he_neg : 1 - ε / 4 ≤ (Real.exp (ε / 4))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(ε / 4))]
  constructor
  · have h1 : Real.exp (Real.log (Pz0 / P0) - ε / 4) ≤ Real.exp hatL :=
      Real.exp_le_exp.mpr (by linarith [(abs_sub_le_iff.mp herr).1])
    rw [Real.exp_sub, Real.exp_log hrat, div_eq_mul_inv] at h1
    have h2 : (1 - ε / 4) * (Pz0 / P0) ≤ Real.exp hatL :=
      (mul_le_mul_of_nonneg_right he_neg hrat.le).trans (by linarith)
    have h4 : (1 - ε) * (Pz0 / P0) ≤ (barvinokExpApprox m (2 * m + 4) hatL).val := by
      nlinarith [hexp_bd.1]
    have h5 := mul_le_mul_of_nonneg_left h4 hP0.le
    rwa [mul_left_comm, mul_div_cancel₀ _ hP0.ne'] at h5
  · have h1 : Real.exp hatL ≤ Real.exp (Real.log (Pz0 / P0) + ε / 4) :=
      Real.exp_le_exp.mpr (by linarith [(abs_sub_le_iff.mp herr).2])
    rw [Real.exp_add, Real.exp_log hrat] at h1
    have h2 : Real.exp (ε / 4) ≤ 1 + ε / 2 :=
      (show Real.exp (ε / 4) ≤ (1 - ε / 4)⁻¹ by
        rw [← inv_inv (Real.exp (ε / 4))]; exact inv_anti₀ (by linarith) he_neg).trans
        ((inv_le_iff_one_le_mul₀' (by linarith)).mpr (by nlinarith))
    have h3 : Real.exp hatL ≤ (1 + ε / 2) * (Pz0 / P0) :=
      h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 hrat.le)
    have h4 : (barvinokExpApprox m (2 * m + 4) hatL).val ≤ (1 + ε) * (Pz0 / P0) := by
      nlinarith [hexp_bd.2]
    have h5 := mul_le_mul_of_nonneg_left h4 hP0.le
    rwa [mul_left_comm, mul_div_cancel₀ _ hP0.ne'] at h5

private lemma barvinok_log_err {N m : ℕ} {z₀ η ε : ℝ} (hz₀ : 0 < z₀) (hη : 0 < η)
    (hε0 : 0 < ε) (hN : 1 ≤ N) {P : ℝ[X]} (hdeg : P.natDegree ≤ N) (hP0 : 0 < P.eval 0)
    (hPnz : ∀ z ∈ complexNbhd (realIccC 0 z₀) η, (P.map (algebraMap ℝ ℂ)).eval z ≠ 0)
    (hm_ge : (Complex.intervalConformalScale (η / z₀) : ℝ) *
      Real.log (max (4 * (Complex.intervalConformalScale (η / z₀) : ℝ) *
          (Complex.intervalConformalDeg (η / z₀) : ℝ)) (4 * (1 + 1 / (η / z₀))) *
        ((N + 1 : ℕ) : ℝ) / ε) ≤ (m : ℝ)) :
    let δ := η / z₀
    let ψ : ℚ[X] := (Complex.intervalConformalPoly δ).comp
      (Polynomial.C (Complex.intervalConformalTarget δ) * Polynomial.X)
    let ℓ : ℕ → ℝ := logSeriesCoeff (Polynomial.C (P.eval 0)⁻¹ * P)
    let hatL : ℝ := ∑ k ∈ Finset.Icc 1 m,
      (truncSeriesComp m (fun j ↦ z₀ ^ j * ℓ j) (fun k ↦ algebraMap ℚ ℝ (ψ.coeff k))).val k
    0 < P.eval z₀ ∧ |Real.log (P.eval z₀ / P.eval 0) - hatL| ≤ ε / 4 := by
  intro δ ψ ℓ hatL
  have hδ : 0 < δ := div_pos hη hz₀
  set S := Complex.intervalConformalScale δ; set D := Complex.intervalConformalDeg δ
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (Complex.intervalConformalScale_pos hδ)
  have hD_ge1 : (1 : ℝ) ≤ D := by exact_mod_cast Complex.intervalConformalDeg_pos hδ
  set B : ℝ := max (4 * (S : ℝ) * (D : ℝ)) (4 * (1 + 1 / δ))
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨hp_deg, hp0, hp_nz⟩ := rescale_poly_props hz₀ hdeg hP0 hPnz
  set p : ℝ[X] := Polynomial.C (P.eval 0)⁻¹ * P.comp (Polynomial.C z₀ * Polynomial.X)
  set φ := Complex.intervalConformalPoly δ; set w₀ := Complex.intervalConformalTarget δ
  set β : ℝ := (w₀ : ℝ)⁻¹
  have hw0_pos : 0 < (w₀ : ℝ) := Complex.intervalConformalTarget_pos hδ
  have hβ_gt1 : 1 < β := (one_lt_inv₀ hw0_pos).mpr (Complex.intervalConformalTarget_lt_one hδ)
  have hψ0 : ψ.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; simp [ψ]
  have hψ1 : ψ.eval 1 = 1 := by
    simp [ψ, Complex.intervalConformalPoly_eval_target hδ]
  set gR : ℝ[X] := p.comp (ψ.map (algebraMap ℚ ℝ))
  set gC : ℂ[X] := gR.map (algebraMap ℝ ℂ)
  have hgR0 : gR.eval 0 = 1 := by
    have h0 : (ψ.map (algebraMap ℚ ℝ)).eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hψ0, map_zero]
    simp [gR, Polynomial.eval_comp, h0, hp0]
  have hgC0 : gC.eval 0 = 1 := by
    simpa [gC, hgR0] using Polynomial.eval_map_apply (p := gR) (algebraMap ℝ ℂ) 0
  have hgC_nz : ∀ u : ℂ, ‖u‖ ≤ β → gC.eval u ≠ 0 := fun u hu ↦ by
    have hw_le : ‖(w₀ : ℂ) * u‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_ratCast, abs_of_pos hw0_pos]
      simpa [β, mul_inv_cancel₀ hw0_pos.ne'] using mul_le_mul_of_nonneg_left hu hw0_pos.le
    have hcomp_alg : (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ :=
      Subsingleton.elim _ _
    have hev : gC.eval u = (p.map (algebraMap ℝ ℂ)).eval
        ((φ.map (algebraMap ℚ ℂ)).eval ((w₀ : ℂ) * u)) := by
      simp [gC, gR, Polynomial.map_comp, ψ, φ, w₀, Polynomial.eval_comp, Polynomial.map_map,
        hcomp_alg]
    rw [hev]; exact hp_nz _ (Complex.intervalConformalPoly_mapsTo hδ hw_le)
  have hgC_deg : gC.natDegree ≤ N * D := by
    have h3 : (ψ.map (algebraMap ℚ ℝ)).natDegree ≤ D :=
      Polynomial.natDegree_map_le.trans (Polynomial.natDegree_comp_le.trans (by
        have hlin : (Polynomial.C w₀ * Polynomial.X).natDegree ≤ 1 :=
          Polynomial.natDegree_mul_le.trans (by simp)
        simpa using Nat.mul_le_mul (Complex.intervalConformalPoly_natDegree_le δ) hlin))
    exact Polynomial.natDegree_map_le.trans
      (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul hp_deg h3))
  obtain ⟨f, hf_diff, hf_exp, hf0, hf_err⟩ :=
    Polynomial.exists_differentiableOn_log_taylor_bound gC hβ_gt1 hgC_nz
  have hf0_zero : f 0 = 0 := by rw [hf0, hgC0, Complex.log_one]
  obtain ⟨hgR1_pos, hf1_eq⟩ :=
    real_branch_eval_one_eq_log hβ_gt1 hgR0 hgC_nz hf_diff hf_exp hf0_zero
  have hgR1_eq : gR.eval 1 = P.eval z₀ / P.eval 0 := by
    have hψ1R : (ψ.map (algebraMap ℚ ℝ)).eval 1 = 1 := by
      simpa [hψ1] using Polynomial.eval_map_apply (p := ψ) (algebraMap ℚ ℝ) 1
    simp [gR, Polynomial.eval_comp, hψ1R, p, div_eq_inv_mul]
  have hPz0_pos : 0 < P.eval z₀ := (div_pos_iff_of_pos_right hP0).mp (hgR1_eq ▸ hgR1_pos)
  refine ⟨hPz0_pos, ?_⟩
  have hhatL_eq : (hatL : ℂ) =
      ∑ k ∈ Finset.range (m + 1), iteratedDeriv k f 0 / (k.factorial : ℂ) := by
    have hℓ_sc : ∀ j, 1 ≤ j → logSeriesCoeff p j = z₀ ^ j * ℓ j := fun j hj ↦ by
      have hPn0 : (Polynomial.C (P.eval 0)⁻¹ * P).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]; simp [inv_mul_cancel₀ hP0.ne']
      have hpeq : p = (Polynomial.C (P.eval 0)⁻¹ * P).comp (Polynomial.C z₀ * Polynomial.X) := by
        simp [p, Polynomial.mul_comp]
      rw [hpeq, logSeriesCoeff_comp hPn0 (by simp) hj le_rfl, logSeriesPoly,
        Polynomial.sum_comp, Polynomial.finsetSum_coeff]
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        mul_pow, ← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_ite_eq]; simp [hj, mul_comm, ℓ]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), iteratedDeriv_zero, hf0_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, zero_add]
    change ((∑ k ∈ Finset.Icc 1 m, _ : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc 1 m, iteratedDeriv k f 0 / (k.factorial : ℂ)
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    rw [logSeriesCoeff_eq_iteratedDeriv (by rwa [Polynomial.coeff_zero_eq_eval_zero])
      Metric.isOpen_ball (Metric.mem_ball_self (by linarith)) hf_diff hf_exp hk'.1]
    have hcast : logSeriesCoeff gC k = ((logSeriesCoeff gR k : ℝ) : ℂ) := by
      symm; simpa [logSeriesCoeff, gC, Polynomial.coeff_map] using
        logSeriesCoeffFrom_map (algebraMap ℝ ℂ) (fun j ↦ gR.coeff j) k
    rw [hcast]; congr 1
    have hcomp_s := (truncSeriesComp_spec m (fun j ↦ z₀ ^ j * ℓ j)
      (ψ.map (algebraMap ℚ ℝ))).1 k hk'.2
    have hce : (fun j ↦ (ψ.map (algebraMap ℚ ℝ)).coeff j) =
        (fun j ↦ algebraMap ℚ ℝ (ψ.coeff j)) := funext fun j ↦ by simp
    rw [hce] at hcomp_s
    rw [show gR = p.comp (ψ.map (algebraMap ℚ ℝ)) from rfl,
      logSeriesCoeff_comp (by rwa [Polynomial.coeff_zero_eq_eval_zero]) (by simp [hψ0])
        hk'.1 hk'.2, hcomp_s]
    refine congrArg (fun q : ℝ[X] ↦ q.coeff k) ?_
    rw [logSeriesPoly, Polynomial.sum_comp]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        hℓ_sc j (Finset.mem_Icc.mp hj).1]
  have herr := hf_err m
  rw [hf1_eq, hgR1_eq, ← hhatL_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at herr
  have hβ_sub : (S : ℝ)⁻¹ ≤ β - 1 :=
    (Complex.one_sub_intervalConformalTarget_ge hδ).trans (by
      have : (w₀ : ℝ)⁻¹ - 1 = (1 - (w₀ : ℝ)) / (w₀ : ℝ) := by field_simp
      rw [show β - 1 = (w₀ : ℝ)⁻¹ - 1 from rfl, this, le_div_iff₀ hw0_pos]
      nlinarith [Complex.intervalConformalTarget_lt_one hδ])
  have hlogβ : (S : ℝ)⁻¹ ≤ Real.log β := by
    rw [show Real.log β = -Real.log (w₀ : ℝ) by rw [Real.log_inv]]
    linarith [Real.log_le_sub_one_of_pos hw0_pos, Complex.one_sub_intervalConformalTarget_ge hδ]
  have hβm : 4 * (S : ℝ) * (D : ℝ) * ((N + 1 : ℕ) : ℝ) / ε ≤ β ^ m := by
    have hdiv1 : Real.log (B * ((N + 1 : ℕ) : ℝ) / ε) ≤ (m : ℝ) / (S : ℝ) :=
      (le_div_iff₀ hS_pos).mpr (by linarith)
    have hdiv : Real.log (B * ((N + 1 : ℕ) : ℝ) / ε) ≤ (m : ℝ) * Real.log β :=
      hdiv1.trans (by rw [div_eq_mul_inv]; gcongr)
    calc
      4 * (S : ℝ) * (D : ℝ) * ((N + 1 : ℕ) : ℝ) / ε ≤ B * ((N + 1 : ℕ) : ℝ) / ε := by
        gcongr; exact le_max_left _ _
      _ = Real.exp (Real.log (B * ((N + 1 : ℕ) : ℝ) / ε)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((m : ℝ) * Real.log β) := Real.exp_le_exp.mpr hdiv
      _ = β ^ m := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hden : (4 * (D : ℝ) * ((N + 1 : ℕ) : ℝ)) / ε ≤ ((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1) := by
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    calc
      (4 * (D : ℝ) * ((N + 1 : ℕ) : ℝ)) / ε
        = 1 * (4 * (S : ℝ) * (D : ℝ) * ((N + 1 : ℕ) : ℝ) / ε) * (S : ℝ)⁻¹ := by field_simp
      _ ≤ ((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1) := by gcongr
  refine herr.trans ?_
  have hden_pos : 0 < ((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1) := by
    have : 0 < β - 1 := sub_pos.mpr hβ_gt1; positivity
  rw [div_le_iff₀ hden_pos]
  have hdeg_r : (gC.natDegree : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (D : ℝ) := by
    have : (gC.natDegree : ℝ) ≤ (N : ℝ) * (D : ℝ) := by exact_mod_cast hgC_deg
    have : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    have _ := hN; nlinarith
  calc
    (gC.natDegree : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (D : ℝ) := hdeg_r
    _ = (ε / 4) * ((4 * (D : ℝ) * ((N + 1 : ℕ) : ℝ)) / ε) := by field_simp
    _ ≤ (ε / 4) * (((m + 1 : ℕ) : ℝ) * β ^ m * (β - 1)) := by gcongr

/-- **Lemma 5.8 (`lem:barvinok-interpolation`)**: for any `z₀ ≥ 0` and `η > 0`, there exists
`C_deg > 0` depending only on `z₀, η` such that for every degree-`≤ N` real polynomial `P` with
`P(0) > 0` that is zero-free on `D([0, z₀], η)` and every `ε ∈ (0, 1)`, the deterministic rational
evaluator `barvinokTaylorEval` of order `m = barvinokDeg N z₀ η ε` satisfies:
1. `m ≤ C_deg * log((N + 1) / ε)`,
2. step count `≤ 15 * (m + 1)^3`, and
3. `(1 - ε) * P(z₀) ≤ Ẑ ≤ (1 + ε) * P(z₀)` from the degree-`m` Taylor coefficients of `log P`
   at `0`. -/
theorem barvinok_taylor_interpolation {z₀ η : ℝ} (hz₀ : 0 ≤ z₀) (hη : 0 < η) :
    ∃ C_deg : ℝ, 0 < C_deg ∧
      ∀ (N : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
        ∀ P : ℝ[X], P.natDegree ≤ N → 0 < P.eval 0 →
          (∀ z ∈ complexNbhd (realIccC 0 z₀) η, (P.map (algebraMap ℝ ℂ)).eval z ≠ 0) →
          let m := barvinokDeg N z₀ η ε
          let ℓ := logSeriesCoeff (Polynomial.C (P.eval 0)⁻¹ * P)
          let res := barvinokTaylorEval (P.eval 0) z₀ (η / z₀) m ℓ
          0 < P.eval z₀ ∧
            (m : ℝ) ≤ C_deg * Real.log (((N + 1 : ℕ) : ℝ) / ε) ∧
            res.steps ≤ 15 * (m + 1) ^ 3 ∧
            (1 - ε) * P.eval z₀ ≤ res.val ∧
            res.val ≤ (1 + ε) * P.eval z₀ := by
  rcases hz₀.eq_or_lt with rfl | hz₀_pos
  · refine ⟨1, zero_lt_one, fun N ε hε0 hε1 P _ hP0 _ ↦ ?_⟩
    have hm0 : barvinokDeg N 0 η ε = 0 := by simp [barvinokDeg]
    have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hlog : 0 ≤ Real.log (((N + 1 : ℕ) : ℝ) / ε) :=
      Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
    refine ⟨hP0, by simp only [hm0, Nat.cast_zero, one_mul]; exact hlog,
      by simp [barvinokTaylorEval, hm0],
      by simp [barvinokTaylorEval, hm0]; nlinarith, by simp [barvinokTaylorEval, hm0]; nlinarith⟩
  · set δ := η / z₀; have hδ : 0 < δ := div_pos hη hz₀_pos
    set S := Complex.intervalConformalScale δ; set D := Complex.intervalConformalDeg δ
    have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (Complex.intervalConformalScale_pos hδ)
    have hS_ge2 : (2 : ℝ) ≤ S := by
      have := Complex.intervalConformalScale_ge hδ; exact_mod_cast (by omega : 2 ≤ S)
    have hD_ge1 : (1 : ℝ) ≤ D := by exact_mod_cast Complex.intervalConformalDeg_pos hδ
    set B : ℝ := max (4 * (S : ℝ) * (D : ℝ)) (4 * (1 + 1 / δ))
    have hB_ge4 : (4 : ℝ) ≤ B := le_trans (by nlinarith) (le_max_left _ _)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set C_deg : ℝ := (S : ℝ) * (1 + (Real.log B + 3) / Real.log 2)
    have hCdeg_pos : 0 < C_deg := by
      have : 0 ≤ Real.log B := Real.log_nonneg (by linarith); positivity
    refine ⟨C_deg, hCdeg_pos, fun N ε hε0 hε1 P hdeg hP0 hPnz ↦ ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · have hPconst : P = Polynomial.C (P.eval 0) := by
        rw [← Polynomial.coeff_zero_eq_eval_zero]
        exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)
      have hm0 : barvinokDeg 0 z₀ η ε = 0 := by simp [barvinokDeg]
      have hlog : 0 ≤ Real.log (((0 + 1 : ℕ) : ℝ) / ε) :=
        Real.log_nonneg ((one_le_div hε0).mpr (by norm_num; linarith))
      refine ⟨by rw [hPconst, Polynomial.eval_C]; exact hP0,
        by simp only [hm0, Nat.cast_zero]; exact mul_nonneg hCdeg_pos.le hlog,
        by simp [barvinokTaylorEval, hm0],
        by rw [hPconst, Polynomial.eval_C]; simp [barvinokTaylorEval, hm0]; nlinarith,
        by rw [hPconst, Polynomial.eval_C]; simp [barvinokTaylorEval, hm0]; nlinarith⟩
    · set m := barvinokDeg N z₀ η ε
      have hN1_nat : 1 ≤ N := hN_pos
      have hm_eq : m = Nat.ceil ((S : ℝ) * Real.log (B * ((N + 1 : ℕ) : ℝ) / ε)) + 2 := by
        simp [m, barvinokDeg, hz₀_pos, hη, hε0, hN1_nat, δ, S, D, B]
      have hm_cast : (m : ℝ) =
          (Nat.ceil ((S : ℝ) * Real.log (B * ((N + 1 : ℕ) : ℝ) / ε)) : ℝ) + 2 := by
        exact_mod_cast hm_eq
      have hN1_ge2 : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / ε :=
        (le_div_iff₀ hε0).mpr (by
          have : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hN_pos
          nlinarith)
      have harg_gt1 : 1 < B * ((N + 1 : ℕ) : ℝ) / ε := by
        rw [show B * ((N + 1 : ℕ) : ℝ) / ε = B * (((N + 1 : ℕ) : ℝ) / ε) by ring]; nlinarith
      have hm_ne : m ≠ 0 := by rw [hm_eq]; omega
      have hm_ge : (S : ℝ) * Real.log (B * ((N + 1 : ℕ) : ℝ) / ε) ≤ (m : ℝ) := by
        rw [hm_cast]; linarith [Nat.le_ceil ((S : ℝ) * Real.log (B * ((N + 1 : ℕ) : ℝ) / ε))]
      have hm_le : (m : ℝ) ≤ C_deg * Real.log (((N + 1 : ℕ) : ℝ) / ε) := by
        have hceil := (Nat.ceil_lt_add_one (mul_nonneg hS_pos.le (Real.log_pos harg_gt1).le)).le
        have hlog_sp : Real.log (B * ((N + 1 : ℕ) : ℝ) / ε) =
            Real.log B + Real.log (((N + 1 : ℕ) : ℝ) / ε) := by
          rw [show B * ((N + 1 : ℕ) : ℝ) / ε = B * (((N + 1 : ℕ) : ℝ) / ε) by ring,
            Real.log_mul (by linarith) (by positivity)]
        have h1_le : (1 : ℝ) ≤ Real.log (((N + 1 : ℕ) : ℝ) / ε) / Real.log 2 :=
          (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) hN1_ge2)
        have hB_nn : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
        have hmul := mul_le_mul_of_nonneg_left h1_le (show 0 ≤ (S : ℝ) * (Real.log B + 3) by
          positivity)
        rw [hm_cast]
        calc
          (Nat.ceil ((S : ℝ) * Real.log (B * ((N + 1 : ℕ) : ℝ) / ε)) : ℝ) + 2
            ≤ (S : ℝ) * (Real.log B + Real.log (((N + 1 : ℕ) : ℝ) / ε)) + 3 := by
              rw [← hlog_sp]; linarith
          _ ≤ (S : ℝ) * (Real.log B + 3) * (Real.log (((N + 1 : ℕ) : ℝ) / ε) / Real.log 2) +
              (S : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / ε) := by nlinarith
          _ = C_deg * Real.log (((N + 1 : ℕ) : ℝ) / ε) := by dsimp only [C_deg]; ring
      obtain ⟨hPz0_pos, hhatL_err⟩ :=
        barvinok_log_err hz₀_pos hη hε0 hN1_nat hdeg hP0 hPnz hm_ge
      obtain ⟨hp_deg, hp0, hp_nz⟩ := rescale_poly_props hz₀_pos hdeg hP0 hPnz
      set p : ℝ[X] := Polynomial.C (P.eval 0)⁻¹ * P.comp (Polynomial.C z₀ * Polynomial.X)
      set ψ : ℚ[X] := (Complex.intervalConformalPoly δ).comp
        (Polynomial.C (Complex.intervalConformalTarget δ) * Polynomial.X)
      set ℓ : ℕ → ℝ := logSeriesCoeff (Polynomial.C (P.eval 0)⁻¹ * P)
      set comp := truncSeriesComp m (fun j ↦ z₀ ^ j * ℓ j)
        (fun k ↦ algebraMap ℚ ℝ (ψ.coeff k))
      set hatL : ℝ := ∑ k ∈ Finset.Icc 1 m, comp.val k
      have h2m_ge : B * ((N + 1 : ℕ) : ℝ) / ε ≤ (2 : ℝ) ^ m := by
        have h2log2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
          have h4 : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
          have := (Real.log_le_log (Real.exp_pos 1) h4).trans_eq (show Real.log (4 : ℝ) =
            2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num)
          rwa [Real.log_exp] at this
        have hlog_le : Real.log (B * ((N + 1 : ℕ) : ℝ) / ε) ≤ (m : ℝ) * Real.log 2 := by
          have hln := (Real.log_pos harg_gt1).le; nlinarith
        calc
          B * ((N + 1 : ℕ) : ℝ) / ε = Real.exp (Real.log (B * ((N + 1 : ℕ) : ℝ) / ε)) :=
            (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp ((m : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog_le
          _ = (2 : ℝ) ^ m := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hp1_eq : p.eval 1 = P.eval z₀ / P.eval 0 := by simp [p, div_eq_inv_mul]
      have hlog_p1 : |Real.log (P.eval z₀ / P.eval 0)| ≤ (N : ℝ) * Real.log (1 + 1 / δ) := by
        rw [← hp1_eq]
        exact abs_log_eval_one_le hδ hp_deg hp0 (hp1_eq ▸ div_pos hPz0_pos hP0) hp_nz
      have hres_eq : barvinokTaylorEval (P.eval 0) z₀ δ m ℓ =
          ⟨P.eval 0 * (barvinokExpApprox m (2 * m + 4) hatL).val,
            comp.steps + (barvinokExpApprox m (2 * m + 4) hatL).steps + 3 * m + 2⟩ := by
        simp [barvinokTaylorEval, hm_ne, ψ, comp, hatL]
      have hsteps : (barvinokTaylorEval (P.eval 0) z₀ δ m ℓ).steps ≤ 15 * (m + 1) ^ 3 := by
        rw [hres_eq]
        have hcomp_s : comp.steps ≤ 2 * (m + 1) ^ 3 := by
          have := (truncSeriesComp_spec m (fun j ↦ z₀ ^ j * ℓ j) (ψ.map (algebraMap ℚ ℝ))).2
          have hce : (fun k ↦ (ψ.map (algebraMap ℚ ℝ)).coeff k) =
              fun k ↦ algebraMap ℚ ℝ (ψ.coeff k) := funext fun k ↦ by simp
          rwa [hce] at this
        have hexp_s : (barvinokExpApprox m (2 * m + 4) hatL).steps = m + 2 * (2 * m + 4) + 3 := rfl
        rw [hexp_s]
        have hm3 : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by decide) (m + 1)
        nlinarith
      have hfin := barvinok_combine_exp hP0 hPz0_pos hε0 hε1 hδ hB_ge4 (le_max_right _ _) h2m_ge
        hlog_p1 hhatL_err
      exact ⟨hPz0_pos, hm_le, hsteps, by rw [hres_eq]; exact hfin.1,
        by rw [hres_eq]; exact hfin.2⟩

end LogSeriesAndBarvinok


section TruncSeriesHelpers

lemma coeff_sum_range_C_mul_X_pow {K : Type*} [CommSemiring K] (m : ℕ) (a : ℕ → K)
    (k : ℕ) :
    (∑ j ∈ Finset.range (m + 1), Polynomial.C (a j) * Polynomial.X ^ j).coeff k =
      if k ≤ m then a k else 0 := by
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

lemma truncSeriesInv_spec {K : Type*} [CommRing K] (m : ℕ) (P : K[X])
    (hP0 : P.coeff 0 = 1) :
    let Q : K[X] := ∑ j ∈ Finset.range (m + 1),
      Polynomial.C ((truncSeriesInv m (fun k ↦ P.coeff k)).val j) * Polynomial.X ^ j
    Polynomial.X ^ (m + 1) ∣ P * Q - 1 := by
  intro Q
  have hQ : ∀ j ≤ m, Q.coeff j = truncSeriesInvAux (fun k ↦ P.coeff k) j := fun j hj ↦ by
    dsimp only [Q]; rw [coeff_sum_range_C_mul_X_pow]; simp [truncSeriesInv, hj]
  rw [Polynomial.X_pow_dvd_iff]; intro k hk
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ P.coeff a * Q.coeff b)]
  cases k with
  | zero => simp [hP0, hQ 0 (Nat.zero_le m), truncSeriesInvAux]
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (r + 1)), Nat.sub_zero, hP0, one_mul,
      hQ (r + 1) (by omega)]
    conv_lhs => arg 1; rw [truncSeriesInvAux]
    rw [Finset.sum_attach (Finset.Icc 1 (r + 1))
      (fun j ↦ P.coeff j * truncSeriesInvAux (fun k ↦ P.coeff k) (r + 1 - j))]
    have hsum : ∑ j ∈ Finset.Ico 1 (r + 2), P.coeff j * Q.coeff (r + 1 - j) =
        ∑ j ∈ Finset.Icc 1 (r + 1),
          P.coeff j * truncSeriesInvAux (fun k ↦ P.coeff k) (r + 1 - j) :=
      Finset.sum_congr (by ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega) fun j hj ↦ by
        rw [hQ (r + 1 - j) (by have := Finset.mem_Icc.mp hj; omega)]
    rw [hsum, neg_add_cancel]


lemma coeff_one_add_C_mul_X_pow (a : ℚ) (e k : ℕ) :
    ((1 + Polynomial.C a * Polynomial.X) ^ e).coeff k = a ^ k * (e.choose k : ℚ) := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (e + 1),
      ((Polynomial.C a * Polynomial.X) ^ j * (1 : ℚ[X]) ^ (e - j) * (e.choose j : ℚ[X])).coeff k =
        if k = j then a ^ k * (e.choose k : ℚ) else 0 := fun j _ ↦ by
    rw [one_pow, mul_one, mul_pow, ← map_pow, mul_right_comm, ← Polynomial.C_eq_natCast,
      ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkj : k = j <;> simp [hkj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  by_cases hke : k ≤ e
  · simp [Finset.mem_range, Nat.lt_succ_iff.mpr hke]
  · simp [Finset.mem_range, show ¬k < e + 1 by omega, Nat.choose_eq_zero_of_lt (by omega : e < k)]

lemma logSeriesCoeff_one {k : ℕ} (hk : 1 ≤ k) : logSeriesCoeff (1 : ℚ[X]) k = 0 := by
  rw [logSeriesCoeff_eq_mercator (by simp) hk le_rfl, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun r hr ↦ by
    rw [sub_self, zero_pow (by have := (Finset.mem_Icc.mp hr).1; omega), mul_zero,
      Polynomial.coeff_zero]

lemma logSeriesCoeff_one_sub_two_X_pow (r k : ℕ) (hk : 1 ≤ k) :
    logSeriesCoeff ((1 - Polynomial.C (2 : ℚ) * Polynomial.X) ^ r) k =
      -(r : ℚ) * (2 : ℚ) ^ k / (k : ℚ) := by
  have h0 : (1 - Polynomial.C (2 : ℚ) * Polynomial.X).coeff 0 = 1 := by simp
  induction r with
  | zero => rw [pow_zero, logSeriesCoeff_one hk]; simp
  | succ r ih =>
    have hr0 : ((1 - Polynomial.C (2 : ℚ) * Polynomial.X) ^ r).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero, h0, one_pow]
    rw [pow_succ, logSeriesCoeff_mul hr0 h0 k, ih]
    have hbase : logSeriesCoeff (1 - Polynomial.C (2 : ℚ) * Polynomial.X) k =
        -((2 : ℚ) ^ k / (k : ℚ)) := by
      rw [logSeriesCoeff_eq_mercator h0 hk le_rfl, Polynomial.finsetSum_coeff]
      have hterm : ∀ j ∈ Finset.Icc 1 k,
          (Polynomial.C ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) *
            (1 - Polynomial.C (2 : ℚ) * Polynomial.X - 1) ^ j).coeff k =
            if k = j then -((2 : ℚ) ^ k / (k : ℚ)) else 0 := fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [show 1 - Polynomial.C (2 : ℚ) * Polynomial.X - 1 =
            Polynomial.C (-2 : ℚ) * Polynomial.X by simp [sub_eq_add_neg],
          mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte, mul_one]
          have hsign : (-1 : ℚ) ^ (k - 1) * (-2 : ℚ) ^ k = -((2 : ℚ) ^ k) := by
            rw [show (-2 : ℚ) = (-1 : ℚ) * 2 by norm_num, mul_pow, ← mul_assoc, ← pow_add,
              show k - 1 + k = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
          rw [div_mul_eq_mul_div, hsign, neg_div]
        · simp [hkj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]; simp [Finset.mem_Icc, hk]
    rw [hbase]; push_cast; ring


lemma truncSeriesComp_steps_le {K : Type*} [CommRing K] (m : ℕ) (f g : ℕ → K) :
    (truncSeriesComp m f g).steps ≤ 2 * (m + 1) ^ 3 := by
  have hgo : ∀ (r : ℕ) (cp acc : ℕ → K),
      (truncSeriesCompGo m f g r cp acc).steps = r * ((m + 1) * (m + 1) + (m + 1)) := fun r ↦ by
    induction r with
    | zero => intro _ _; simp [truncSeriesCompGo, Costed.pure]
    | succ r ih =>
      intro cp acc; simp only [truncSeriesCompGo, Costed.charge]; rw [ih]
      simp only [truncPolyMul]; ring
  rw [truncSeriesComp, hgo]; nlinarith


lemma logSeriesCoeff_rat_eq_iteratedDeriv {P : ℚ[X]} (hP0 : P.coeff 0 = 1)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U)
    (hfg : Set.EqOn (Complex.exp ∘ f) (P.map (algebraMap ℚ ℂ)).eval U) (hf0 : f 0 = 0) (k : ℕ) :
    ((logSeriesCoeff P k : ℚ) : ℂ) = iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  cases k with
  | zero => simp [logSeriesCoeff, logSeriesCoeffFrom_zero, hf0]
  | succ k =>
    have hP0C : (P.map (algebraMap ℚ ℂ)).coeff 0 = 1 := by simp [hP0]
    rw [logSeriesCoeff_eq_iteratedDeriv hP0C hU h0 hf hfg (Nat.succ_pos k)]
    simpa [logSeriesCoeff, Polynomial.coeff_map] using
      logSeriesCoeffFrom_map (algebraMap ℚ ℂ) (fun j ↦ P.coeff j) (k + 1)


end TruncSeriesHelpers

end Papers.arxiv_2610_40510
