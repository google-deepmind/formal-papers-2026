module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.BitBarvinok
public import Papers.arxiv_2610_40510.BitRoundingTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit complexity of Lemma 5.8

Given the rational data `P(0)`, the target and the first `m` nonconstant coefficients
of the logarithm, the program returns a rational significand and a signed binary
exponent. This represents large and small values in polynomially many bits. The
analytic bound holds for real polynomials whenever the given data are exact.
-/

public section
namespace Papers.arxiv_2610_40510

open Turing.MultiTapeTM
open scoped Polynomial

namespace BitCounting

/-- Truncation order, target, initial value and coefficients, with coefficient zero
set to zero to represent the logarithm of the normalized polynomial. -/
abbrev TaylorInput := ℕ × ℚ × ℚ × List ℚ

/-- Unary order, then the rational data in binary. -/
@[expose] def encTaylorInput : TaylorInput ↪ List Bool :=
  encPair encUnary (encPair encRat (encPair encRat (encList encRat)))

/-- Interpolation with rounded squarings and a separate binary exponent. -/
@[expose] def interpolate (p : Plan) (v : TaylorInput) : ℚ × ℤ :=
  let m := v.1
  let y := v.2.2.1
  if m = 0 then (y, 0) else
    let x := estimateBase p m v.2.1 v.2.2.2
    let u := Dyadic.run m x m
    (y * Dyadic.frac m u.1, u.2)

/-- Meaning of the output. This is used only in the correctness theorem. -/
@[expose] noncomputable def readValue (v : ℚ × ℤ) : ℝ := (v.1 : ℝ) * 2 ^ v.2

theorem interpolate_time (p : Plan) :
    ComputableInPolyTime (interpolate p) encTaylorInput (encPair encRat encIntBin) := by
  have hi := ComputableInPolyTime.id' (encIn := encPair encUnary
    (encPair encRat (encPair encRat (encList encRat))))
  have h := Dyadic.pt_run hi.fst' (pt_estimateBase p hi.fst' hi.snd'.fst' hi.snd'.snd'.snd')
  change ComputableInPolyTime (fun v : TaylorInput => interpolate p v)
    (encPair encUnary (encPair encRat (encPair encRat (encList encRat)))) _
  unfold interpolate
  dsimp only
  fun_prop

private lemma read_interpolate {m : ℕ} (hm : m ≠ 0) (p : Plan) (z a₀ : ℚ) (a : List ℚ) :
    readValue (interpolate p (m, z, a₀, a)) = (a₀ : ℝ) *
      (Dyadic.value m (Dyadic.run m (estimateBase p m z a) m) : ℝ) := by
  simp [readValue, interpolate, hm, Dyadic.value, mul_assoc]

private lemma rounding_relative {m : ℕ} {ε y : ℝ} (he : 0 < ε) (hy : 0 < y)
    (hprec : 1 / ε ≤ (2 : ℝ) ^ m) {x a₀ : ℚ} (ha₀ : 0 < (a₀ : ℝ))
    (hx : (x : ℝ) ∈ Set.Icc (1 / 4 : ℝ) 4)
    (hlo : (1 - ε / 2) * y ≤ (a₀ : ℝ) * (x : ℝ) ^ (2 ^ m : ℕ))
    (hhi : (a₀ : ℝ) * (x : ℝ) ^ (2 ^ m : ℕ) ≤ (1 + ε) * y) :
    (1 - ε) * y ≤ (a₀ : ℝ) * (Dyadic.value m (Dyadic.run m x m) : ℝ) ∧
    (a₀ : ℝ) * (Dyadic.value m (Dyadic.run m x m) : ℝ) ≤ (1 + ε) * y := by
  have hx' : 1 / 4 ≤ x := by
    have h : (((1 / 4 : ℚ) : ℝ)) ≤ (x : ℝ) := by push_cast; exact hx.1
    exact Rat.cast_le.mp h
  obtain ⟨hl, hu⟩ := Dyadic.run_bounds m x hx' (by exact_mod_cast hx.2)
  have hr : (1 - 1 / (8 * (2 : ℝ) ^ m)) * (x : ℝ) ^ (2 ^ m : ℕ) ≤
      (Dyadic.value m (Dyadic.run m x m) : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hl
    push_cast at h
    exact h
  have hs : (Dyadic.value m (Dyadic.run m x m) : ℝ) ≤ (x : ℝ) ^ (2 ^ m : ℕ) := by
    exact_mod_cast hu
  have hp : 0 ≤ 1 - 1 / (8 * (2 : ℝ) ^ m) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
  have he' : 1 / (8 * (2 : ℝ) ^ m) ≤ ε / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(div_le_iff₀ he).mp hprec]
  refine ⟨?_, (mul_le_mul_of_nonneg_left hs ha₀.le).trans hhi⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr ha₀.le)
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo hp)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [show 0 < 1 / (8 * (2 : ℝ) ^ m) by positivity])
    hy.le

/-- Relative guarantee for the algorithm when given the analytic truncation order. -/
theorem interpolate_correct (z : ℚ) (hz : 0 ≤ (z : ℝ)) {η ε : ℝ} (hη : 0 < η)
    (he : 0 < ε) (he1 : ε < 1) {N : ℕ} (P : ℝ[X]) (hdeg : P.natDegree ≤ N)
    (h0 : 0 < P.eval 0)
    (hnz : ∀ w ∈ complexNbhd (realIccC 0 z) η, (P.map (algebraMap ℝ ℂ)).eval w ≠ 0)
    (a₀ : ℚ) (a : List ℚ) (ha₀ : (a₀ : ℝ) = P.eval 0)
    (ha : ∀ j ≤ barvinokDeg N (z : ℝ) η ε,
      (a.getD j 0 : ℝ) = logSeriesCoeff (Polynomial.C (P.eval 0)⁻¹ * P) j) :
    let p := makePlan (RationalSleeve.index (η / (z : ℝ)))
    let m := barvinokDeg N (z : ℝ) η ε
    let y := readValue (interpolate p (m, z, a₀, a))
    (1 - ε) * P.eval (z : ℝ) ≤ y ∧ y ≤ (1 + ε) * P.eval (z : ℝ) := by
  intro p m
  have hp := plan_base (η / (z : ℝ))
  obtain ⟨_, _, h⟩ := barvinok_taylor_interpolation hz hη
  obtain ⟨hy, _, hl, hu, hs, hc⟩ := h N ε he he1 P hdeg h0 hnz
  have hbase := hp m z a _ ha
  change (estimateBase p m z a : ℝ) = barvinokSeed (z : ℝ) (η / (z : ℝ))
    (barvinokDeg N (z : ℝ) η ε) _ at hbase
  rw [← hbase] at hs
  rw [barvinokTaylorEval, ← hbase, ← ha₀] at hl hu
  by_cases hm : m = 0
  · have hm' : barvinokDeg N (z : ℝ) η ε = 0 := hm
    simp only [hm', hm, estimateBase, ↓reduceIte, Rat.cast_one, one_pow, mul_one] at hl hu
    simp only [hm, interpolate, ↓reduceIte, readValue, zpow_zero, mul_one]
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith : 1 - ε ≤ 1 - ε / 2) hy.le).trans hl, hu⟩
  · rw [read_interpolate hm]
    exact rounding_relative he hy (hc.resolve_left hm) (ha₀.symm ▸ h0) hs hl hu

end BitCounting

open BitCounting

/-- **Lemma 5.8, bit-complexity version**. A single multi-tape machine works for
all orders and accuracies at a fixed target and sleeve width. It runs in time
polynomial in the truncation order and the encoded lengths of the rational data.
The required order grows only logarithmically in `(N+1)/ε`. -/
theorem barvinok_taylor_bits (z : ℚ) (hz : 0 ≤ (z : ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ p : Plan, ComputableInPolyTime (interpolate p) encTaylorInput (encPair encRat encIntBin) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ m : ℕ,
        (m : ℝ) ≤ C * Real.log (((N + 1 : ℕ) : ℝ) / ε) ∧
        ∀ P : ℝ[X], P.natDegree ≤ N → 0 < P.eval 0 →
          (∀ w ∈ complexNbhd (realIccC 0 z) η, (P.map (algebraMap ℝ ℂ)).eval w ≠ 0) →
          ∀ (a₀ : ℚ) (a : List ℚ), (a₀ : ℝ) = P.eval 0 →
            (∀ j ≤ m, (a.getD j 0 : ℝ) = logSeriesCoeff (Polynomial.C (P.eval 0)⁻¹ * P) j) →
            let y := readValue (interpolate p (m, z, a₀, a))
            (1 - ε) * P.eval (z : ℝ) ≤ y ∧ y ≤ (1 + ε) * P.eval (z : ℝ) := by
  let p := makePlan (RationalSleeve.index (η / (z : ℝ)))
  obtain ⟨C, hC, h⟩ := barvinok_taylor_interpolation hz hη
  refine ⟨p, interpolate_time p, C, hC, fun N ε he he1 => ?_⟩
  let m := barvinokDeg N (z : ℝ) η ε
  have hd := h N ε he he1 1 (by simp) (by simp) (by simp)
  refine ⟨m, hd.2.1, fun P hdeg h0 hnz a₀ a ha₀ ha => ?_⟩
  exact interpolate_correct z hz hη he he1 P hdeg h0 hnz a₀ a ha₀ ha

end Papers.arxiv_2610_40510
