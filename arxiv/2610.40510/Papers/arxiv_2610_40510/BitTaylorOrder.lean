module

/-
Formalization of Section 5.4 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.BitInterpolation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary input for Lemma 5.8

For fixed rational target and positive rational sleeve width, the machine
computes the order from the binary degree bound and rational tolerance.
The normalized Taylor coefficients can therefore be requested before the
interpolation step, without evaluating any transcendental function.
-/

public section
namespace Papers.arxiv_2610_40510

open Turing.MultiTapeTM
open scoped Polynomial

namespace BitCounting

open ComputableInPolyTime

/-- Truncation order on binary data. A zero target or a constant polynomial
needs just the constant term. -/
@[expose] def taylorOrder (p : Plan) (z : ℚ) (x : ℕ × ℚ) : ℕ :=
  if z = 0 then 0 else if x.1 = 0 then 0 else degree p.factor x.1 (precision x.2)

theorem taylorOrder_time (p : Plan) (z : ℚ) :
    ComputableInPolyTime (taylorOrder p z) (encPair encNat encRat) encUnary := by
  by_cases hz : z = 0
  · simp only [hz]
    exact ComputableInPolyTime.const 0
  have hi := ComputableInPolyTime.id' (encIn := encPair encNat encRat)
  have h := binary_mul' (binary_add' hi.fst' (ComputableInPolyTime.const 1))
    (pt_precision_binary.comp hi.snd')
  have hm := unary_add' (unary_mul' (ComputableInPolyTime.const p.factor) (binary_size.comp h))
    (ComputableInPolyTime.const 2)
  unfold taylorOrder
  simp only [hz, ↓reduceIte]
  exact ite_decide (condition := fun x : ℕ × ℚ => x.1 = 0)
    (decide_eq' hi.fst' (ComputableInPolyTime.const 0)) (ComputableInPolyTime.const 0) hm

/-- Degree bound, tolerance, value at zero and normalized log coefficients. -/
abbrev BinaryTaylorInput := (ℕ × ℚ) × ℚ × List ℚ

/-- All numbers in the input are binary. -/
@[expose] def encBinaryTaylor : BinaryTaylorInput ↪ List Bool :=
  encPair (encPair encNat encRat) (encPair encRat (encList encRat))

/-- Lemma 5.8 with the order computed internally. -/
@[expose] def binaryTaylor (z η : ℚ) (x : BinaryTaylorInput) : ℚ × ℤ :=
  let p := rationalPlan (η / z)
  interpolate p (taylorOrder p z x.1, z, x.2)

theorem binaryTaylor_time (z η : ℚ) :
    ComputableInPolyTime (binaryTaylor z η) encBinaryTaylor (encPair encRat encIntBin) := by
  let p := rationalPlan (η / z)
  have hi := ComputableInPolyTime.id' (encIn := encPair (encPair encNat encRat)
    (encPair encRat (encList encRat)))
  have hz : ComputableInPolyTime (fun _ : BinaryTaylorInput => z) encBinaryTaylor encRat :=
    .const z
  exact (interpolate_time p).comp (((taylorOrder_time p z).comp hi.fst').prod (hz.prod hi.snd'))

private lemma size_bound {N : ℕ} (hN : 0 < N) {ε : ℚ} (he : 0 < (ε : ℝ)) (he1 : (ε : ℝ) < 1) :
    let X := (N + 1) * precision ε
    (X.size : ℝ) * Real.log 2 ≤ 4 * Real.log (((N + 1 : ℕ) : ℝ) / ε) := by
  intro X
  let Y := ((N + 1 : ℕ) : ℝ) / ε
  have hY : 2 ≤ Y := by
    have hn : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hN
    exact (le_div_iff₀ he).mpr (by linarith)
  have hp : (precision ε : ℝ) ≤ 2 / (ε : ℝ) := by
    have he' : 0 < ε := by exact_mod_cast he
    have hc : (precision ε : ℝ) ≤ 1 / (ε : ℝ) + 1 := by
      exact_mod_cast (Nat.ceil_lt_add_one (by positivity : (0 : ℚ) ≤ 1 / ε)).le
    exact hc.trans (by rw [le_div_iff₀ he]; field_simp; linarith)
  have hx : (X : ℝ) ≤ 2 * Y := by
    rw [show X = (N + 1) * precision ε from rfl, Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ))).trans_eq ?_
    unfold Y
    ring
  have hpow : (2 : ℝ) ^ X.size ≤ 2 ^ 3 * Y := by
    have : (2 : ℝ) ^ X.size ≤ 2 * X + 1 := by exact_mod_cast two_pow_size_le X
    linarith
  have hy : 0 < Y := by linarith
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_mul (by positivity) hy.ne', Real.log_pow, Real.log_pow] at h
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hY
  push_cast at h
  change (X.size : ℝ) * Real.log 2 ≤ 4 * Real.log Y
  linarith

theorem taylorOrder_bound (p : Plan) (z : ℚ) (N : ℕ) {ε : ℚ}
    (he : 0 < (ε : ℝ)) (he1 : (ε : ℝ) < 1) :
    (taylorOrder p z (N, ε) : ℝ) ≤ (4 * (p.factor : ℝ) + 2) / Real.log 2 *
      Real.log (((N + 1 : ℕ) : ℝ) / ε) := by
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hn1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  have h0 := Real.log_nonneg ((one_le_div he).mpr (he1.le.trans hn1))
  have hnn := mul_nonneg (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * p.factor + 2)
    hlog.le) h0
  rw [taylorOrder]
  split
  · rwa [Nat.cast_zero]
  split
  · rwa [Nat.cast_zero]
  next h =>
    have hn : 0 < N := Nat.pos_of_ne_zero h
    have hn2 : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
    have hy := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      ((le_div_iff₀ he).mpr (show (2 : ℝ) * ε ≤ ((N + 1 : ℕ) : ℝ) by linarith))
    rw [degree, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_mul_eq_mul_div, le_div_iff₀ hlog]
    nlinarith only [hy, mul_le_mul_of_nonneg_left (size_bound hn he he1) (Nat.cast_nonneg p.factor)]

lemma rationalPlan_eq (η z : ℚ) :
    rationalPlan (η / z) = makePlan (RationalSleeve.index ((η : ℝ) / z)) := by
  rw [← Rat.cast_div, index_cast]
  rfl

private lemma taylorOrder_eq (z η : ℚ) (hz : 0 ≤ (z : ℝ)) (hη : 0 < (η : ℝ))
    (N : ℕ) {ε : ℚ} (he : 0 < (ε : ℝ)) :
    ∃ e : ℝ, 0 < e ∧ e ≤ (ε : ℝ) ∧
      barvinokDeg N (z : ℝ) (η : ℝ) e = taylorOrder (rationalPlan (η / z)) z (N, ε) := by
  by_cases hz0 : z = 0
  · exact ⟨ε, he, le_rfl, by simp [barvinokDeg, taylorOrder, hz0]⟩
  by_cases hn : N = 0
  · exact ⟨ε, he, le_rfl, by simp [barvinokDeg, taylorOrder, hn, hz0]⟩
  have hp := lt_of_le_of_ne hz (Ne.symm (by exact_mod_cast hz0))
  obtain ⟨e, he', hee, hm⟩ := adjusted_tolerance (div_pos hη hp) N (Nat.pos_of_ne_zero hn)
    ε he z hp
  rw [mul_div_cancel₀ _ hp.ne'] at hm
  refine ⟨e, he', hee, ?_⟩
  rw [taylorOrder, ite_eq_right hz0, ite_eq_right hn, rationalPlan_eq]
  exact hm

end BitCounting

open BitCounting

/-- **Lemma 5.8 with a computed Taylor order**. For fixed rational target and sleeve
width, the multi-tape machine takes the degree bound, accuracy and Taylor data in
binary. It needs only logarithmically many coefficients, with an explicit bound
on the highest index. Time and space include the bit lengths of the coefficients. -/
theorem barvinok_taylor_binary (z η : ℚ) (hz : 0 ≤ (z : ℝ)) (hη : 0 < (η : ℝ)) :
    let p := rationalPlan (η / z)
    ComputableInPolyTime (taylorOrder p z) (encPair encNat encRat) encUnary ∧
    ComputableInPolyTime (binaryTaylor z η) encBinaryTaylor (encPair encRat encIntBin) ∧
    ∀ N : ℕ, ∀ ε : ℚ, 0 < (ε : ℝ) → (ε : ℝ) < 1 →
      let m := taylorOrder p z (N, ε)
      (m : ℝ) ≤ (4 * (p.factor : ℝ) + 2) / Real.log 2 *
        Real.log (((N + 1 : ℕ) : ℝ) / ε) ∧
      ∀ P : ℝ[X], P.natDegree ≤ N → 0 < P.eval 0 →
        (∀ w ∈ complexNbhd (realIccC 0 z) η, (P.map (algebraMap ℝ ℂ)).eval w ≠ 0) →
        ∀ (a₀ : ℚ) (a : List ℚ), (a₀ : ℝ) = P.eval 0 →
          (∀ j ≤ m, (a.getD j 0 : ℝ) = logSeriesCoeff (Polynomial.C (P.eval 0)⁻¹ * P) j) →
          let y := readValue (binaryTaylor z η ((N, ε), a₀, a))
          (1 - (ε : ℝ)) * P.eval (z : ℝ) ≤ y ∧ y ≤ (1 + (ε : ℝ)) * P.eval (z : ℝ) := by
  intro p
  refine ⟨taylorOrder_time p z, binaryTaylor_time z η, fun N ε he he1 =>
    ⟨taylorOrder_bound p z N he he1, fun P hdeg h0 hnz a₀ a ha₀ ha => ?_⟩⟩
  obtain ⟨e, he', hee, hm⟩ := taylorOrder_eq z η hz hη N he
  obtain ⟨_, _, h⟩ := barvinok_taylor_interpolation hz hη
  have hy := (h N e he' (hee.trans_lt he1) P hdeg h0 hnz).1
  have hv := interpolate_correct z hz hη he' (hee.trans_lt he1) P hdeg h0 hnz a₀ a ha₀
    (fun j hj => ha j (hj.trans_eq hm))
  dsimp only at hv
  rw [hm, ← rationalPlan_eq] at hv
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hee 1) hy.le).trans hv.1,
    hv.2.trans (mul_le_mul_of_nonneg_right (add_le_add_right hee 1) hy.le)⟩

end Papers.arxiv_2610_40510
