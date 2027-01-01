/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Papers.other_five_squarings.Paper46Defect
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Coprime.Lemmas

namespace Papers.other_five_squarings

@[expose] public section

/-!
The degree-33 optimizer is a positive multiple of x Q(x²)².  The roots
of Q are the squared abscissae of the eight zero contacts.  The five
coefficient bounds below use those very abscissae on the witness cube.
-/

namespace Paper46Factor

open Polynomial Finset Paper46Bridge Paper46Scalar Paper46Rows Paper46System

noncomputable section

/-- The indices 1, 3, ..., 15 among the interior contact points. -/
def oddIndex (j : Fin 8) : Fin 16 := ⟨2 * j.val + 1, by omega⟩

/-- The coordinate in the factor polynomial is the squared abscissa. -/
def root (z : Fin 33 → ℝ) (j : Fin 8) : ℝ := z (node (oddIndex j)) ^ 2

/-- The normalized octic of the eight zero contacts. -/
def octic (z : Fin 33 → ℝ) : ℝ[X] := ∏ j : Fin 8, (X - C (root z j))

theorem octic_monic (z : Fin 33 → ℝ) : (octic z).Monic :=
  monic_prod_X_sub_C (root z) univ

theorem octic_degree (z : Fin 33 → ℝ) : (octic z).natDegree = 8 := by
  change (Lagrange.nodal univ (root z)).natDegree = 8
  rw [Lagrange.natDegree_nodal, card_univ, Fintype.card_fin]

theorem root_strictMono (z : Fin 33 → ℝ)
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100)) :
    StrictMono (root z) := by
  obtain ⟨hm, hb, _⟩ := geometry_of_mem z hz
  intro i j hij
  have hij' : oddIndex i < oddIndex j := by
    change 2 * i.val + 1 < 2 * j.val + 1
    omega
  exact (sq_lt_sq₀ (hb (oddIndex i)).1.le (hb (oddIndex j)).1.le).mpr (hm hij')

/-- A nonzero stationary zero of x h(x²) gives a repeated linear factor of h. -/
theorem square_dvd_of_stationary {h : ℝ[X]} {u : ℝ} (hu : 0 < u)
    (hv : (oddPoly h).eval u = 0) (hs : (derivative (oddPoly h)).eval u = 0) :
    (X - C (u ^ 2)) ^ 2 ∣ h := by
  rw [oddPoly_eval] at hv
  have h₀ : h.eval (u ^ 2) = 0 := (mul_eq_zero.mp hv).resolve_left hu.ne'
  have he : (derivative (oddPoly h)).eval u =
      h.eval (u ^ 2) + (2 * u ^ 2) * (derivative h).eval (u ^ 2) := by
    simp only [oddPoly, derivative_mul, derivative_X, derivative_comp, derivative_X_sq,
      eval_add, eval_mul, eval_comp, eval_pow, eval_X, eval_C, eval_one]
    ring
  rw [he, h₀, zero_add] at hs
  have hd : (derivative h).eval (u ^ 2) = 0 :=
    (mul_eq_zero.mp hs).resolve_left (mul_pos (by norm_num) (sq_pos_of_pos hu)).ne'
  have ha : X - C (u ^ 2) ∣ h := dvd_iff_isRoot.mpr h₀
  obtain ⟨q, hq⟩ := ha
  rw [hq] at hd
  have hr : q.eval (u ^ 2) = 0 := by
    simpa only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
      add_zero] using hd
  have hb : X - C (u ^ 2) ∣ q := dvd_iff_isRoot.mpr hr
  obtain ⟨r, hr'⟩ := hb
  exact ⟨r, by rw [hq, hr', pow_two (X - C (u ^ 2) : ℝ[X]), mul_assoc]⟩

/-- Squaring each of the eight pairwise coprime linear factors still gives
pairwise coprime factors. Their product divides the optimizer. -/
theorem octic_square_dvd (z : Fin 33 → ℝ)
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100))
    (hF : ∀ r : RowIdx, evalFReal (unpack z) r = 0)
    (h : ℝ[X]) (he : ∀ x, (oddPoly h).eval x = Paper46Rows.value z x) :
    (octic z) ^ 2 ∣ h := by
  obtain ⟨_, hb, _⟩ := geometry_of_mem z hz
  rw [octic, ← Finset.prod_pow]
  apply Fintype.prod_dvd_of_coprime
  · intro i j hij
    exact (pairwise_coprime_X_sub_C (root_strictMono z hz).injective hij).pow
  · intro j
    let i := oddIndex j
    have hc : contact z i.castSucc = z (node i) := by
      simp only [contact, Fin.val_castSucc, dite_eq_left i.isLt]
    have ht : target i.castSucc = 0 := by
      have ho : i.castSucc.val % 2 ≠ 0 := by
        change (2 * j.val + 1) % 2 ≠ 0
        omega
      exact ite_eq_right ho
    have hv : (oddPoly h).eval (z (node i)) = 0 := by
      rw [he, ← hc, contact_of_zero z hF, ht]
    exact square_dvd_of_stationary (hb i).1 hv (stationary z h he hF i)

/-- The endpoint fixes the sign and normalization. Exhausting the degree
bound forces the quotient by the square to be constant. -/
theorem factorization (z : Fin 33 → ℝ)
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100))
    (hF : ∀ r : RowIdx, evalFReal (unpack z) r = 0)
    (h : ℝ[X]) (hd : h.natDegree ≤ 16)
    (he : ∀ x, (oddPoly h).eval x = Paper46Rows.value z x) :
    h.natDegree = 16 ∧ ∃ c : ℝ, 0 < c ∧ h = C c * (octic z) ^ 2 ∧
      c * ((octic z).eval 1) ^ 2 = 1 := by
  have hend : h.eval 1 = 1 := by
    have ha := (he _).trans (contact_of_zero z hF (Fin.last 16))
    norm_num [contact, target, oddPoly_eval] at ha
    exact ha
  have hn : h ≠ 0 := by
    intro hzero
    rw [hzero, eval_zero] at hend
    exact zero_ne_one hend
  obtain ⟨q, hq⟩ := octic_square_dvd z hz hF h he
  have hnq : (octic z) ^ 2 * q ≠ 0 := by rw [← hq]; exact hn
  have hdeg : h.natDegree = 16 + q.natDegree := by
    rw [hq, natDegree_mul (left_ne_zero_of_mul hnq) (right_ne_zero_of_mul hnq),
      natDegree_pow, octic_degree, show 2 * 8 = 16 by rfl]
  have hqdeg : q.natDegree = 0 := by omega
  have hf : h = C (q.coeff 0) * (octic z) ^ 2 := by
    calc
      h = (octic z) ^ 2 * q := hq
      _ = q * (octic z) ^ 2 := mul_comm _ _
      _ = C (q.coeff 0) * (octic z) ^ 2 :=
        congrArg (fun p => p * (octic z) ^ 2) (eq_C_of_natDegree_eq_zero hqdeg)
  rw [hf, eval_mul, eval_C, eval_pow] at hend
  refine ⟨by omega, q.coeff 0, ?_, hf, hend⟩
  exact pos_of_mul_pos_left (show 0 < q.coeff 0 * ((octic z).eval 1) ^ 2 by
    rw [hend]
    exact zero_lt_one) (sq_nonneg _)

end

/-- Interval for the squared node of a zero contact, at the common scale D. -/
def rootBox (j : Fin 8) : DyadicIV :=
  let u := cube scaledCenter radiusNum (node (oddIndex j))
  DyadicIV.mul D u u

/-- Coefficient intervals after multiplying by the linear factor X − u. -/
def step (u : DyadicIV) (a : ℕ → DyadicIV) : ℕ → DyadicIV
  | 0 => DyadicIV.sub (DyadicIV.fromInt D 0) (DyadicIV.mul D (a 0) u)
  | k + 1 => DyadicIV.sub (a k) (DyadicIV.mul D (a (k + 1)) u)

/-- Vieta recurrence in ascending powers. The first eight steps multiply
by the eight factors X - y in the order of the zero contacts. -/
def coeffBox : ℕ → ℕ → DyadicIV
  | 0 => fun k => if k = 0 then DyadicIV.fromInt D 1 else DyadicIV.fromInt D 0
  | n + 1 => step (rootBox (Fin.ofNat 8 n)) (coeffBox n)

noncomputable section

theorem rootBox_mem (z : Fin 33 → ℝ)
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100))
    (j : Fin 8) : DyadicIV.Mem D (rootBox j) (root z j) := by
  rw [← radius_eq] at hz
  have hx := cube_mem D_pos radiusNum_nonneg scaledCenter hz (node (oddIndex j))
  rw [root, pow_two]
  exact DyadicIV.mul_mem D D_pos _ _ _ _ hx hx

private theorem prefix_mem (z : Fin 33 → ℝ)
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100))
    (n : ℕ) (k : ℕ) :
    DyadicIV.Mem D (coeffBox n k)
      ((∏ j : Fin n, (X - C (root z (Fin.ofNat 8 j.val)))).coeff k) := by
  have hz0 : DyadicIV.Mem D (DyadicIV.fromInt D 0) (0 : ℝ) := by
    simpa only [Int.cast_zero] using DyadicIV.fromInt_mem D 0
  induction n generalizing k with
  | zero =>
    rw [Fin.prod_univ_zero, coeff_one, coeffBox]
    by_cases hk : k = 0
    · simpa only [ite_eq_left hk, Int.cast_one] using DyadicIV.fromInt_mem D 1
    · simp only [ite_eq_right hk]
      exact hz0
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, coeffBox]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hm (i : ℕ) := DyadicIV.mul_mem D D_pos _ _ _ _ (ih i)
      (rootBox_mem z hz (Fin.ofNat 8 n))
    cases k with
    | zero =>
      rw [mul_sub, coeff_sub, coeff_mul_X_zero, coeff_mul_C, step]
      exact DyadicIV.sub_mem D _ _ _ _ hz0 (hm 0)
    | succ k =>
      rw [coeff_mul_X_sub_C, step]
      exact DyadicIV.sub_mem D _ _ _ _ (ih k) (hm (k + 1))

theorem coeffBox_mem (z : Fin 33 → ℝ)
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100))
    (k : ℕ) : DyadicIV.Mem D (coeffBox 8 k) ((octic z).coeff k) := by
  simpa only [Fin.ofNat_val_eq_self, octic] using prefix_mem z hz 8 k

private theorem strict_enclosure {u : DyadicIV} {x : ℝ} (h : DyadicIV.Mem D u x) (m : ℤ)
    (hl : (m - 1) * D < u.lo * 10000000) (hr : u.hi * 10000000 < (m + 1) * D) :
    |x - (m : ℝ) / 10000000| < (1 : ℝ) / 10000000 := by
  have hd : (0 : ℝ) < D := by exact_mod_cast D_pos
  have hp : (0 : ℝ) < 10000000 := by norm_num
  have h₁ : ((m : ℝ) - 1) / 10000000 < (u.lo : ℝ) / D := by
    rw [div_lt_div_iff₀ hp hd]
    exact_mod_cast hl
  have h₂ : (u.hi : ℝ) / D < ((m : ℝ) + 1) / 10000000 := by
    rw [div_lt_div_iff₀ hd hp]
    exact_mod_cast hr
  obtain ⟨hlx, hxr⟩ := (DyadicIV.mem_iff_div D D_pos u x).mp h
  exact abs_lt.mpr ⟨by linarith only [h₁, hlx], by linarith only [h₂, hxr]⟩

/-- Strict inclusion in all five rational intervals used by the obstruction. -/
theorem coefficient_bounds (z : Fin 33 → ℝ)
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100)) :
    |(octic z).coeff 7 - (-41311293 / 10000000 : ℝ)| < (1 : ℝ) / 10000000 ∧
    |(octic z).coeff 6 - (69847269 / 10000000 : ℝ)| < (1 : ℝ) / 10000000 ∧
    |(octic z).coeff 5 - (-62140117 / 10000000 : ℝ)| < (1 : ℝ) / 10000000 ∧
    |(octic z).coeff 4 - (31107451 / 10000000 : ℝ)| < (1 : ℝ) / 10000000 ∧
    |(octic z).coeff 3 - (-8671501 / 10000000 : ℝ)| < (1 : ℝ) / 10000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Int.cast_neg, Int.cast_ofNat] using
      strict_enclosure (coeffBox_mem z hz 7) (-41311293) (by decide +kernel) (by decide +kernel)
  · simpa only [Int.cast_ofNat] using
      strict_enclosure (coeffBox_mem z hz 6) 69847269 (by decide +kernel) (by decide +kernel)
  · simpa only [Int.cast_neg, Int.cast_ofNat] using
      strict_enclosure (coeffBox_mem z hz 5) (-62140117) (by decide +kernel) (by decide +kernel)
  · simpa only [Int.cast_ofNat] using
      strict_enclosure (coeffBox_mem z hz 4) 31107451 (by decide +kernel) (by decide +kernel)
  · simpa only [Int.cast_neg, Int.cast_ofNat] using
      strict_enclosure (coeffBox_mem z hz 3) (-8671501) (by decide +kernel) (by decide +kernel)

/-- The coefficient expression forced to vanish by a canonical quartic square. -/
def delta3 (Q : ℝ[X]) : ℝ :=
  (128 * Q.coeff 3 - 64 * Q.coeff 4 * Q.coeff 7 - 64 * Q.coeff 5 * Q.coeff 6 +
    48 * Q.coeff 5 * Q.coeff 7 ^ 2 + 48 * Q.coeff 6 ^ 2 * Q.coeff 7 -
    40 * Q.coeff 6 * Q.coeff 7 ^ 3 + 7 * Q.coeff 7 ^ 5) / 128

private def numeratorBox : DyadicIV :=
  DyadicIV.add
    (DyadicIV.sub
      (DyadicIV.add
        (DyadicIV.add
          (DyadicIV.sub
            (DyadicIV.sub
              (DyadicIV.scaleInt (coeffBox 8 3) 128)
              (DyadicIV.scaleInt (DyadicIV.mul D (coeffBox 8 4) (coeffBox 8 7)) 64))
            (DyadicIV.scaleInt (DyadicIV.mul D (coeffBox 8 5) (coeffBox 8 6)) 64))
          (DyadicIV.scaleInt (DyadicIV.mul D (coeffBox 8 5) (DyadicIV.mul D (coeffBox 8 7)
              (coeffBox 8 7))) 48))
        (DyadicIV.scaleInt (DyadicIV.mul D (DyadicIV.mul D (coeffBox 8 6) (coeffBox 8 6))
              (coeffBox 8 7)) 48))
      (DyadicIV.scaleInt (DyadicIV.mul D (coeffBox 8 6) (DyadicIV.mul D (DyadicIV.mul D
              (coeffBox 8 7) (coeffBox 8 7)) (coeffBox 8 7))) 40))
    (DyadicIV.scaleInt (DyadicIV.mul D (DyadicIV.mul D (DyadicIV.mul D (coeffBox 8 7)
              (coeffBox 8 7)) (DyadicIV.mul D (coeffBox 8 7) (coeffBox 8 7))) (coeffBox 8 7)) 7)

private theorem mem_of_eq {u : DyadicIV} {x y : ℝ}
    (h : DyadicIV.Mem D u x) (hxy : x = y) : DyadicIV.Mem D u y := hxy ▸ h

private theorem numerator_mem (z : Fin 33 → ℝ)
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100)) :
    DyadicIV.Mem D numeratorBox (128 * delta3 (octic z)) := by
  have hc := coeffBox_mem z hz
  have hm := DyadicIV.add_mem D _ _ _ _
      (DyadicIV.sub_mem D _ _ _ _
        (DyadicIV.add_mem D _ _ _ _
          (DyadicIV.add_mem D _ _ _ _
            (DyadicIV.sub_mem D _ _ _ _
              (DyadicIV.sub_mem D _ _ _ _
                (DyadicIV.scaleInt_mem D _ 128 _ (hc 3))
                (DyadicIV.scaleInt_mem D _ 64 _ (DyadicIV.mul_mem D D_pos _ _ _ _ (hc 4) (hc 7))))
              (DyadicIV.scaleInt_mem D _ 64 _ (DyadicIV.mul_mem D D_pos _ _ _ _ (hc 5) (hc 6))))
            (DyadicIV.scaleInt_mem D _ 48 _ (DyadicIV.mul_mem D D_pos _ _ _ _ (hc 5)
              (DyadicIV.mul_mem D D_pos _ _ _ _ (hc 7) (hc 7)))))
          (DyadicIV.scaleInt_mem D _ 48 _ (DyadicIV.mul_mem D D_pos _ _ _ _
              (DyadicIV.mul_mem D D_pos _ _ _ _ (hc 6) (hc 6)) (hc 7))))
        (DyadicIV.scaleInt_mem D _ 40 _ (DyadicIV.mul_mem D D_pos _ _ _ _ (hc 6)
              (DyadicIV.mul_mem D D_pos _ _ _ _ (DyadicIV.mul_mem D D_pos _ _ _ _ (hc 7)
              (hc 7)) (hc 7)))))
      (DyadicIV.scaleInt_mem D _ 7 _ (DyadicIV.mul_mem D D_pos _ _ _ _
              (DyadicIV.mul_mem D D_pos _ _ _ _ (DyadicIV.mul_mem D D_pos _ _ _ _ (hc 7)
              (hc 7)) (DyadicIV.mul_mem D D_pos _ _ _ _ (hc 7) (hc 7))) (hc 7)))
  refine mem_of_eq hm ?_
  simp only [Int.cast_ofNat, delta3]
  ring

/-- The narrow interval is obtained from the witness itself. -/
theorem delta3_bounds (z : Fin 33 → ℝ)
    (hz : z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100)) :
    (629122 : ℝ) / 10000000000 < delta3 (octic z) ∧
      delta3 (octic z) < (629124 : ℝ) / 10000000000 := by
  have hl : 629122 * 128 * D < numeratorBox.lo * 10000000000 := by decide +kernel
  have hr : numeratorBox.hi * 10000000000 < 629124 * 128 * D := by decide +kernel
  have hd : (0 : ℝ) < D := by exact_mod_cast D_pos
  have hp : (0 : ℝ) < 10000000000 := by norm_num
  have h₁ : (629122 * 128 : ℝ) / 10000000000 < (numeratorBox.lo : ℝ) / D := by
    rw [div_lt_div_iff₀ hp hd]
    exact_mod_cast hl
  have h₂ : (numeratorBox.hi : ℝ) / D < (629124 * 128 : ℝ) / 10000000000 := by
    rw [div_lt_div_iff₀ hd hp]
    exact_mod_cast hr
  obtain ⟨hlx, hxr⟩ := (DyadicIV.mem_iff_div D D_pos _ _).mp (numerator_mem z hz)
  exact ⟨by linarith only [h₁, hlx], by linarith only [h₂, hxr]⟩

/-- The unique optimizer is a positive multiple of a monic octic square
whose five highest nonleading coefficients violate the vanishing identity. -/
theorem optimality_with_obstruction :
    ∃ (z : Fin 33 → ℝ) (h : ℝ[X]) (c : ℝ),
      z ∈ Metric.closedBall (center D scaledCenter) (1 / (2 : ℝ) ^ 100) ∧
      (∀ r : RowIdx, evalFReal (unpack z) r = 0) ∧
      (∀ x, (oddPoly h).eval x = Paper46Rows.value z x) ∧
      admissible h ∧ h.natDegree = 16 ∧ 0 < c ∧ h = C c * (octic z) ^ 2 ∧
      (octic z).Monic ∧ (octic z).natDegree = 8 ∧ 0 < delta3 (octic z) ∧
      ∀ g : ℝ[X], admissible g →
        (derivative (oddPoly g)).eval 0 ≤ (derivative (oddPoly h)).eval 0 ∧
        ((derivative (oddPoly g)).eval 0 = (derivative (oddPoly h)).eval 0 → g = h) := by
  obtain ⟨z, h, hz, hF, he, ha, ho⟩ := Paper46Defect.optimality
  obtain ⟨hd, c, hc, hf, _⟩ := factorization z hz hF h ha.1 he
  exact ⟨z, h, c, hz, hF, he, ha, hd, hc, hf, octic_monic z, octic_degree z,
    lt_trans (show (0 : ℝ) < 629122 / 10000000000 by norm_num) (delta3_bounds z hz).1, ho⟩

end
end Paper46Factor

end

end Papers.other_five_squarings
