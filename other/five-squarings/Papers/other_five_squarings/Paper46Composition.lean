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

public import Papers.other_five_squarings.Paper46Factor
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Order.Interval.Set.Infinite

namespace Papers.other_five_squarings

@[expose] public section

/-!
Four writes to two polynomial buffers. The first state contains X and
an arbitrary affine polynomial, which includes the unused zero buffer.
After each write the new buffer is listed first and the retained one
second. Both choices of write destination are allowed at every step.
-/

namespace Paper46Composition

open Polynomial Paper46Rows Paper46Factor

noncomputable section

/-- An affine function of the two buffer values, with arbitrary real coefficients. -/
def Affine (u v p : ℝ[X]) : Prop :=
  ∃ a b c : ℝ, p = C a * u + (C b * v + C c)

/-- Arbitrary affine inputs before squaring and arbitrary affine addends. -/
def SquareStep (u v p : ℝ[X]) : Prop :=
  ∃ (a : ℝ) (s t : ℝ[X]), Affine u v s ∧ Affine u v t ∧ p = C a * s ^ 2 + t

/-- In a two-buffer update the surviving buffer w is one of the old pair. -/
def ExtendedWrite (u v p w : ℝ[X]) : Prop :=
  SquareStep u v p ∧ (w = u ∨ w = v)

/-- With non-aliasing, both multiplicands must be the surviving buffer.
The affine addend can use either of the two original buffers. -/
def PolarWrite (u v p w : ℝ[X]) : Prop :=
  (w = u ∨ w = v) ∧ ∃ (a b c : ℝ) (t : ℝ[X]),
    (t = u ∨ t = v) ∧ p = C a * (w * w) + (C b * t + C c)

/-- Four consecutive writes. The output is the fourth written buffer. -/
def FourWrites (write : ℝ[X] → ℝ[X] → ℝ[X] → ℝ[X] → Prop) (h : ℝ[X]) : Prop :=
  ∃ v p₁ w₁ p₂ w₂ p₃ w₃ w₄ : ℝ[X], v.natDegree ≤ 1 ∧
    write X v p₁ w₁ ∧ write p₁ w₁ p₂ w₂ ∧ write p₂ w₂ p₃ w₃ ∧ write p₃ w₃ h w₄

theorem extended_of_polar {u v p w : ℝ[X]} (h : PolarWrite u v p w) :
    ExtendedWrite u v p w := by
  obtain ⟨hw, a, b, c, t, ht, hp⟩ := h
  refine ⟨⟨a, w, C b * t + C c, ?_, ?_, ?_⟩, hw⟩
  · rcases hw with he | he
    · exact ⟨1, 0, 0, by simp [he]⟩
    · exact ⟨0, 1, 0, by simp [he]⟩
  · rcases ht with he | he
    · exact ⟨b, 0, c, by simp [he]⟩
    · exact ⟨0, b, c, by simp [he]⟩
  · rw [hp, pow_two]

theorem extended_four_of_polar {h : ℝ[X]} (hp : FourWrites PolarWrite h) :
    FourWrites ExtendedWrite h := by
  obtain ⟨v, p₁, w₁, p₂, w₂, p₃, w₃, w₄, hv, h₁, h₂, h₃, h₄⟩ := hp
  exact ⟨v, p₁, w₁, p₂, w₂, p₃, w₃, w₄, hv, extended_of_polar h₁,
    extended_of_polar h₂, extended_of_polar h₃, extended_of_polar h₄⟩

private theorem low_degree {v : ℝ[X]} {n : ℕ} (hv : v.natDegree ≤ n) (b c : ℝ) :
    (C b * v + C c).natDegree ≤ n :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hv)
    (by rw [natDegree_C]; exact Nat.zero_le _)

private theorem affine_degree {u v p : ℝ[X]} {n : ℕ} (h : Affine u v p)
    (hu : u.natDegree ≤ n) (hv : v.natDegree ≤ n) : p.natDegree ≤ n := by
  obtain ⟨a, b, c, hp⟩ := h
  rw [hp]
  exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hu) (low_degree hv b c)

/-- The retained buffer stays below the old degree bound. -/
theorem degrees_after_write {u v p w : ℝ[X]} {n : ℕ} (h : ExtendedWrite u v p w)
    (hu : u.natDegree ≤ n) (hv : v.natDegree ≤ n) :
    p.natDegree ≤ 2 * n ∧ w.natDegree ≤ n := by
  obtain ⟨⟨a, s, t, hs, ht, hp⟩, hw⟩ := h
  constructor
  · rw [hp]
    refine natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans ?_)
      ((affine_degree ht hu hv).trans (by omega))
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left _ (affine_degree hs hu hv)
  · rcases hw with he | he
    · exact he.symm ▸ hu
    · exact he.symm ▸ hv

/-- Evaluating an affine function of the two resulting buffers can be
absorbed into the write itself, for either retained buffer. -/
theorem absorb_affine {u v p w q : ℝ[X]} (h : ExtendedWrite u v p w)
    (hq : Affine p w q) : SquareStep u v q := by
  obtain ⟨⟨a, s, t, hs, ⟨b, d, e, ht⟩, hp⟩, hw⟩ := h
  obtain ⟨x, y, z, he⟩ := hq
  refine ⟨x * a, s, C x * t + (C y * w + C z), hs, ?_, ?_⟩
  · rcases hw with hwu | hwv
    · refine ⟨x * b + y, x * d, x * e + z, ?_⟩
      rw [ht, hwu]
      simp only [C_add, C_mul]
      ring
    · refine ⟨x * b, x * d + y, x * e + z, ?_⟩
      rw [ht, hwv]
      simp only [C_add, C_mul]
      ring
  · rw [he, hp, C_mul]
    ring

/-- At full degree the pre-square expression must have the full input
degree. Its scalar multiplier cannot vanish. -/
private theorem full_input {n : ℕ} (hn : 0 < n) {a : ℝ} {s t : ℝ[X]}
    (hs : s.natDegree ≤ n) (ht : t.natDegree ≤ n)
    (hd : (C a * s ^ 2 + t).natDegree = 2 * n) :
    a ≠ 0 ∧ s.natDegree = n := by
  constructor
  · intro ha
    rw [ha, C_0, zero_mul, zero_add] at hd
    omega
  · have hle : (C a * s ^ 2 + t).natDegree ≤ max (2 * s.natDegree) n :=
      natDegree_add_le_of_le
        ((natDegree_C_mul_le _ _).trans (natDegree_pow s 2).le) ht
    omega

private theorem sub_degree {u v : ℝ[X]} {n : ℕ} (hu : u.natDegree ≤ n)
    (hv : v.natDegree ≤ n) : (u - v).natDegree ≤ n :=
  (natDegree_sub_le _ _).trans (max_le hu hv)

/-- Completing the square absorbs the high buffer's linear addend. The
remaining terms have degree at most that of the low buffer's bound. -/
private theorem complete_square {u v p : ℝ[X]} {n d : ℕ}
    (hu : u.natDegree ≤ n) (hv : v.natDegree ≤ d) (hd : d < n)
    (h : SquareStep u v p) (hp : p.natDegree = 2 * n) :
    ∃ (a : ℝ) (m r : ℝ[X]), Affine u v m ∧ m.natDegree = n ∧
      r.natDegree ≤ d ∧ p = C a * m ^ 2 + r := by
  obtain ⟨a, s, t, hs, ht, he⟩ := h
  have hn : 0 < n := by omega
  have hsle := affine_degree hs hu (hv.trans hd.le)
  have htle := affine_degree ht hu (hv.trans hd.le)
  rw [he] at hp
  obtain ⟨ha, hsn⟩ := full_input hn hsle htle hp
  obtain ⟨α, β, γ, hα⟩ := hs
  obtain ⟨b, f, g, hb⟩ := ht
  have hlow := low_degree hv β γ
  have hα₀ : α ≠ 0 := by
    intro heq
    rw [hα, heq, C_0, zero_mul, zero_add] at hsn
    omega
  let k := b / (2 * a * α)
  have hk : b = k * (2 * a * α) :=
    (div_mul_cancel₀ b (mul_ne_zero (mul_ne_zero two_ne_zero ha) hα₀)).symm
  let r := (C f * v + C g) - C (2 * a * k) * (C β * v + C γ) - C (a * k ^ 2)
  refine ⟨a, s + C k, r, ?_, ?_, ?_, ?_⟩
  · refine ⟨α, β, γ + k, ?_⟩
    rw [hα, C_add]
    ring
  · have hkn : (C k).natDegree < s.natDegree := by rw [natDegree_C, hsn]; exact hn
    exact (natDegree_add_eq_left_of_natDegree_lt hkn).trans hsn
  · exact sub_degree (sub_degree (low_degree hv f g)
      ((natDegree_C_mul_le _ _).trans hlow)) (by rw [natDegree_C]; exact Nat.zero_le _)
  · dsimp only [r]
    rw [he, hb, hα, hk]
    simp only [C_mul, C_pow, C_ofNat]
    ring

/-- At the third and fourth writes, normalize the shifted square to a
monic polynomial while preserving its affine dependence on both inputs. -/
theorem normal_form {u v p : ℝ[X]} {n d : ℕ}
    (hu : u.natDegree ≤ n) (hv : v.natDegree ≤ d) (hd : d < n)
    (h : SquareStep u v p) (hp : p.natDegree = 2 * n) :
    ∃ (a : ℝ) (f r : ℝ[X]), Affine u v f ∧ f.Monic ∧ f.natDegree = n ∧
      r.natDegree ≤ d ∧ p = C a * f ^ 2 + r := by
  obtain ⟨a, m, r, hm, hmn, hr, he⟩ := complete_square hu hv hd h hp
  have hm₀ : m ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  let l := m.leadingCoeff
  have hl : l ≠ 0 := leadingCoeff_ne_zero.mpr hm₀
  let f := m * C l⁻¹
  have recover : C l * f = m := by
    dsimp only [f]
    rw [mul_left_comm, ← C_mul, mul_inv_cancel₀ hl, C_1, mul_one]
  refine ⟨a * l ^ 2, f, r, ?_, monic_mul_leadingCoeff_inv hm₀,
    (natDegree_mul_leadingCoeff_inv m hm₀).trans hmn, hr, ?_⟩
  · obtain ⟨x, y, z, hxyz⟩ := hm
    refine ⟨x * l⁻¹, y * l⁻¹, z * l⁻¹, ?_⟩
    dsimp only [f]
    rw [hxyz]
    simp only [C_mul]
    ring
  · calc
      p = C a * m ^ 2 + r := he
      _ = C a * (C l * f) ^ 2 + r := by rw [recover]
      _ = C (a * l ^ 2) * f ^ 2 + r := by rw [C_mul, C_pow, mul_pow, mul_assoc]

private theorem top {f : ℝ[X]} {n : ℕ} (hf : f.Monic) (hd : f.natDegree = n) :
    f.coeff n = 1 := by rw [← hd]; exact hf.coeff_natDegree

private theorem top_of_square {f r : ℝ[X]} {n : ℕ} (a : ℝ)
    (hf : f.Monic) (hd : f.natDegree = n) (hr : r.natDegree < 2 * n) :
    (C a * f ^ 2 + r).coeff (2 * n) = a := by
  have ht : (f ^ 2).coeff (2 * n) = 1 :=
    top (hf.pow 2) (by rw [natDegree_pow, hd])
  rw [coeff_add, coeff_eq_zero_of_natDegree_lt hr, add_zero, coeff_C_mul, ht, mul_one]

/-- A nonzero scalar times a monic octic square determines the monic
octic uniquely even if the second expression has a quartic remainder. -/
theorem octic_uniqueness {Q f r : ℝ[X]} {a c : ℝ}
    (hQ : Q.Monic) (hQd : Q.natDegree = 8) (hf : f.Monic) (hfd : f.natDegree = 8)
    (hc : 0 < c) (hr : r.natDegree ≤ 4)
    (he : C c * Q ^ 2 = C a * f ^ 2 + r) :
    a = c ∧ f = Q ∧ r = 0 := by
  have ht : (Q ^ 2).coeff (2 * 8) = 1 :=
    top (hQ.pow 2) (by rw [natDegree_pow, hQd])
  have hac : a = c := by
    calc
      a = (C a * f ^ 2 + r).coeff (2 * 8) :=
        (top_of_square a hf hfd (show r.natDegree < 2 * 8 by omega)).symm
      _ = (C c * Q ^ 2).coeff (2 * 8) := by rw [he]
      _ = c := by rw [coeff_C_mul, ht, mul_one]
  rw [hac] at he
  have hr' : r = C c * ((Q - f) * (Q + f)) := by
    calc
      r = C c * Q ^ 2 - C c * f ^ 2 := by rw [he]; ring
      _ = C c * ((Q - f) * (Q + f)) := by ring
  have hsum : 8 ≤ (Q + f).natDegree := by
    apply le_natDegree_of_ne_zero
    rw [coeff_add, top hQ hQd, top hf hfd]
    norm_num
  have hne : Q + f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have heq : Q = f := by
    by_contra hn
    rw [hr', natDegree_C_mul hc.ne', natDegree_mul (sub_ne_zero.mpr hn) hne] at hr
    omega
  exact ⟨hac, heq.symm, by rw [hr', heq, sub_self, zero_mul, mul_zero]⟩

/-- The four arbitrary updates force a monic quartic square plus a remainder
of degree at most two. Neither a degree schedule nor a buffer order is assumed. -/
theorem quartic_decomposition {Q : ℝ[X]} {c : ℝ} (hc : 0 < c)
    (hQ : Q.Monic) (hQd : Q.natDegree = 8)
    (hw : FourWrites ExtendedWrite (C c * Q ^ 2)) :
    ∃ B R : ℝ[X], B.Monic ∧ B.natDegree = 4 ∧ R.natDegree ≤ 2 ∧ Q = B ^ 2 + R := by
  obtain ⟨v, p₁, w₁, p₂, w₂, p₃, w₃, w₄, hv, h₁, h₂, h₃, h₄⟩ := hw
  obtain ⟨hp₁, hw₁⟩ := degrees_after_write h₁ natDegree_X_le hv
  obtain ⟨hp₂, hw₂⟩ := degrees_after_write h₂ hp₁ (hw₁.trans (by decide))
  obtain ⟨hp₃, hw₃⟩ := degrees_after_write h₃ hp₂ (hw₂.trans (by decide))
  have hd : (C c * Q ^ 2).natDegree = 2 * 8 := by
    rw [natDegree_C_mul hc.ne', natDegree_pow, hQd]
  obtain ⟨a, f, r, haff, hf, hfd, hr, he⟩ :=
    normal_form (n := 8) (d := 4) hp₃ hw₃ (by decide) h₄.1 hd
  obtain ⟨_, hfQ, _⟩ := octic_uniqueness hQ hQd hf hfd hc hr he
  rw [hfQ] at haff
  obtain ⟨b, B, R, _, hB, hBd, hR, heQ⟩ :=
    normal_form (n := 4) (d := 2) hp₂ hw₂ (by decide) (absorb_affine h₃ haff) hQd
  have hb : b = 1 := by
    calc
      b = (C b * B ^ 2 + R).coeff (2 * 4) :=
        (top_of_square b hB hBd (show R.natDegree < 2 * 4 by omega)).symm
      _ = Q.coeff 8 := by rw [heQ]
      _ = 1 := top hQ hQd
  rw [hb, C_1, one_mul] at heQ
  exact ⟨B, R, hB, hBd, hR, heQ⟩

/-- The five convolution coefficients of a monic quartic square have
one polynomial relation, unaffected by a quadratic remainder. -/
theorem delta3_vanishes {Q B R : ℝ[X]} (hB : B.Monic) (hBd : B.natDegree = 4)
    (hR : R.natDegree ≤ 2) (he : Q = B ^ 2 + R) : delta3 Q = 0 := by
  have convolution (k : ℕ) (hk : 2 < k) :
      Q.coeff k = ∑ i ∈ Finset.range (k + 1), B.coeff i * B.coeff (k - i) := by
    rw [he, coeff_add, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR hk),
      add_zero, pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h4 : B.coeff 4 = 1 := top hB hBd
  have h5 : B.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h6 : B.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h7 : B.coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [delta3, convolution 3 (by decide), convolution 4 (by decide), convolution 5 (by decide),
    convolution 6 (by decide), convolution 7 (by decide)]
  norm_num [Finset.sum_range_succ, h4, h5, h6, h7]
  ring

/-- Universal necessary coefficient identity for a length-four squaring circuit. -/
theorem four_write_identity {Q : ℝ[X]} {c : ℝ} (hc : 0 < c)
    (hQ : Q.Monic) (hQd : Q.natDegree = 8)
    (hw : FourWrites ExtendedWrite (C c * Q ^ 2)) : delta3 Q = 0 := by
  obtain ⟨_, _, hB, hBd, hR, he⟩ := quartic_decomposition hc hQ hQd hw
  exact delta3_vanishes hB hBd hR he

/-- Membership of an odd map in the circuit family requires agreement on
the actual interval of singular values, including the endpoints. -/
def Realizable (write : ℝ[X] → ℝ[X] → ℝ[X] → ℝ[X] → Prop) (p : ℝ[X]) : Prop :=
  ∃ g : ℝ[X], FourWrites write g ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, (oddPoly g).eval x = p.eval x

theorem realizable_iff (write : ℝ[X] → ℝ[X] → ℝ[X] → ℝ[X] → Prop) (h : ℝ[X]) :
    Realizable write (oddPoly h) ↔ FourWrites write h := by
  constructor
  · rintro ⟨g, hg, he⟩
    have hp : oddPoly g = oddPoly h :=
      eq_of_infinite_eval_eq _ _
        ((Set.Icc_infinite (show (0 : ℝ) < 1 from zero_lt_one)).mono fun x hx => he x hx)
    unfold oddPoly at hp
    have hcomp : g.comp (X ^ 2) = h.comp (X ^ 2) := mul_left_cancel₀ X_ne_zero hp
    have hzero : (g - h).comp (X ^ 2) = 0 := by rw [sub_comp, hcomp, sub_self]
    have hdeg := congrArg natDegree hzero
    rw [natDegree_comp, natDegree_pow, natDegree_X, mul_one, natDegree_zero] at hdeg
    have hconst := eq_C_of_natDegree_eq_zero (p := g - h) (by omega)
    rw [hconst, C_comp] at hzero
    have hgh : g = h := sub_eq_zero.mp (hconst.trans hzero)
    exact hgh ▸ hg
  · intro hh
    exact ⟨h, hh, fun _ _ => rfl⟩

private theorem odd_degree {h : ℝ[X]} (hd : h.natDegree = 16) :
    (oddPoly h).natDegree = 33 := by
  have hn : (h.comp (X ^ 2)).natDegree = 32 := by
    rw [natDegree_comp, hd, natDegree_pow, natDegree_X]
  have hne : h.comp (X ^ 2) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [oddPoly, natDegree_mul X_ne_zero hne, natDegree_X, hn]

/-- The actual degree-33 maximizer is outside both four-write families.
Each individual admissible output has strictly smaller slope at zero. -/
theorem degree33_exclusion :
    ∃ (z : Fin 33 → ℝ) (h : ℝ[X]) (c : ℝ),
      z ∈ Metric.closedBall (Paper46Bridge.center Paper46Scalar.D Paper46Scalar.scaledCenter)
        (1 / (2 : ℝ) ^ 100) ∧
      (∀ r : Paper46System.RowIdx, Paper46System.evalFReal (Paper46Bridge.unpack z) r = 0) ∧
      (∀ x, (oddPoly h).eval x = Paper46Rows.value z x) ∧
      admissible h ∧ (oddPoly h).natDegree = 33 ∧
      0 < c ∧ h = C c * (octic z) ^ 2 ∧ 0 < delta3 (octic z) ∧
      ¬ Realizable ExtendedWrite (oddPoly h) ∧ ¬ Realizable PolarWrite (oddPoly h) ∧
      ∀ g : ℝ[X], admissible g →
        (derivative (oddPoly g)).eval 0 ≤ (derivative (oddPoly h)).eval 0 ∧
        ((derivative (oddPoly g)).eval 0 = (derivative (oddPoly h)).eval 0 → g = h) ∧
        (FourWrites ExtendedWrite g →
          (derivative (oddPoly g)).eval 0 < (derivative (oddPoly h)).eval 0) := by
  obtain ⟨z, h, c, hz, hF, he, ha, hd, hc, hf, hQ, hQd, hΔ, hopt⟩ :=
    optimality_with_obstruction
  have hex : ¬ FourWrites ExtendedWrite h := by
    intro hw
    rw [hf] at hw
    exact hΔ.ne' (four_write_identity hc hQ hQd hw)
  refine ⟨z, h, c, hz, hF, he, ha, odd_degree hd, hc, hf, hΔ,
    fun hr => hex ((realizable_iff _ _).mp hr),
    fun hr => hex (extended_four_of_polar ((realizable_iff _ _).mp hr)), ?_⟩
  intro g hg
  obtain ⟨hle, heq⟩ := hopt g hg
  refine ⟨hle, heq, fun hw => lt_of_le_of_ne hle ?_⟩
  intro hs
  exact hex (heq hs ▸ hw)

end
end Paper46Composition

end

end Papers.other_five_squarings
