/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.CertLowerColumn
public import Papers.quantum_learning_and_measurement.CertDegree

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Binary records and forward amplitudes
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Certification

variable {k l ω : Type} [Fintype k] [Fintype l] [Fintype ω]

/-- Two arbitrary factored test effects, restricted to the diagonal words. -/
structure DiagTest (k l ω : Type) where
  /-- `DiagTest.good` has type `ω → Col k`. -/
  good : ω → Col k
  /-- `DiagTest.bad` has type `ω → Col l`. -/
  bad : ω → Col l

/-- `wordAmp` is given by `∑ w, z ^ r w • A w`. -/
def wordAmp (A : ω → Col k) (r : ω → ℕ) (z : ℂ) : Col k :=
  ∑ w, z ^ r w • A w

/-- `DiagTest.coeff` is given by `pair (∑ u, T.good u) (T.good w) + pair (∑ u, T.bad u) (T.bad
w)`. -/
def DiagTest.coeff (T : DiagTest k l ω) (w : ω) : ℂ :=
  pair (∑ u, T.good u) (T.good w) + pair (∑ u, T.bad u) (T.bad w)

lemma pair_sum_right (A : ω → Col k) (x : Col k) :
    pair x (∑ w, A w) = ∑ w, pair x (A w) := by
  simp only [pair_sum,Matrix.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

lemma DiagTest.coeff_total (T : DiagTest k l ω)
    (h : weight (∑ u, T.good u) + weight (∑ u, T.bad u) = 1) :
    ∑ w, T.coeff w = 1 := by
  simp only [coeff,Finset.sum_add_distrib,← pair_sum_right,pair_self,← Complex.ofReal_add,h,
    Complex.ofReal_one]

/-- `overlap` is given by `pair a c + pair b e`. -/
def overlap (a : Col k) (b : Col l) (c : Col k) (e : Col l) : ℂ :=
  pair a c + pair b e

lemma overlap_le {a c : Col k} {b e : Col l} (h : weight a + weight b = 1)
    (h' : weight c + weight e = 1) :
    ‖overlap a b c e‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ((add_le_add (pair_cauchy _ _) (pair_cauchy _ _)).trans ?_)
  have H {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
      2 * Real.sqrt v * Real.sqrt w ≤ v + w := by
    nlinarith only [Real.sq_sqrt hv,Real.sq_sqrt hw, sq_nonneg (Real.sqrt v - Real.sqrt w)]
  linarith only [H (weight_nonneg a) (weight_nonneg c),
    H (weight_nonneg b) (weight_nonneg e), h, h']

lemma overlap_away {a c : Col k} {b e : Col l} (h : weight a + weight b = 1)
    (h' : weight c + weight e = 1) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 3)
    (hb : weight b ≤ η) (hc : weight c ≤ η) :
    ‖overlap a b c e‖ ≤ 2*Real.sqrt η * Real.sqrt (1-η) := by
  refine (norm_add_le _ _).trans ((add_le_add (pair_cauchy _ _) (pair_cauchy _ _)).trans ?_)
  have Hp : 0 < 1-η := by linarith
  have H {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
      2*Real.sqrt η * Real.sqrt (1-η) * (Real.sqrt v * Real.sqrt w)
        ≤ η*v + (1-η)*w := by
    have ht := sq_nonneg (Real.sqrt η * Real.sqrt v - Real.sqrt (1-η) * Real.sqrt w)
    rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hη.le,Real.sq_sqrt Hp.le,
      Real.sq_sqrt hv,Real.sq_sqrt hw] at ht
    linarith only [ht]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*Real.sqrt η * Real.sqrt (1-η))
  rw [← pow_two,mul_pow,mul_pow,Real.sq_sqrt hη.le,Real.sq_sqrt Hp.le]
  have hA := H (weight_nonneg a) (weight_nonneg c)
  have hB := H (weight_nonneg e) (weight_nonneg b)
  rw [show weight a = 1-weight b by linarith only [h]] at hA
  rw [show weight e = 1-weight c by linarith only [h']] at hB
  rw [show weight a = 1-weight b by linarith only [h],
      show weight e = 1-weight c by linarith only [h']]
  linarith only [hA,hB,mul_nonneg (show 0 ≤ 1-2*η by linarith)
    (show 0 ≤ 2*η-weight b-weight c by linarith only [hb,hc])]

lemma DiagTest.arc_overlap {ι : Type} (T : DiagTest k l ω) (r : ι → ω → ℕ)
    (i : ι) (z : ℂ) :
    arcValue T.coeff r i z = overlap (∑ w, T.good w) (∑ w, T.bad w)
       (wordAmp T.good (r i) z) (wordAmp T.bad (r i) z) := by
  simp only [arcValue,overlap,wordAmp,pair_sum_right,pair_scale,coeff,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- `errorLoss` is given by `-Real.log (2*Real.sqrt η * Real.sqrt (1-η))`. -/
def errorLoss (η : ℝ) : ℝ := -Real.log (2*Real.sqrt η * Real.sqrt (1-η))

lemma errorLoss_bounds {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 3) :
    0 < errorLoss η ∧ 2*Real.sqrt η * Real.sqrt (1-η) = Real.exp (-errorLoss η) := by
  have h1 : 0 < 1-η := by linarith
  have h2 : 0 < 2*Real.sqrt η*Real.sqrt (1-η) := by positivity
  have h3 : 2*Real.sqrt η*Real.sqrt (1-η) < 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [mul_pow,mul_pow,Real.sq_sqrt hη.le,Real.sq_sqrt h1.le]
    nlinarith [sq_pos_of_pos (show 0 < 1 - 2*η by linarith)]
  exact ⟨neg_pos.mpr (Real.log_neg h2 h3),by rw [errorLoss,neg_neg,Real.exp_log h2]⟩

/-- `DiagTest.valid` is given by `weight (wordAmp T.good r z) + weight (wordAmp T.bad r z) = 1`.
-/
def DiagTest.valid (T : DiagTest k l ω) (r : ω → ℕ) (z : ℂ) : Prop :=
  weight (wordAmp T.good r z) + weight (wordAmp T.bad r z) = 1

theorem DiagTest.budget {ι : Type} [Fintype ι]
    {n : ℕ} (T : DiagTest k l ω) {r : ι → ω → ℕ}
    (hr : ∀ w, ∑ i, r i w = n) {s u η : ℝ} (hs : 0 < s) (hu : 3 * u ^ 2 ≤ s ^ 2 * (1 - u ^ 2))
    (hη : 0 < η) (hη' : η ≤ 1 / 3)
    (h0 : weight (∑ w, T.good w) + weight (∑ w, T.bad w) = 1)
    (hn : weight (∑ w, T.bad w) ≤ η)
    (hv : ∀ i z, ‖z‖ = 1 → T.valid (r i) z)
    (ha : ∀ i z, ‖z‖ = 1 → 2 * u ≤ ‖1 - z‖ → weight (wordAmp T.good (r i) z) ≤ η) :
    (Fintype.card ι:ℝ)*errorLoss η/(6*s) ≤ n := by
  obtain ⟨hp,he⟩ := errorLoss_bounds hη hη'
  refine forward_budget hr (T.coeff_total h0) hs hu hp.le ?_ ?_
  · intro i z hz
    rw [T.arc_overlap]
    exact overlap_le h0 (hv i z hz)
  intro i z hz h
  rw [T.arc_overlap,← he]
  exact overlap_away h0 (hv i z hz) hη hη' hn (ha i z hz h)

/-- Product normalization implies the weaker validity conditions here.
Only one marked coordinate and an unknown phase on the indicated arc
are needed for the lower bound. -/
theorem forward_certification {ι : Type} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (T : DiagTest k l (Fin n → ι))
    {u η : ℝ} (hu : 0 < u) (hc : u ≤ 1 / 2) (hη : 0 < η) (hη' : η ≤ 1 / 3)
    (h0 : weight (∑ w, T.good w) + weight (∑ w, T.bad w) = 1)
    (hn : weight (∑ w, T.bad w) ≤ η)
    (hv : ∀ i z, ‖z‖ = 1 → T.valid (visits i) z)
    (ha : ∀ i z, ‖z‖ = 1 → 2 * u ≤ ‖1 - z‖ → weight (wordAmp T.good (visits i) z) ≤ η) :
    (Fintype.card ι:ℝ)*errorLoss η/(12*u) ≤ n := by
  rw [show 12*u = 6*(2*u) by ring]
  refine T.budget visit_count (by positivity) ?_ hη hη' h0 hn hv ha
  have he : 0 ≤ (1-4*u^2)*u^2 := mul_nonneg (by nlinarith only [hu,hc]) (sq_nonneg _)
  linarith only [he]

end Phase.Certification




end

end Papers.quantum_learning_and_measurement
