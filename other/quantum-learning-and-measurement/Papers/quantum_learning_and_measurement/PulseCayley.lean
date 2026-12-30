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

public import Papers.quantum_learning_and_measurement.PulseCost
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Moving a rational matrix from the disk to the frequency axis

A common polynomial denominator can have smaller degree than the numerator.
Homogenizing both to the same degree counts the poles at infinity of the
disk chart. The frequency denominator has full degree because the disk
denominator is nonzero at one. All its roots lie strictly above the axis.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Polynomial Filter Topology
open Complex (I)
open scoped InnerProductSpace

/-- `chart` is given by `(y + I * κ) / (y - I * κ)`. -/
def chart (κ : ℝ) (y : ℂ) : ℂ := (y + I * κ) / (y - I * κ)

theorem chart_real (κ x : ℝ) : chart κ x = cayley κ x := rfl

theorem chart_real_norm {κ : ℝ} (hκ : 0 < κ) (x : ℝ) : ‖chart κ x‖ = 1 := by
  have h : ‖chart κ x‖ ^ 2 = 1 := (Complex.sq_norm _).trans (phase_normSq hκ x)
  nlinarith [norm_nonneg (chart κ x)]

theorem chart_den_ne {κ : ℝ} (hκ : 0 < κ) {y : ℂ} (hy : y.im ≤ 0) :
    y - I * κ ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h, Complex.I_mul_im, Complex.ofReal_re] at hy
  exact hκ.not_ge hy

theorem chart_closed {κ : ℝ} (hκ : 0 < κ) {y : ℂ} (hy : y.im ≤ 0) :
    ‖chart κ y‖ ≤ 1 := by
  rw [chart, norm_div, div_le_one (norm_pos_iff.mpr (chart_den_ne hκ hy))]
  have e : ‖y + I * κ‖ ^ 2 ≤ ‖y - I * κ‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.I_mul_re, Complex.I_mul_im,
      Complex.ofReal_im, Complex.ofReal_re]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hy hκ.le]
  nlinarith [norm_nonneg (y - I * κ)]

/-- `pullTerm` is given by `(X + C d) ^ j * (X - C d) ^ (n - j)`. -/
def pullTerm (d : ℂ) (n j : ℕ) : ℂ[X] := (X + C d) ^ j * (X - C d) ^ (n - j)

lemma pullTerm_deg (d : ℂ) {n j : ℕ} (h : j ≤ n) : (pullTerm d n j).natDegree = n := by
  rw [pullTerm, natDegree_mul ((monic_X_add_C d).pow j).ne_zero
    ((monic_X_sub_C d).pow (n-j)).ne_zero, natDegree_pow, natDegree_pow,
    natDegree_X_add_C, natDegree_X_sub_C, mul_one, mul_one, Nat.add_sub_of_le h]

lemma pullTerm_top (d : ℂ) {n j : ℕ} (h : j ≤ n) : (pullTerm d n j).coeff n = 1 := by
  have hm : (pullTerm d n j).Monic :=
    ((monic_X_add_C _).pow _).mul ((monic_X_sub_C _).pow _)
  simpa only [pullTerm_deg d h] using hm.coeff_natDegree

/-- Homogeneous pullback along the Cayley chart. -/
def pullPoly (κ : ℝ) (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), C (p.coeff j) * pullTerm (I * κ) n j

lemma pullPoly_degree (κ : ℝ) (n : ℕ) (p : ℂ[X]) : (pullPoly κ n p).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans ?_
  exact (pullTerm_deg _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).le

lemma pullPoly_top (κ : ℝ) {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    (pullPoly κ n p).coeff n = p.eval 1 := by
  rw [pullPoly, finsetSum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [coeff_C_mul, pullTerm_top _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), one_pow]

theorem pullPoly_eval {κ : ℝ} {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    {y : ℂ} (hy : y - I * κ ≠ 0) :
    (pullPoly κ n p).eval y = (y - I * κ) ^ n * p.eval (chart κ y) := by
  rw [pullPoly, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [pullTerm, eval_mul, eval_C, eval_mul, eval_pow, eval_pow, eval_add, eval_sub,
    eval_X, eval_C, chart, div_pow]
  conv_rhs =>
    lhs
    rw [← Nat.add_sub_of_le hj', pow_add]
  field_simp

lemma upper_denominator {n : ℕ} {p : ℂ[X]} (hp : p.natDegree = n)
    (hn : ∀ y : ℂ, y.im ≤ 0 → p.eval y ≠ 0) :
    ∃ (c : ℂ) (l : List Pole), c ≠ 0 ∧ l.length = n ∧ p = C c * denominator l := by
  induction n generalizing p with
  | zero =>
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hp
    exact ⟨c, [], by simpa using hn 0 (by simp), rfl, by simp [denominator]⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p
      (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
    have ha' : 0 < a.im := lt_of_not_ge fun h => hn a h ha.eq_zero
    let q := p /ₘ (X - C a)
    have e : (X - C a) * q = p := mul_divByMonic_eq_iff_isRoot.mpr ha
    have hq : q.natDegree = n := by
      unfold q
      rw [natDegree_divByMonic _ (monic_X_sub_C _), hp, natDegree_X_sub_C]
      rfl
    have hq' : ∀ y : ℂ, y.im ≤ 0 → q.eval y ≠ 0 := by
      intro y hy he
      apply hn y hy
      rw [← e, eval_mul, he, mul_zero]
    obtain ⟨c, l, hc, hl, he⟩ := ih hq hq'
    refine ⟨c, ⟨a, ha'⟩ :: l, hc, by simp [hl], ?_⟩
    rw [← e, he, denominator, mul_left_comm]

theorem pullPoly_denominator {κ : ℝ} (hκ : 0 < κ) {n : ℕ} {p : ℂ[X]}
    (hp : p.natDegree ≤ n) (hn : ∀ z : ℂ, ‖z‖ ≤ 1 → p.eval z ≠ 0) :
    ∃ (c : ℂ) (l : List Pole), c ≠ 0 ∧ l.length = n ∧
      pullPoly κ n p = C c * denominator l := by
  have htop : (pullPoly κ n p).coeff n ≠ 0 := by
    rw [pullPoly_top κ hp]
    exact hn 1 (by simp)
  apply upper_denominator (le_antisymm (pullPoly_degree κ n p) (le_natDegree_of_ne_zero htop))
  intro y hy
  rw [pullPoly_eval hp (chart_den_ne hκ hy)]
  exact mul_ne_zero (pow_ne_zero _ (chart_den_ne hκ hy)) (hn _ (chart_closed hκ hy))

namespace PolyVec
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {n : ℕ} {v : ℂ → E}

lemma scale (hv : PolyVec n v) (c : ℂ) : PolyVec n (fun z => c • v z) := by
  intro y
  obtain ⟨p, hp, he⟩ := hv y
  refine ⟨C c * p, (natDegree_C_mul_le _ _).trans hp, fun z => ?_⟩
  rw [inner_smul_right, he, eval_mul, eval_C]

variable [FiniteDimensional ℂ E]

lemma continuous (hv : PolyVec n v) : Continuous v := by
  let e := stdOrthonormalBasis ℂ E
  choose p _ he using fun i => hv (e i)
  have h : v = fun z => ∑ i, (p i).eval z • e i := by
    funext z
    refine (e.sum_repr (v z)).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [e.repr_apply_apply, he]
  rw [h]
  exact continuous_finsetSum _ fun i _ => (p i).continuous.smul continuous_const

theorem pull (hv : PolyVec n v) (κ : ℝ) :
    ∃ u : ℂ → E, PolyVec n u ∧ ∀ y : ℂ, y - I * κ ≠ 0 →
      u y = (y - I * κ) ^ n • v (chart κ y) := by
  let e := stdOrthonormalBasis ℂ E
  choose p hp he using fun i => hv (e i)
  refine ⟨_, sum_smul (fun i => pullPoly κ n (p i)) e (fun _ => pullPoly_degree _ _ _),
    fun y hy => ?_⟩
  rw [← e.sum_repr (v (chart κ y)), Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [pullPoly_eval (hp i) hy, e.repr_apply_apply, he, smul_smul]

end PolyVec

end QuantumLearning.Pulse

end

end Papers.quantum_learning_and_measurement
