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

public import Papers.quantum_learning_and_measurement.StreamTestScore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Tensorizing the individual dual certificates

A normalized experiment is tested against the constant-string principal
submatrix of a dependent product of positive blocks. Both independent
diagonals are retained. Taking products of their geometric means costs at
most the product of the one-site support values.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace Phase.Stream

private lemma two_effects_sq {x y a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : x ^ 2 ≤ a * b) (hy : y ^ 2 ≤ c * d) :
    (x + y) ^ 2 ≤ (a + c) * (b + d) := by
  have hp : (x * y) ^ 2 ≤ (a * d) * (c * b) := by
    rw [mul_pow, show a * d * (c * b) = a * b * (c * d) by ring]
    exact mul_le_mul hx hy (sq_nonneg _) (by positivity)
  have hq : x * y ≤ (a * d + c * b) / 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hp, sq_nonneg (a * d - c * b)]
  linarith only [hx, hy, hq]

variable {ι : Type} [Fintype ι] {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Spaces n} {X Y Z J : ∀ i, Mat (n i)} {κ : ℝ} {w : ℂ}

section
variable [DecidableEq ι] {H K : Mat (∀ i, n i)}

lemma joint.rp_sum (ht : joint V H K) (hx : ∀ i, proc (V i) (X i)) :
    rp H (tensor X) + rp K (tensor X) = 1 := by
  simpa only [rp, add_mul, trace_add, Complex.add_re, Complex.one_re] using
    congrArg Complex.re (ht.2.2 X hx)

theorem joint.acceptance (ht : joint V H K) (hx : ∀ i, proc (V i) (X i)) :
    rp H (tensor X) ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := tensor_psd fun i => (hx i).1
  exact ⟨rp_nonneg ht.1 hp, by linarith only [rp_nonneg ht.2.1 hp, ht.rp_sum hx]⟩

theorem joint.dual_product (ht : joint V H K) {c : ι → ℝ}
    (hd : ∀ i, dual (V i) (J i) (c i)) :
    ‖(H * tensor J).trace‖ + ‖(K * tensor J).trace‖ ≤ ∏ i, c i := by
  unfold dual at hd
  choose a b P Q ha hb hp hq hblock he using hd
  have hj := block_psd (Z := J) (A := fun i => a i • P i) (B := fun i => b i • Q i) hblock
  rw [tensor_smul, tensor_smul] at hj
  have hl := psd_corner_left hj
  have hr := psd_corner_right hj
  have hsq := two_effects_sq
    (rp_nonneg ht.1 hl) (rp_nonneg ht.1 hr)
    (rp_nonneg ht.2.1 hl) (rp_nonneg ht.2.1 hr)
    (block_cauchy ht.1 hj) (block_cauchy ht.2.1 hj)
  rw [rp_smul, rp_smul, rp_smul, rp_smul, ← mul_add, ← mul_add,
    ht.rp_sum hp, ht.rp_sum hq, mul_one, mul_one, ← Finset.prod_mul_distrib] at hsq
  have hc : ∀ i, 0 ≤ c i := fun i => by
    rw [← he i]
    exact div_nonneg (add_nonneg (ha i) (hb i)) (by norm_num)
  apply le_of_sq_le_sq _ (Finset.prod_nonneg fun i _ => hc i)
  rw [← Finset.prod_pow]
  refine hsq.trans (Finset.prod_le_prod₀ (fun i _ => mul_nonneg (ha i) (hb i)) ?_)
  intro i _
  rw [← he i]
  linarith only [sq_nonneg (a i - b i)]

end

/-- The perturbation stays inside a single joint charge budget. The complex
direction w is the same at every site. -/
theorem line_support_sum (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hκ : 0 < κ) (hw : ‖w‖ ≤ 1) (hz : ∀ i, cross (V i) (Z i))
    (hs : binaryScore X Y Z ≤ κ) :
    ∑ i, (rp (line (X i) (Y i) κ w) (Z i) - 1) ≤ 11/32 := by
  have he : ∑ i, (rp (line (X i) (Y i) κ w) (Z i) - 1) =
      (w / κ * binaryContrast X Y Z).re - ∑ i, (1 - rp (mid (X i) (Y i)) (Z i)) := by
    rw [binaryContrast, Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [rp, trace_line, Complex.add_re, rp, mid_trace, sub_mul, trace_sub]
    ring
  have hn : (w / κ * binaryContrast X Y Z).re ≤ ‖binaryContrast X Y Z‖ / κ := by
    apply le_trans (Complex.re_le_norm _)
    rw [norm_mul, norm_div, Complex.norm_of_nonneg hκ.le, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hw) hκ.le
  have hb : ‖binaryContrast X Y Z‖ / κ ≤ binaryCharge X Y Z := by
    rw [div_le_iff₀ hκ, mul_comm]
    exact (div_le_iff₀ (binaryCharge_pos hx hy hz)).mp hs
  rw [he, sub_le_iff_le_add]
  exact hn.trans hb

variable [∀ i, Nonempty (n i)]

/-- Individual maxima can be realized simultaneously. -/
theorem support_sum (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hy : ∀ i, proc (V i) (Y i)) (hκ : 0 < κ)
    (hs : ∀ Z, (∀ i, cross (V i) (Z i)) → binaryScore X Y Z ≤ κ) (hw : ‖w‖ ≤ 1) :
    ∑ i, (support (V i) (line (X i) (Y i) κ w) - 1) ≤ 11/32 := by
  let L := fun i => line (X i) (Y i) κ w
  have hmax (i : ι) : ∃ Z, cross (V i) Z ∧ rp (L i) Z = support (V i) (L i) :=
    (support_duality (hv i) (L i)).1.1
  choose Z hz he using hmax
  change ∑ i, (support (V i) (L i) - 1) ≤ _
  simp_rw [← he]
  exact line_support_sum hx hy hκ hw hz (hs Z hz)

variable [DecidableEq ι] {H K : Mat (∀ i, n i)}

/-- The disk estimate for the two outcomes of an arbitrary experiment. -/
theorem joint.disk_certificate (ht : joint V H K) (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) (hκ : 0 < κ)
    (hs : ∀ Z, (∀ i, cross (V i) (Z i)) → binaryScore X Y Z ≤ κ) (hw : ‖w‖ ≤ 1) :
    ‖(H * tensor (fun i => line (X i) (Y i) κ w)).trace‖ +
    ‖(K * tensor (fun i => line (X i) (Y i) κ w)).trace‖ ≤ Real.exp (11/32) := by
  let L := fun i => line (X i) (Y i) κ w
  let ν := fun i => support (V i) (L i)
  have hd : ∀ i, dual (V i) (L i) (ν i) := fun i => (support_duality (hv i) _).2.1
  have hn : ∀ i, 0 ≤ ν i := by
    intro i
    obtain ⟨a,b,P,Q,ha,hb,_,_,_,he⟩ := hd i
    rw [← he]
    positivity
  refine (ht.dual_product hd).trans ?_
  refine le_trans ?_ (Real.exp_le_exp.mpr (support_sum hv hx hy hκ hs hw))
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => hn i) ?_
  intro i _
  simpa only [sub_add_cancel] using Real.add_one_le_exp (ν i - 1)


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
