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

public import Papers.quantum_learning_and_measurement.ResetBridgeLaws
public import Papers.quantum_learning_and_measurement.PhaseDiscount

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A bounded fault statistic on independent repetitions

The bias and the second-moment contrast both enter the centered complex
power. Neither the probabilities nor the signs of the input report have
to be known outcomes of a binary test.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

namespace Records

variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

variable {p q f : Ω → ℝ} {M : ℕ} {t a A : ℝ}

lemma exp_fault : 67/100 ≤ Real.exp (-(2/5)) := by
  rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  have h := Real.exp_bound' (x := 2/5) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

lemma exp_phase : 755/1000 ≤ Real.exp (-(7/25)) := by
  rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  have h := Real.exp_bound' (x := 7/25) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

lemma clip_scale {c : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ c) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, t*A = min A c := by
  rcases le_total A c with h|h
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by rw [one_mul,min_eq_left h]⟩
  rcases ha.eq_or_lt with h₀|h₀
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [← h₀,zero_mul,min_eq_left hc]⟩
  exact ⟨c/A,⟨div_nonneg hc ha,(div_le_one h₀).mpr h⟩,
    by rw [div_mul_cancel₀ _ h₀.ne',min_eq_right h]⟩

/-- `transform` is given by `⟨1-2/5*t*x^2,4/5*t*x⟩`. -/
def transform (t x : ℝ) : ℂ := ⟨1-2/5*t*x^2,4/5*t*x⟩

lemma transform_disk (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : ℝ} (hx : |x| ≤ 1) :
    ‖transform t x‖ ≤ 1 := by
  have h : x^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hp : 0 ≤ 5-4*t-t*x^2 := by
    linarith only [ht.2,mul_le_mul_of_nonneg_left h ht.1]
  apply le_of_sq_le_sq _ zero_le_one
  rw [Complex.sq_norm,Complex.normSq_apply,transform]
  dsimp only
  linarith only [mul_nonneg (mul_nonneg ht.1 (sq_nonneg x)) hp]

/-- `square` is given by `fun i => f i ^ 2`. -/
def square (f : Ω → ℝ) : Ω → ℝ := fun i => f i ^ 2

theorem transform_law (hp : Law p) (t : ℝ) (f : Ω → ℝ) :
    (expect p (fun y => transform t (f y))).re = 1 - 2/5*t*avg p (square f) ∧
    (expect p (fun y => transform t (f y))).im = 4/5*t*avg p f := by
  simp only [expect,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,transform]
  constructor
  · rw [avg,← hp.2]
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hp.2];unfold square;ring
  · rw [avg,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma power_bound {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hm : 1 ≤ M)
    (v u : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) (he : u ≤ Real.exp (-v))
    (hc : M * (1 - ((z + w) / 2).re) ≤ v) :
    (M * ‖(w-z)/2‖) * (u - (M * ‖(w-z)/2‖)^2/6) ≤ ‖w^M-z^M‖/2 := by
  let c := (z+w)/2
  let h := (w-z)/2
  have hp : c+h = w := by unfold c h;ring
  have hn : c-h = z := by unfold c h;ring
  have hq := midpoint_power_lower (show ‖c+h‖ ≤ 1 by rwa [hp])
    (show ‖c-h‖ ≤ 1 by rwa [hn]) M
  rw [hp,hn] at hq
  have hh : M * (1-‖c‖) ≤ v :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (Complex.re_le_norm c) _) (Nat.cast_nonneg
        _)).trans hc
  have hb := he.trans (QuantumLearning.Phase.visibility M hm v ‖c‖ hv hv' (norm_nonneg _) hh)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub hb le_rfl) (by positivity)).trans hq

lemma transformed_bounds (hp : Law p) (hq : Law q)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hc : M * ((avg p (square f) + avg q (square f)) / 2) ≤ 1)
    (ha : M * |avg q f - avg p f| = A)
    (hb : M * |avg q (square f) - avg p (square f)| ≤ A)
    (he : t * A = a) :
    let g := fun y => transform t (f y)
    let z := expect p g
    let w := expect q g
    M * (1-((z+w)/2).re) ≤ 2/5 ∧ 2*a/5 ≤ M * ‖(w-z)/2‖ ∧
      (M * ‖(w-z)/2‖)^2 ≤ a^2/5 := by
  let g := fun y => transform t (f y)
  let z := expect p g
  let w := expect q g
  let h := (w-z)/2
  obtain ⟨hp₁,hp₂⟩ := transform_law hp t f
  obtain ⟨hq₁,hq₂⟩ := transform_law hq t f
  have h₁ : h.re = -(1/5)*t*(avg q (square f) - avg p (square f)) := by
    rw [show h = (w-z)/2 from rfl,Complex.div_ofNat_re,Complex.sub_re,hp₁,hq₁]
    ring
  have h₂ : h.im = (2/5)*t*(avg q f - avg p f) := by
    rw [show h = (w-z)/2 from rfl,Complex.div_ofNat_im,Complex.sub_im,hp₂,hq₂]
    ring
  have hr : M * |h.re| ≤ a/5 := by
    rw [h₁,abs_mul,abs_mul,abs_of_nonneg ht.1,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/5)]
    linarith only [he,mul_le_mul_of_nonneg_left hb ht.1]
  have hi : M * |h.im| = 2*a/5 := by
    rw [h₂,abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_pos (by norm_num : (0:ℝ)<2/5)]
    linarith only [he,congrArg (t * ·) ha]
  refine ⟨?_,hi.symm.trans_le (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm h)
      (Nat.cast_nonneg _)),?_⟩
  · rw [Complex.div_ofNat_re,Complex.add_re,hp₁,hq₁]
    linarith only [ht.2,mul_le_mul_of_nonneg_left hc ht.1]
  · have hr' := pow_le_pow_left₀ (by positivity) hr 2
    have hi' := congrArg (fun x : ℝ => x^2) hi
    rw [mul_pow,sq_abs] at hr' hi'
    change ((M:ℝ) * ‖h‖)^2 ≤ _
    rw [mul_pow,Complex.sq_norm,Complex.normSq_apply]
    linarith only [hr',hi']

theorem fault_decision (hp : Law p) (hq : Law q) (hm : 1 ≤ M)
    (hf : ∀ i, |f i| ≤ 1) (hc : M * ((avg p (square f) + avg q (square f)) / 2) ≤ 1)
    (ha : M * |avg q f - avg p f| = A)
    (hb : M * |avg q (square f) - avg p (square f)| ≤ A) :
    ∃ d : (Fin M → Ω) → ℝ, Decision d ∧ 4/15 * min A (1/8) ≤
      avg (independentLaw (fun _ => q)) d - avg (independentLaw (fun _ => p)) d := by
  have hA : 0 ≤ A := ha ▸ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  let a := min A (1/8)
  have hac : 0 ≤ a := le_min hA (by norm_num)
  have hau : a ≤ 1/8 := min_le_right _ _
  obtain ⟨t,ht,he⟩ := clip_scale hA (by norm_num : (0:ℝ) ≤ 1/8)
  let g := fun i => transform t (f i)
  have hg : ∀ i, ‖g i‖ ≤ 1 := fun i => transform_disk ht (hf i)
  obtain ⟨d,hd,hr⟩ := product_projection (fun _ : Fin M => hp) (fun _ => hq) (fun _ => hg)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hr
  refine ⟨d,hd,?_⟩
  rw [hr]
  obtain ⟨hm',hl,hu⟩ := transformed_bounds hp hq ht hc ha hb he
  have h := power_bound (expect_disk hp hg) (expect_disk hq hg) hm (2/5) (67/100)
    (by norm_num) (by norm_num) exp_fault hm'
  refine (retained_bounded hac hau).trans ((mul_le_mul hl ?_ ?_ (by positivity)).trans h)
  · linarith only [hu]
  · nlinarith only [hac,hau]

end Records
end QuantumLearning.Reset


end

end Papers.quantum_learning_and_measurement
