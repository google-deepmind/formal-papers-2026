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

public import Papers.quantum_learning_and_measurement.FisherAlignment
public import Papers.quantum_learning_and_measurement.FisherGauge
public import Papers.quantum_learning_and_measurement.PhaseStrategy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Real aligned blocks for heterogeneous sites

The sharp single-arm constraint on a mixture is |p−t| ≤ 2/3. Rotating
the private coupling before taking its two Gram factors makes the
overlap real. The resulting distance can only decrease.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream.ListFI

open Phase.Metrology

open QuantumLearning.CombFactor

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}
variable {p t δ b s d : ℝ}

lemma reserve_full (he : p + t = 1) (hw : (p - t) ^ 2 ≤ δ ^ 2) (hd : δ ^ 2 ≤ 4 / 9) :
    0 ≤ reserve p := by
  unfold reserve
  nlinarith [sq_nonneg (p-t-2/3)]

lemma weight_full (he : p + t = 1) (hw : (p - t) ^ 2 ≤ δ ^ 2) (hd : δ ^ 2 ≤ 4 / 9) :
    (6/5)^2*(δ^2-(p-t)^2) ≤
      Metrology.radius δ ^2 * (Real.sqrt (reserve p)+Real.sqrt (reserve t))^2 := by
  have hp := reserve_full he hw hd
  have ht := reserve_full (show t+p=1 by linarith) (show (t-p)^2 ≤ δ^2 by nlinarith) hd
  have hl : Metrology.radius δ ^2 ≤ reserve p + reserve t := by
    rw [radius_sq,reserve_sum he]
    linarith
  have h1 := weight_root hp ht hl
  have h2 : (Real.sqrt (reserve p)+Real.sqrt (reserve t))^2 +
      (Real.sqrt (reserve p)-Real.sqrt (reserve t))^2 = 8/5 := by
    linarith only [Real.sq_sqrt hp,Real.sq_sqrt ht,reserve_sum he]
  rw [reserve_difference,radius_sq] at h1
  rw [radius_sq]
  linarith only [h1,congrArg (fun u => 9/10*δ^2*u) h2]

omit [DecidableEq n] [DecidableEq k] in
lemma tangent_full (U : Matrix n k ℂ) (F G H : Mat n)
    (hp : H.PosSemidef) (he : p + t = 1) (hw : (p - t) ^ 2 ≤ δ ^ 2) (hd : δ ^ 2 ≤ 4 / 9)
    {h : Mat k} (hh : h.IsHermitian)
    (hs : rp (privateState U (p • F - t • G) - (p - t) • privateState U H) h ^ 2 ≤
      (δ ^ 2 - (p - t) ^ 2) * rp (privateState U H) (h * h)) :
    rp (privateState U (branch H F p)-privateState U (branch H G t)) h ^ 2 ≤
      Metrology.radius δ ^2 * (Real.sqrt (reserve p)+Real.sqrt (reserve t))^2 *
        rp (privateState U H) (h*h) := by
  rw [branch_difference,rp_comm,rp_smul,rp_comm h,mul_pow]
  have h1 : 0 ≤ rp (privateState U H) (h*h) := by
    rw [← private_energy U H hh]
    exact ampSq_pos hp _
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_full he hw hd) h1

lemma branch_full (hx : proc V (U * Uᴴ)) (hf : tester V F) (hg : tester V G)
    (hh : tester V H) (hp : 0 ≤ p) (ht : 0 ≤ t) (he : p + t = 1)
    (hd : 0 ≤ δ) (hd' : δ ^ 2 ≤ 4 / 9)
    (hb : ∀ h : Mat k, h.IsHermitian → b ≤ fit U W δ (H,p • F-t • G) h) :
    tester V (branch H F p) ∧ tester V (branch H G t) ∧
    privateClose (privateState U (branch H F p)) (privateState U (branch H G t)) (Metrology.radius
        δ ^2) := by
  obtain ⟨hw,hs⟩ := centered_bound (signed_trace hx hf hg p t)
    (show (privateState U H).trace.re = 1 by rw [privateState_trace hx hh, Complex.one_re])
    (fun _ h => private_bound hh.1 hd hb h)
  have ha := reserve_full he hw hd'
  have hc := reserve_full (show t+p=1 by linarith only [he]) (show (t-p)^2 ≤ δ^2 by linarith only
      [hw]) hd'
  have h1 := branch_tester hf hh hp ha
  have h2 := branch_tester hg hh ht hc
  refine ⟨h1,h2,privateState_pos h1.1 U,privateState_pos h2.1 U,?_,?_,?_,?_⟩
  · rw [privateState_trace hx h1,Complex.one_re]
  · rw [privateState_trace hx h2,Complex.one_re]
  · rw [radius_sq]; linarith only [hd']
  intro Q
  exact basis_private (U := Q) ha hc (sq_nonneg (Metrology.radius δ)) (privateState_pos hh.1 U)
    (branch_psd hf.1 hp U H) (branch_psd hg.1 ht U H)
    (fun h a => tangent_full U F G H hh.1 he hw hd' a (hs h a))

omit [DecidableEq n] in
lemma real_pair {U : Matrix n k ℂ} (hf : F.PosSemidef) (hg : G.PosSemidef)
    (hp : privateClose (Uᴴ * F * U) (Uᴴ * G * U) d) :
    ∃ A B : Matrix (CommonOut n k) n ℂ, Aᴴ*A = F ∧ Bᴴ*B = G ∧
      ((A*U)ᴴ * (B*U)).trace.im = 0 ∧ 1-d/2 ≤ ((A*U)ᴴ * (B*U)).trace.re := by
  classical
  obtain ⟨Z,hz,he⟩ := hp.lift
  obtain ⟨u,hu,hu'⟩ := align Z.trace
  obtain ⟨X,Y,hx,hy,heq⟩ := twinGram (rotate_block hu hz) 1
  simp only [Nat.cast_one,one_smul] at hx hy heq
  obtain ⟨A,ha,hax⟩ := match_one hf X hx
  obtain ⟨B,hb,hby⟩ := match_one hg Y hy
  refine ⟨A,B,ha,hb,?_⟩
  rw [hax,hby,rightPad_gram,heq,trace_smul,smul_eq_mul,hu',Complex.ofReal_im,Complex.ofReal_re]
  exact ⟨rfl,he ▸ Complex.re_le_norm Z.trace⟩

variable {e : Type} [Fintype e]

omit [DecidableEq k] in
lemma close_dist {A B : Matrix e k ℂ}
    (ha : (Aᴴ * A).trace = 1) (hb : (Bᴴ * B).trace = 1) (he : 1 - d ^ 2 / 2 ≤ (Aᴴ * B).trace.re) :
    ((A-B)ᴴ*(A-B)).trace.re ≤ d^2 := by
  have h : (Bᴴ*A).trace.re = (Aᴴ*B).trace.re := by
    rw [←conjTranspose_conjTranspose A, ←conjTranspose_mul, trace_conjTranspose,Complex.star_def,
      Complex.conj_re,conjTranspose_conjTranspose]
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
    trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re,ha,hb,h]
  simp only [Complex.one_re]
  linarith only [he]

theorem real_slope (hf : tester V F) (hg : tester V G)
    (hx : proc V X) (he : X = U * Uᴴ) (hdiff : D = W * Uᴴ + U * Wᴴ)
    (hs : 0 ≤ s) (hd : 0 ≤ d)
    (ha : ∀ Y, tester V Y → rp Y (W * Wᴴ) ≤ s ^ 2)
    (hclose : privateClose (Uᴴ * F * U) (Uᴴ * G * U) (d ^ 2)) :
    ∃ Z, cross V Z ∧ (X*Z).trace.im = 0 ∧ 1-d^2/2 ≤ rp X Z ∧
        tag U W F - tag U W G ≤ (D*Z).trace.im + 2*s*d := by
  subst X D
  obtain ⟨A,B,hA,hB,hi,hpair⟩ := real_pair hf.1 hg.1 hclose
  subst F G
  have hdist := close_dist (arm_mass hf hx) (arm_mass hg hx) hpair
  have hdist' : ((B*U-A*U)ᴴ*(B*U-A*U)).trace.re ≤ d^2 := by
    rwa [← neg_sub,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  have hw (C : Matrix (CommonOut n k) n ℂ) (hc : tester V (Cᴴ*C)) :
      ((C*W)ᴴ*(C*W)).trace.re ≤ s^2 := by
    rw [history_pairing]
    exact (rp_comm _ _).le.trans (ha _ hc)
  have h1 := (abs_le.mp (hs_im hs hd (hw A hf) hdist)).2
  have h2 := (abs_le.mp (hs_im hs hd (hw B hg) hdist')).1
  simp only [Matrix.mul_sub,trace_sub,Complex.sub_im] at h1 h2
  refine ⟨Aᴴ*B,⟨_,_,hf,hg,join_gram A B⟩,?_,?_,?_⟩
  · rwa [←history_pairing]
  · rwa [rp,←history_pairing]
  rw [tag_eq,tag_eq,tangent_im]
  linarith only [h1,h2]


end Phase.Stream.ListFI
end

end Papers.quantum_learning_and_measurement
