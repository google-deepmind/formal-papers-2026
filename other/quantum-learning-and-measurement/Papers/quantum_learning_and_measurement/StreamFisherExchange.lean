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

public import Papers.quantum_learning_and_measurement.StreamFisherBall
public import Papers.quantum_learning_and_measurement.StreamValues

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Minimax over a common list support vector and independent gauges

Supporting tester pairs are chosen separately at every gauge. Freezing
the pairs supplies continuous lower minorants on the full gauge space.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream.ListFI

open Phase.Metrology

variable {ι : Type} [Fintype ι]
variable {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {V : Spaces n} {X D U W : ∀ i, Mat (n i)}
  {A : ∀ i, Mat (n i) → Mat (n i) × Mat (n i)}

/-- `gauges` is given by `{h | ∀ i, (h i).IsHermitian}`. -/
def gauges (n : ι → Type) : Set (∀ i, Mat (n i)) := {h | ∀ i, (h i).IsHermitian}

omit [Fintype ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
lemma gauges_convex : Convex ℝ (gauges n) := by
  intro h hh g hg a b ha hb he i
  exact all_gauges (n i) (hh i) (hg i) ha hb he

/-- `reward` is given by `(∑ i, q i * amp (Y i).1 (twist (U i) (W i) (h i))) + cq (lengthQ q) * ∑
i, tag (U i) (twist (U i) (W i) (h i)) (Y i).2`. -/
def reward (U W : ∀ i, Mat (n i)) (q : ι → ℝ) (Y : ∀ i, Mat (n i) × Mat (n i))
    (h : ∀ i, Mat (n i)) : ℝ :=
  (∑ i, q i * amp (Y i).1 (twist (U i) (W i) (h i))) +
    cq (lengthQ q) * ∑ i, tag (U i) (twist (U i) (W i) (h i)) (Y i).2

/-- `chosen` is given by `fun i => A i (h i)`. -/
def chosen (A : ∀ i, Mat (n i) → Mat (n i) × Mat (n i)) (h : ∀ i, Mat (n i)) :=
  fun i => A i (h i)

omit [∀ i, DecidableEq (n i)] in
lemma reward_eq (q : ι → ℝ) (Y : ∀ i, Mat (n i) × Mat (n i)) (h : ∀ i, Mat (n i)) :
    reward U W q Y h = cq (lengthQ q) *
      ∑ i, fit (U i) (W i) (q i / cq (lengthQ q)) (Y i) (h i) := by
  have hc : 0 < cq (lengthQ q) := lt_of_lt_of_le zero_lt_one (cq_ge _)
  simp only [reward,fit,Finset.sum_add_distrib,mul_add,Finset.mul_sum,← mul_assoc,
    mul_div_cancel₀ _ hc.ne']

lemma majorizes {q : ι → ℝ} (hq : q ∈ ball ι)
    (ha : ∀ i h, Supports (V i) (U i) (twist (U i) (W i) h) (A i h))
    (g h : ∀ i, Mat (n i)) :
    reward U W q (chosen A g) h ≤ reward U W q (chosen A h) h := by
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (zero_le_one.trans (cq_ge _)))
  · exact mul_le_mul_of_nonneg_left ((ha i _).2.2.1 _ (ha i _).1) (hq.1 i)
  · exact (ha i _).2.2.2 _ (ha i _).2.1

lemma reward_concave (ha : ∀ i h, Supports (V i) (U i) (twist (U i) (W i) h) (A i h))
    (h : ∀ i, Mat (n i)) :
    ConcaveOn ℝ (ball ι) (fun q => reward U W q (chosen A h) h) := by
  refine ⟨ball_convex,?_⟩
  intro q hq r hr a b ha' hb he
  have ht : 0 ≤ ∑ i, tag (U i) (twist (U i) (W i) (h i)) (chosen A h i).2 :=
    Finset.sum_nonneg fun i _ => (ha i _).nonneg
  have hw := weight_concave.2 hq hr ha' hb he
  simp only [reward,smul_eq_mul,Pi.add_apply,Pi.smul_apply,add_mul,Finset.sum_add_distrib,
    mul_assoc,← Finset.mul_sum] at hw ⊢
  linarith only [mul_le_mul_of_nonneg_right hw ht]

lemma reward_lsc {q : ι → ℝ} (hq : q ∈ ball ι)
    (ha : ∀ i h, Supports (V i) (U i) (twist (U i) (W i) h) (A i h)) :
    LowerSemicontinuous (fun h => reward U W q (chosen A h) h) := by
  intro h b hb
  have hc : Continuous (reward U W q (chosen A h)) := by
    unfold reward amp ampSq rp tag twist
    fun_prop
  exact (hc.lowerSemicontinuous h b hb).mono fun g hg =>
    lt_of_lt_of_le hg (majorizes hq ha h g)

lemma reward_convex {q : ι → ℝ} (hq : q ∈ ball ι)
    (ha : ∀ i h, Supports (V i) (U i) (twist (U i) (W i) h) (A i h)) :
    ConvexOn ℝ (gauges n) (fun h => reward U W q (chosen A h) h) := by
  refine ⟨gauges_convex,?_⟩
  intro h hh g hg a b ha' hb he
  let m := a • h+b • g
  have hc := zero_le_one.trans (cq_ge (lengthQ q))
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (majorizes hq ha m h) ha')
    (mul_le_mul_of_nonneg_left (majorizes hq ha m g) hb))
  simp only [reward_eq]
  rw [mul_left_comm a,mul_left_comm b,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    (fit_convex (U i) (W i) (div_nonneg (hq.1 i) hc) (ha i (m i)).1.1
      (A i (m i)).2).2 (hh i) (hg i) ha' hb he

variable [DecidableEq ι] [∀ i, Nonempty (n i)]

/-- A single support vector gives a bound against every simultaneous gauge. -/
theorem joint_support (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hr : ∀ i F, tester (V i) F → rp F (D i) = 0)
    (ha : ∀ i h, Supports (V i) (U i) (twist (U i) (W i) h) (A i h)) :
    ∃ q ∈ ball ι, ∀ h ∈ gauges n, Real.sqrt (jAll V X D) / 2 ≤
      reward U W q (chosen A h) h := by
  refine common_threshold (f := fun q h => reward U W q (chosen A h) h)
    ⟨_,zero_mem⟩ ball_convex ball_compact gauges_convex ?_ (fun h _ => reward_concave ha h)
    (fun _ hq => (reward_lsc hq ha).lowerSemicontinuousOn _)
    (fun _ hq => reward_convex hq ha) ?_
  · intro h _
    unfold reward cq lengthQ
    fun_prop
  intro h hh
  let T := fun i => twist (U i) (W i) (h i)
  let a := fun i => amp (chosen A h i).1 (T i)
  let b := fun i => tag (U i) (T i) (chosen A h i).2
  have hs : ∀ i F, tester (V i) F → rp F (T i * (T i)ᴴ) ≤ a i ^ 2 := by
    intro i F hF
    have ht := pow_le_pow_left₀ (amp_nonneg _ _) ((ha i (h i)).2.2.1 F hF) 2
    rwa [amp_sq hF.1] at ht
  have ht := jAll_envelope (W := T) (β := b) hv hx hX
    (fun i => (hD i).trans (twist_tangent _ _ (hh i)).symm) hs
    (fun i _ hf => (ha i _).abs hf) hr
  obtain ⟨q,hq,hb⟩ := ball_support (a := a) (B := ∑ i, b i)
    (fun _ => amp_nonneg _ _) (Finset.sum_nonneg fun i _ => (ha i _).nonneg)
  exact ⟨q,hq,le_trans (by linarith only [ht]) hb⟩


end Phase.Stream.ListFI
end

end Papers.quantum_learning_and_measurement
