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

public import Papers.quantum_learning_and_measurement.FisherSupport

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Support formula for the heterogeneous Fisher envelope
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream.ListFI

open Phase.Metrology

variable {ι : Type} [Fintype ι]

/-- `ball` is given by `{q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i ^ 2 ≤ 1}`. -/
def ball (ι : Type) [Fintype ι] : Set (ι → ℝ) :=
  {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i ^ 2 ≤ 1}

/-- `lengthQ` is given by `Real.sqrt (∑ i, q i ^ 2)`. -/
def lengthQ (q : ι → ℝ) : ℝ := Real.sqrt (∑ i, q i ^ 2)

lemma zero_mem : (0 : ι → ℝ) ∈ ball ι := by simp [ball]

lemma length_sq (q : ι → ℝ) : lengthQ q ^ 2 = ∑ i, q i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma length_unit {q : ι → ℝ} (hq : q ∈ ball ι) : lengthQ q ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Real.sqrt_nonneg _, le_of_sq_le_sq (by rw [one_pow,length_sq]; exact hq.2) zero_le_one⟩

lemma ball_compact : IsCompact (ball ι) := by
  have hc : IsClosed (ball ι) :=
    (isClosed_Ici (a := (0 : ι → ℝ))).inter
      (isClosed_le (f := fun q : ι → ℝ => ∑ i, q i ^ 2) (g := fun _ => (1:ℝ))
        (by fun_prop) continuous_const)
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro q hq
  refine ⟨hq.1,fun i => le_of_sq_le_sq ?_ zero_le_one⟩
  rw [Pi.one_apply,one_pow]
  exact (Finset.single_le_sum (f := fun j => q j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hq.2

lemma sum_square_mix (q r : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1) :
    ∑ i, (a*q i+b*r i)^2 ≤ a*(∑ i, q i ^ 2)+b*(∑ i, r i ^ 2) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => mixture_square ha hb he _ _

lemma ball_convex : Convex ℝ (ball ι) := by
  intro q hq r hr a b ha hb he
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hq.1 i)) (mul_nonneg hb (hr.1 i)),
    (sum_square_mix q r ha hb he).trans ?_⟩
  linarith only [he,mul_le_mul_of_nonneg_left hq.2 ha,mul_le_mul_of_nonneg_left hr.2 hb]

lemma weight_concave : ConcaveOn ℝ (ball ι) (fun q => cq (lengthQ q)) := by
  refine ⟨ball_convex,?_⟩
  intro q hq r hr a b ha hb he
  have sq {x : ι → ℝ} (hx : x ∈ ball ι) :
      (Real.sqrt (2*(1-lengthQ x ^ 2)))^2 = 2*(1-(∑ i, x i ^ 2)) := by
    rw [length_sq,Real.sq_sqrt (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2))]
  have hl : a*Real.sqrt (2*(1-lengthQ q ^ 2)) + b*Real.sqrt (2*(1-lengthQ r ^ 2)) ≤
      Real.sqrt (2*(1-lengthQ (a • q+b • r) ^ 2)) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    apply (mixture_square ha hb he _ _).trans
    rw [sq hq,sq hr,sq (ball_convex hq hr ha hb he)]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [sum_square_mix q r ha hb he,he]
  simp only [smul_eq_mul,cq]
  linarith only [hl,he]

/-- The same support vector works for the amplitude and phase terms. -/
theorem ball_support {a : ι → ℝ} {B : ℝ} (ha : ∀ i, 0 ≤ a i) (hb : 0 ≤ B) :
    ∃ q ∈ ball ι, B + Real.sqrt ((∑ i, a i ^ 2) + 2*B^2) ≤
      (∑ i, q i * a i) + cq (lengthQ q)*B := by
  let A := ∑ i, a i ^ 2
  let L := Real.sqrt (A + 2*B^2)
  have ha' : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL : L^2 = A + 2*B^2 := Real.sq_sqrt (by positivity)
  change ∃ q ∈ ball ι, B+L ≤ _
  by_cases hz : L = 0
  · refine ⟨0,zero_mem,?_⟩
    simp only [hz,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,add_zero]
    simpa using mul_le_mul_of_nonneg_right (cq_ge (lengthQ (0 : ι → ℝ))) hb
  have hp : 0 < L := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
  let q := fun i => a i / L
  have hq : ∑ i, q i ^ 2 = A / L^2 := by simp only [q,A,div_pow,Finset.sum_div]
  refine ⟨q,⟨fun i => div_nonneg (ha i) hp.le,?_⟩,?_⟩
  · rw [hq,div_le_one (by positivity),hL]
    linarith only [sq_nonneg B]
  have hw : 2*B/L ≤ Real.sqrt (2*(1-lengthQ q ^ 2)) := by
    rw [length_sq,hq]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt]
    · field_simp
      linarith only [hL]
    · apply mul_nonneg (by norm_num)
      rw [sub_nonneg,div_le_one (by positivity),hL]
      linarith only [sq_nonneg B]
  have he : (∑ i, q i * a i) = A/L := by
    simp only [q,A,div_mul_eq_mul_div,←sq,Finset.sum_div]
  rw [he,cq]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl hw) hb))
  field_simp
  linarith only [hL]


end Phase.Stream.ListFI
end

end Papers.quantum_learning_and_measurement
