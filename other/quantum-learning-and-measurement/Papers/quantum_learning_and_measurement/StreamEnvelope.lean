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

public import Papers.quantum_learning_and_measurement.StreamAggregate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The Fisher envelope for nonidentical processes

The recurrence allows a different radius for each erased sublist. A single
quadratic root bounds every sublist by strong induction, including the
empty one. The proof never requires an optimizing experiment.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream

open Phase.Metrology (variations visible gauge_visible effects_psd)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a β R : ι → ℝ} {I : Finset ι}

/-- Uniform bound on the norm of the amplitude derivative for any sublist. -/
def radius (a β : ι → ℝ) :=
  (∑ i, β i) + Real.sqrt ((∑ i, a i ^ 2) + 2 * (∑ i, β i) ^ 2)

omit [DecidableEq ι] in
lemma radius_nonneg (a : ι → ℝ) (hb : ∀ i, 0 ≤ β i) : 0 ≤ radius a β :=
  add_nonneg (Finset.sum_nonneg fun i _ => hb i) (Real.sqrt_nonneg _)

/-- The same radius is valid after one recurrence step on any subset. -/
theorem recurrence_bound (I : Finset ι) (a : ι → ℝ) (hb : ∀ i, 0 ≤ β i) :
    (∑ i ∈ I, a i ^ 2) + 2 * (∑ i ∈ I, β i * radius a β) +
      (∑ i ∈ I, ∑ j ∈ I.erase i, β i * β j) ≤ radius a β ^ 2 := by
  let B := ∑ i, β i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hb i
  have hsub (S : Finset ι) : ∑ i ∈ S, β i ≤ B :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hb i)
  have hs : (∑ i ∈ I, a i ^ 2) ≤ ∑ i, a i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _ => sq_nonneg _)
  have hr : (∑ i ∈ I, β i * radius a β) ≤ B * radius a β := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hsub I) (radius_nonneg a hb)
  have hp : (∑ i ∈ I, ∑ j ∈ I.erase i, β i * β j) ≤ B ^ 2 := by
    calc
      _ ≤ ∑ i ∈ I, β i * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hsub _) (hb i)
      _ ≤ B ^ 2 := by
        rw [← Finset.sum_mul, pow_two]
        exact mul_le_mul_of_nonneg_right (hsub I) hB
  have he : (radius a β - B) ^ 2 = (∑ i, a i ^ 2) + 2 * B ^ 2 := by
    unfold radius B
    rw [add_sub_cancel_left]
    exact Real.sq_sqrt (by positivity)
  linarith only [hs, hr, hp, he]

variable {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [∀ i, Nonempty (n i)] {V : Spaces n} {X D U W P E : ∀ i, Mat (n i)}
  {T : Mat (∀ i, n i)}

/-- The ordered-pair recurrence. R i bounds the sublist with site i
removed while that site is held at an arbitrary deterministic process. -/
theorem energy_step (hT : T.PosSemidef) (ht : normalized V T)
    (hx : ∀ i, proc (V i) (overlap U U i))
    (hau : ∀ i F, tester (V i) F → rp F (W i * (W i)ᴴ) ≤ a i ^ 2)
    (hb : ∀ i, 0 ≤ β i) (hp : ∀ i, proc (V i) (P i))
    (he : ∀ i ∈ I, overlap W U i - E i ∈ variations (V i))
    (hd : ∀ i, (fromBlocks (β i • P i) (E i) (E i)ᴴ (β i • P i)).PosSemidef)
    (hR : ∀ i, 0 ≤ R i)
    (hu : ∀ i ∈ I, ∀ A : Mat (n i), proc (V i) (A * Aᴴ) →
      rp T (energy (I.erase i) (Function.update U i A) W) ≤ R i ^ 2) :
    rp T (energy I U W) ≤ (∑ i ∈ I, a i ^ 2) + 2 * (∑ i ∈ I, β i * R i) +
      (∑ i ∈ I, ∑ j ∈ I.erase i, β i * β j) := by
  have hdiag : rp T (velocity I (overlap U U) (overlap W W)) ≤ ∑ i ∈ I, a i ^ 2 := by
    rw [velocity, rp_finset_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨F,hF,h⟩ := single_marginal hT ht hx i
    rw [← h]
    exact hau i F hF
  have hcross : |rp T (mixed I (overlap U U) E (overlap W U))| ≤ ∑ i ∈ I, β i * R i := by
    rw [mixed, rp_finset_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    exact aggregate hT ht hx (Finset.notMem_erase i I) (hp i) (hd i) (hb i) (hR i) (hu i hi)
  have hpair : |rp T (mixed I (overlap U U) E E)| ≤
      ∑ i ∈ I, ∑ j ∈ I.erase i, β i * β j := by
    rw [mixed, rp_finset_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [rp_finset_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    exact visible_pair hT ht hx (Finset.ne_of_mem_erase hj) (hp i) (hp j)
      (hb i) (hb j) (hd i) (hd j)
  rw [energy_expansion, rp_add, exchange hT ht hx he]
  linarith only [hdiag, (abs_le.mp hcross).2, (abs_le.mp hpair).1]

/-- A uniform estimate over all active subsets. Inactive amplitudes can be
changed freely as long as their Gram matrices remain deterministic. -/
theorem amplitude_envelope (hT : T.PosSemidef) (ht : normalized V T)
    (hx : ∀ i, proc (V i) (overlap U U i))
    (hau : ∀ i F, tester (V i) F → rp F (W i * (W i)ᴴ) ≤ a i ^ 2)
    (hb : ∀ i, 0 ≤ β i) (hv : ∀ i, visible (V i) (overlap W U i) (β i)) (I : Finset ι) :
    rp T (energy I U W) ≤ radius a β ^ 2 := by
  choose P E hp he hd using hv
  have aux (S : Finset ι) (Y : ∀ i, Mat (n i)) (hy : ∀ i, proc (V i) (overlap Y Y i))
      (hY : ∀ i ∈ S, Y i = U i) : rp T (energy S Y W) ≤ radius a β ^ 2 := by
    induction S using Finset.strongInductionOn generalizing Y with
    | _ S ih =>
      have hj : ∀ i ∈ S, overlap W Y i - E i ∈ variations (V i) := by
        intro i hi
        rw [overlap, hY i hi]
        exact he i
      refine (energy_step (R := fun _ => radius a β) hT ht hy hau hb hp hj hd
        (fun _ => radius_nonneg a hb) ?_).trans (recurrence_bound S a hb)
      intro i hi A hA
      apply ih _ (Finset.erase_ssubset hi)
      · rw [overlap_update]
        exact proc_update hy hA
      · intro j hj'
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hj'
        rw [Function.update_of_ne hne, hY j hmem]
  exact aux I U hx (fun _ _ => rfl)

/-- The list envelope, for any finite positive experiment normalized on
independent inputs. Each derivative has zero total weight on local testers. -/
theorem fisher_envelope {Ω : Type} [Fintype Ω] {H : Ω → Mat (∀ i, n i)}
    (hv : ∀ i, traceless (V i)) (hx : ∀ i, proc (V i) (X i))
    (hX : ∀ i, X i = U i * (U i)ᴴ)
    (hD : ∀ i, D i = W i * (U i)ᴴ + U i * (W i)ᴴ)
    (hau : ∀ i F, tester (V i) F → rp F (W i * (W i)ᴴ) ≤ a i ^ 2)
    (hb : ∀ i F, tester (V i) F → |((W i)ᴴ * F * U i).trace.im| ≤ β i)
    (hr : ∀ i F, tester (V i) F → rp F (D i) = 0)
    (hH : ∀ y, (H y).PosSemidef) (ht : normalized V (∑ y, H y)) :
    Real.sqrt (fisher H X D) ≤
      2 * ((∑ i, β i) + Real.sqrt ((∑ i, a i ^ 2) + 2 * (∑ i, β i) ^ 2)) := by
  have hβ : ∀ i, 0 ≤ β i ∧ visible (V i) (overlap W U i) (β i) := by
    intro i
    simpa only [add_zero, overlap] using gauge_visible (r := 0) (hv i) (hD i) (hb i)
      (fun F hF => by rw [hr i F hF, abs_zero, mul_zero])
  have hx' : ∀ i, proc (V i) (overlap U U i) := by
    intro i
    rw [overlap, ← hX i]
    exact hx i
  have ha := amplitude_envelope (effects_psd hH) ht hx' hau
    (fun i => (hβ i).1) (fun i => (hβ i).2) Finset.univ
  change Real.sqrt (fisher H X D) ≤ 2 * radius a β
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by norm_num) (radius_nonneg a fun i => (hβ i).1),
    (fisher_le_energy hX hD hH).trans ?_⟩
  linarith only [ha]


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
