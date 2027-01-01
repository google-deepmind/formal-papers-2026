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

public import Papers.quantum_learning_and_measurement.WordFamilyAmplitude

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Derivatives of a tester with variable support

For each slot, the amplitude insertion is zero on every word that
omits it. Summing over slots recovers the derivative of the direct sum
amplitude. The probability of reaching a slot is unchanged if just that
slot is replaced by any deterministic process.
-/

open Matrix Phase Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace QuantumLearning.StopHull.Tester
open WordFamily

variable {ι Ω : Type} {n : ι → Type} [DecidableEq ι]
  {slots : Ω → Finset ι} {I J : Finset ι}

/-- `insertAt` is given by `if j ∈ I then Stream.tensor (onWord I (Function.update V j (U j)))
else 0`. -/
def insertAt (I : Finset ι) (V U : ∀ i, Mat (n i)) (j : ι) : Mat (Row n I) :=
  if j ∈ I then Stream.tensor (onWord I (Function.update V j (U j))) else 0

theorem insertion_sum (hI : I ⊆ J) (V U : ∀ i, Mat (n i)) :
    Stream.velocity univ (onWord I V) (onWord I U) = ∑ j ∈ J, insertAt I V U j := by
  have he : J.filter (· ∈ I) = I := by
    ext i
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hi => hI hi
  unfold insertAt
  rw [← sum_filter,he,← Finset.sum_coe_sort]
  refine sum_congr rfl fun j _ => ?_
  unfold Stream.slot
  apply congrArg Stream.tensor
  funext i
  by_cases h : i = j
  · subst i
    simp [onWord]
  · have h' : i.val ≠ j.val := fun hh => h (Subtype.ext hh)
    rw [Function.update_of_ne h, onWord, onWord, Function.update_of_ne h']

variable [Fintype Ω] [∀ i, Fintype (n i)]

/-- `component` is given by `WordFamily.pack (fun w => B w * insertAt (slots w) V U j)`. -/
def component (slots : Ω → Finset ι) (B : ∀ w, Mat (Row n (slots w)))
    (V U : ∀ i, Mat (n i)) (j : ι) : Space (fun w => Row n (slots w)) :=
  WordFamily.pack (fun w => B w * insertAt (slots w) V U j)

omit [Fintype Ω] in
theorem deriv_sum [Finite Ω] (hj : ∀ w, slots w ⊆ J) (B : ∀ w, Mat (Row n (slots w)))
    (V U : ∀ i, Mat (n i)) :
    deriv (amplitude slots B V U) 0 = ∑ j ∈ J, component slots B V U j := by
  let _ := Fintype.ofFinite Ω
  rw [(amplitude_deriv slots B V U 0).deriv]
  simp only [zero_smul,add_zero]
  apply WithLp.ofLp_injective
  rw [WithLp.ofLp_sum]
  funext a
  rcases a with ⟨w,x,y⟩
  simp only [component,WordFamily.pack,WithLp.ofLp_toLp, Finset.sum_apply,
    insertion_sum (hj w), Matrix.mul_sum, Matrix.sum_apply]

variable {R : Ω → Type} [∀ w, Fintype (R w)]
  {S : Stream.Spaces n} {X : ∀ i, Mat (n i)} {H : ∀ w, R w → Mat (Row n (slots w))}

/-- `weight` is given by `rp (∑ y, H w y) (Stream.tensor (onWord (slots w) X))`. -/
def weight (slots : Ω → Finset ι) (H : ∀ w, R w → Mat (Row n (slots w)))
    (X : ∀ i, Mat (n i)) (w : Ω) :=
  rp (∑ y, H w y) (Stream.tensor (onWord (slots w) X))

/-- `reach` is given by `∑ w, if j ∈ slots w then weight slots H X w else 0`. -/
def reach (slots : Ω → Finset ι) (H : ∀ w, R w → Mat (Row n (slots w)))
    (X : ∀ i, Mat (n i)) (j : ι) :=
  ∑ w, if j ∈ slots w then weight slots H X w else 0

variable [∀ i, DecidableEq (n i)]

theorem weight_nonneg (h : Test slots S H) (hx : ∀ i, proc (S i) (X i)) (w : Ω) :
    0 ≤ weight slots H X w :=
  rp_nonneg (h.total_psd w) (Stream.tensor_psd fun i => (hx i).1)

theorem reach_nonneg (h : Test slots S H) (hx : ∀ i, proc (S i) (X i)) (j : ι) :
    0 ≤ reach slots H X j := by
  refine sum_nonneg fun w _ => ?_
  split
  · exact weight_nonneg h hx w
  · exact le_rfl

theorem reach_update (h : Test slots S H) (hx : ∀ i, proc (S i) (X i))
    {j : ι} {Y : Mat (n j)} (hy : proc (S j) Y) :
    reach slots H (Function.update X j Y) j = reach slots H X j := by
  have hu (i : ι) : proc (S i) (Function.update X j Y i) := by
    by_cases he : i = j
    · subst i
      rwa [Function.update_self]
    · rw [Function.update_of_ne he]
      exact hx i
  have total (P : ∀ i, Mat (n i)) (hp : ∀ i, proc (S i) (P i)) :
      reach slots H P j + (∑ w, if j ∈ slots w then 0 else weight slots H P w) = 1 := by
    rw [reach, ← sum_add_distrib]
    refine Eq.trans ?_ (h.mass hp)
    refine sum_congr rfl fun w _ => ?_
    by_cases hj : j ∈ slots w <;> simp [hj,weight]
  have ho : (∑ w, if j ∈ slots w then 0 else weight slots H (Function.update X j Y) w) =
      ∑ w, if j ∈ slots w then 0 else weight slots H X w := by
    refine sum_congr rfl fun w _ => ?_
    by_cases hj : j ∈ slots w
    · simp [hj]
    have he : onWord (slots w) (Function.update X j Y) = onWord (slots w) X := by
      funext i
      exact Function.update_of_ne (show i.val ≠ j from fun hi => hj (hi ▸ i.property)) Y X
    rw [weight,he,weight]
  exact add_right_cancel (((congrArg (reach slots H (Function.update X j Y) j + ·) ho.symm).trans
    (total _ hu)).trans (total X hx).symm)


end QuantumLearning.StopHull.Tester
end

end Papers.quantum_learning_and_measurement
