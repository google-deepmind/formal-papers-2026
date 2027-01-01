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

public import Papers.quantum_learning_and_measurement.ResetBridgeAngles

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent binary records with arbitrary biases

Use a single coordinate when it dominates.  Otherwise the scores are
rescaled with their observed orientation before the product decision.
A vanishing contrast never requires division.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

namespace Records

variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

variable [DecidableEq ι]

/-- `bit` is given by `if y then p else 1-p`. -/
def bit (p : ℝ) (y : Bool) : ℝ := if y then p else 1-p

lemma bit_law {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : Law (bit p) := by
  refine ⟨fun y => ?_,by simp [bit]⟩
  cases y
  · exact sub_nonneg.mpr hp.2
  · exact hp.1

lemma average_coordinate {p : ι → Ω → ℝ} (hp : ∀ i, Law (p i)) (i : ι) (f : Ω → ℝ) :
    avg (independentLaw p) (fun y => f (y i)) = avg (p i) f := by
  let a := fun j y => if i = j then f y else 1
  have h : avg (independentLaw p) (fun y => f (y i)) = ∏ j, avg (p j) (a j) := by
    rw [avg]
    unfold avg
    rw [Fintype.prod_sum (κ := fun _ : ι => Ω) (fun j y => p j y * a j y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_mul_distrib]
    exact congrArg (independentLaw p y * ·) (Fintype.prod_ite_eq i (fun j => f (y j))).symm
  rw [h,Finset.prod_eq_single i]
  · simp [a]
  · intro j _ hj
    simp [a,hj.symm,avg,(hp j).2]
  · exact fun h' => (h' (Finset.mem_univ _)).elim

theorem weighted_bits {p q : ι → Ω → ℝ} {f : ι → Ω → ℝ} {δ : ι → ℝ} {S : ℝ}
    (hp : ∀ i, Law (p i)) (hq : ∀ i, Law (q i))
    (hf : ∀ i y, |f i y| ≤ 1) (h : ∀ i, avg (q i) (f i) - avg (p i) (f i) = 2 * δ i)
    (hδ : ∀ i, 0 ≤ δ i) (hs : 0 ≤ S) (hc : S ≤ 1 / 4) (he : ∑ i, (δ i) ^ 2 = S ^ 2) :
    ∃ d, Decision d ∧ 12/25*S ≤ avg (independentLaw q) d - avg (independentLaw p) d := by
  by_cases h₁ : ∃ i, 12/25*S ≤ δ i
  · obtain ⟨i,hi⟩ := h₁
    let a := fun y => (1+f i y)/2
    have ha (y : Ω) : a y ∈ Set.Icc (0:ℝ) 1 := by
      obtain ⟨hl,hr⟩ := abs_le.mp (hf i y)
      unfold a
      exact ⟨by linarith,by linarith⟩
    have hav (r : Ω → ℝ) (hr : Law r) : avg r a = (1+avg r (f i))/2 := by
      simp only [avg,a,← mul_div_assoc,mul_add,mul_one,← Finset.sum_div,
        Finset.sum_add_distrib,hr.2]
    refine ⟨fun y => a (y i),fun y => ha _,?_⟩
    rw [average_coordinate hq,average_coordinate hp,hav _ (hq i),hav _ (hp i)]
    linarith only [hi,h i]
  rcases hs.eq_or_lt with hz|hs'
  · exact ⟨fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩,by simp [avg,← hz]⟩
  push Not at h₁
  let w := fun i => δ i / S
  have hw : ∀ i, 0 ≤ w i := fun i => div_nonneg (hδ i) hs
  have hw' : ∀ i, w i ≤ 12/25 := fun i => (div_le_iff₀ hs').mpr (h₁ i).le
  have hn : ∑ i, (w i)^2 = 1 := by
    simp only [w,div_pow,← Finset.sum_div,he,div_self (pow_ne_zero 2 hs'.ne')]
  have hh (i : ι) : avg (q i) (f i) - avg (p i) (f i) = 2*S*w i := by
    unfold w
    rw [h,mul_assoc,mul_div_cancel₀ _ hs'.ne']
  obtain ⟨d,hd,hd'⟩ := product_projection hp hq (fun i y => factor_disk (w i) (hf i y))
  refine ⟨d,hd,?_⟩
  rw [hd']
  simp only [factor_avg (hp _),factor_avg (hq _)]
  exact product_separation (fun i => avg_bounded (hp i) (hf i))
    (fun i => avg_bounded (hq i) (hf i)) hw hw' hh hs hc hn

/-- `bitRecord` is given by `independentLaw (fun i => bit (p i))`. -/
def bitRecord (p : ι → ℝ) : (ι → Bool) → ℝ :=
  independentLaw (fun i => bit (p i))

theorem weak_signs {p q δ : ι → ℝ} {S : ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i, δ i ≤ |q i - p i|) (hδ : ∀ i, 0 ≤ δ i)
    (hs : 0 ≤ S) (hc : S ≤ 1 / 4) (he : ∑ i, (δ i) ^ 2 = S ^ 2) :
    ∃ d, Decision d ∧ 12/25*S ≤ avg (bitRecord q) d - avg (bitRecord p) d := by
  let u := fun i => δ i / (q i - p i)
  have hu (i : ι) : |u i| ≤ 1 := by
    unfold u
    rw [abs_div,abs_of_nonneg (hδ i)]
    rcases (abs_nonneg (q i-p i)).eq_or_lt with hz|hz
    · simp [← hz]
    exact (div_le_one hz).mpr (h i)
  let f := fun i (y : Bool) => if y then u i else -u i
  have hf (i : ι) (y : Bool) : |f i y| ≤ 1 := by cases y <;> simp [f,hu i]
  refine weighted_bits (fun i => bit_law (hp i)) (fun i => bit_law (hq i)) hf ?_ hδ hs hc he
  intro i
  have hh : u i * (q i-p i) = δ i := by
    by_cases hz : q i-p i = 0
    · have h' := h i
      rw [hz,abs_zero] at h'
      rw [hz,mul_zero,le_antisymm h' (hδ i)]
    exact div_mul_cancel₀ _ hz
  simp only [avg,Fintype.sum_bool,bit,f,ite_true,Bool.false_eq_true,ite_false]
  linarith only [hh]

end Records
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
