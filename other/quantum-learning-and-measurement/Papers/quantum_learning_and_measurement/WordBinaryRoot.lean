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

public import Papers.quantum_learning_and_measurement.WordBinaryCompletion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Common assignment with the square-root overlap

For arbitrary matrices J, use the same deterministic completions on
every occurrence of each slot. First sum over outcomes within a word,
then over words. The two probability laws on words need not agree.
-/

open Matrix Phase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace QuantumLearning.WordBinary
open WordFamily

section Fixed

variable {ι E : Type} [Fintype ι] [Fintype E] [DecidableEq ι] {n : ι → Type}
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {P Q J : ∀ i, Mat (n i)} {c : ι → ℝ} {G : E → Mat (∀ i, n i)}

omit [∀ i, DecidableEq (n i)] in
theorem word_root (hg : ∀ y, (G y).PosSemidef) (hc : ∀ i, 0 ≤ c i)
    (hp : ∀ i, (P i).PosSemidef) (hq : ∀ i, (Q i).PosSemidef)
    (hd : ∀ i, (fromBlocks (c i • P i) (J i) (J i)ᴴ (c i • Q i)).PosSemidef) :
    ∑ y, ‖(G y * Stream.tensor J).trace‖ ≤
      (∏ i, c i) * (√(rp (∑ y, G y) (Stream.tensor P)) * √(rp (∑ y, G y) (Stream.tensor Q))) := by
  classical
  have hm := Finset.prod_nonneg (s := Finset.univ) fun i _ => hc i
  have hP (y) := rp_nonneg (hg y) (Stream.tensor_psd hp)
  have hQ (y) := rp_nonneg (hg y) (Stream.tensor_psd hq)
  have hr := Real.sum_sqrt_mul_sqrt_le Finset.univ hP hQ
  have hr' := mul_le_mul_of_nonneg_left hr hm
  simp only [rp, Matrix.sum_mul, trace_sum, Complex.re_sum] at hr' ⊢
  refine le_trans ?_ hr'
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hh := block_cauchy (hg y) (Stream.block_psd
    (A := fun i => c i • P i) (B := fun i => c i • Q i) (Z := J) hd)
  rw [Stream.tensor_smul, Stream.tensor_smul, rp_smul, rp_smul] at hh
  apply le_of_sq_le_sq _ (by positivity)
  simp only [rp] at hh hP hQ
  rw [mul_pow, mul_pow, Real.sq_sqrt (hP y), Real.sq_sqrt (hQ y)]
  exact hh.trans_eq (by ring)

end Fixed

variable {ι Ω : Type} {n : ι → Type} {R : Ω → Type} [Fintype Ω] [Nonempty Ω]
  [∀ w, Fintype (R w)] [∀ i, Fintype (n i)] [DecidableEq ι] [∀ i, DecidableEq (n i)]
  {slots : Ω → Finset ι} {S : Stream.Spaces n}
  {H : ∀ w, R w → Mat (Row n (slots w))}

/-- `maxSupport` is given by `Finset.univ.sup' Finset.univ_nonempty (fun w => ∏ i : slots w,
support (S i) (J i))`. -/
def maxSupport (slots : Ω → Finset ι) (S : Stream.Spaces n) (J : ∀ i, Mat (n i)) :=
  Finset.univ.sup' Finset.univ_nonempty (fun w => ∏ i : slots w, support (S i) (J i))

/-- `mass` is given by `rp (∑ y, H w y) (Stream.tensor (onWord (slots w) P))`. -/
def mass (slots : Ω → Finset ι) (H : ∀ w, R w → Mat (Row n (slots w)))
    (P : ∀ i, Mat (n i)) (w : Ω) :=
  rp (∑ y, H w y) (Stream.tensor (onWord (slots w) P))

/-- `affinity` is given by `∑ w, √(mass slots H P w * mass slots H Q w)`. -/
def affinity (slots : Ω → Finset ι) (H : ∀ w, R w → Mat (Row n (slots w)))
    (P Q : ∀ i, Mat (n i)) :=
  ∑ w, √(mass slots H P w * mass slots H Q w)

omit [Nonempty Ω] in
theorem affinity_le_one (h : Test slots S H) {P Q : ∀ i, Mat (n i)}
    (hp : ∀ i, proc (S i) (P i)) (hq : ∀ i, proc (S i) (Q i)) :
    affinity slots H P Q ≤ 1 := by
  have hP (w) : 0 ≤ mass slots H P w := rp_nonneg (h.total_psd w)
    (Stream.tensor_psd fun i => (hp i).1)
  have hQ (w) : 0 ≤ mass slots H Q w := rp_nonneg (h.total_psd w)
    (Stream.tensor_psd fun i => (hq i).1)
  unfold affinity
  simp_rw [Real.sqrt_mul (hP _)]
  have hr := Real.sum_sqrt_mul_sqrt_le Finset.univ hP hQ
  simpa only [mass, h.mass hp, h.mass hq, Real.sqrt_one, mul_one] using hr

variable [∀ i, Nonempty (n i)]

theorem common_assignment (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (J : ∀ i, Mat (n i)) :
    ∃ P Q, (∀ i, proc (S i) (P i)) ∧ (∀ i, proc (S i) (Q i)) ∧
      (∀ i, (fromBlocks (support (S i) (J i) • P i) (J i) (J i)ᴴ
        (support (S i) (J i) • Q i)).PosSemidef) ∧
      (∑ w, ∑ y, ‖(H w y * Stream.tensor (onWord (slots w) J)).trace‖) ≤
        maxSupport slots S J * affinity slots H P Q ∧
      maxSupport slots S J * affinity slots H P Q ≤ maxSupport slots S J := by
  have hc (i) := (equal_completion (hv i) (J i)).1
  choose P Q hp hq hd using fun i => (equal_completion (hv i) (J i)).2
  have hw (w) : (∏ i : slots w, support (S i) (J i)) ≤ maxSupport slots S J :=
    Finset.le_sup' (fun v => ∏ i : slots v, support (S i) (J i)) (Finset.mem_univ w)
  refine ⟨P, Q, hp, hq, hd, ?_, ?_⟩
  · rw [affinity, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have hP : 0 ≤ mass slots H P w :=
      rp_nonneg (h.total_psd w) (Stream.tensor_psd fun i => (hp i).1)
    rw [Real.sqrt_mul hP]
    exact (word_root (J := onWord (slots w) J) (P := onWord (slots w) P)
      (Q := onWord (slots w) Q) (c := fun i => support (S i) (J i)) (h.positive w)
      (fun i => hc i) (fun i => (hp i).1) (fun i => (hq i).1) (fun i => hd i)).trans
      (mul_le_mul_of_nonneg_right (hw w) (by positivity))
  · obtain ⟨w⟩ := ‹Nonempty Ω›
    exact mul_le_of_le_one_right
      ((Finset.prod_nonneg (fun (i : slots w) _ => hc i)).trans (hw w)) (affinity_le_one h hp hq)

theorem common_upper (h : Test slots S H) (hv : ∀ i, traceless (S i))
    (J : ∀ i, Mat (n i)) :
    (∑ w, ∑ y, ‖(H w y * Stream.tensor (onWord (slots w) J)).trace‖) ≤
      maxSupport slots S J := by
  obtain ⟨_, _, _, _, _, h₁, h₂⟩ := common_assignment h hv J
  exact h₁.trans h₂


end QuantumLearning.WordBinary
end

end Papers.quantum_learning_and_measurement
