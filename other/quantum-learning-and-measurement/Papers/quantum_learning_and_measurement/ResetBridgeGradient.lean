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

public import Papers.quantum_learning_and_measurement.ResetBridgeReadMoment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Scores of the one-copy regular experiment
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open QuantumLearning.StopBridge
open scoped Kronecker
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → Mat n} {A : E →L[ℝ] Mat n} {v : E}
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]
variable {L : Set (List ℕ)} {l : List ℕ} {P : Ω → E → ℝ}


variable {U G F K T Y Z W : Mat n}


/-- `gradient` in scores of the one-copy regular experiment. -/
def gradient (A : E →L[ℝ] Mat n) : Mat n →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun K => {
      toFun := fun v => rp (A v) K
      map_add' := by
        intro v w
        rw [map_add,rp_comm,rp_add,rp_comm K,rp_comm K]
      map_smul' := by
        intro r v
        rw [map_smul,rp_comm,rp_smul,rp_comm]
        rfl
      cont := by
        simp only [rp]
        fun_prop }
    map_add' := by
      intro K L
      ext v
      exact rp_add _ _ _
    map_smul' := by
      intro r K
      ext v
      exact rp_smul _ _ _ }

omit [Nonempty n] in
@[simp] lemma gradient_apply (A : E →L[ℝ] Mat n) (K : Mat n) (v : E) :
    gradient A K v = rp (A v) K := rfl

omit [DecidableEq n] [Nonempty n] in
lemma moment_eval (X : Mat n) (H : Ω → Mat n) (y : Ω → ℝ) :
    rp X (moment H y) = ∑ i, y i * rp (H i) X := by
  rw [moment,rp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [rp_smul,rp_comm]

omit [DecidableEq n] [Nonempty n] in
lemma score_report {H : Ω → Mat n} (hx : X = U * Uᴴ) (hd : D = W * Uᴴ + U * Wᴴ)
    (hh : ∀ i, (H i).PosSemidef) (ht : rp (∑ i, H i) D = 0) :
    ∃ y : Ω → ℝ, rp X (moment H y) = 0 ∧ rp X (Reset.second H y) ≤ 1 ∧
      rp D (moment H y) = √(oneFisher H X D) := by
  let j := oneFisher H X D
  let s := fun i => rp (H i) D / rp (H i) X
  have hs (i : Ω) : rp (H i) X * s i = rp (H i) D := outcome_score hx hd (hh i)
  have he : ∑ i, s i * rp (H i) D = j := by
    apply Finset.sum_congr rfl
    intro i _
    change (rp (H i) D / rp (H i) X) * _ = _
    rw [div_mul_eq_mul_div,sq]
  have hv : ∑ i, s i ^ 2 * rp (H i) X = j := by
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    rw [sq,mul_assoc,mul_comm (s i) (rp (H i) X),hs]
  refine ⟨fun i => s i / √j,?_,?_,?_⟩
  · rw [moment_eval]
    simp only [div_mul_eq_mul_div,← Finset.sum_div]
    rw [← zero_div (√j)]
    congr 1
    rw [← ht,rp_comm,rp_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm,hs,rp_comm]
  · rw [Reset.second,moment_eval]
    simp only [div_pow,div_mul_eq_mul_div,← Finset.sum_div,hv]
    have hj : 0 ≤ j := oneFisher_nonneg hh (by rw [hx];exact posSemidef_self_mul_conjTranspose _) D
    rw [Real.sq_sqrt hj]
    rcases hj.eq_or_lt with h|h
    · simp [← h]
    · exact (div_self h.ne').le
  · rw [moment_eval]
    simp only [div_mul_eq_mul_div,← Finset.sum_div,he,Real.div_sqrt]
    rfl

omit [Nonempty n] in
lemma Surface.fixed_total (h : Surface V f A) (hf : tester V F) (v : E) :
    rp F (A v) = 0 := by
  obtain ⟨_,_,hx,_,_⟩ := square_data (h.valid 0).1
  obtain ⟨_,_,_,_,ht,_⟩ := curve_data (by norm_num : (0:ℝ) ∈ Set.Ioo (-1) 1)
    (fun x _ => h.valid (x • v)) (h.slope v) ((at_origin f v).trans hx)
  exact ht _ hf

theorem Surface.response_star (h : Surface V f A) (hx : f 0 = U * Uᴴ)
    (hp : (U * G).IsHermitian) (hu : U * G * U = U) (v : E) :
    ∃ K ∈ compactReports V (f 0) U G, gradient A K v = √(jStar V (f 0) (A v)) := by
  obtain ⟨W,hd⟩ := h.amplitude hx v
  obtain ⟨H,hh,ht,hf,he,_⟩ := regular_optimum h.proper hx ⟨W,hd⟩
  obtain ⟨y,hm,hy,hj⟩ := score_report hx hd hh (h.fixed_total ht v)
  have hb := reported_sum hh y
  refine ⟨_,compress hp hu hx ⟨ht,hf⟩ hb hm hy,?_⟩
  rw [gradient_apply,complete_agrees hp hu (moment_swap hb).1 hd,← he]
  exact hj

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
