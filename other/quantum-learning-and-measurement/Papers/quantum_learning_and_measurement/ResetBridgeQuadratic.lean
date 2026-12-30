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

public import Papers.quantum_learning_and_measurement.ResetBridgeLorentz

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Quadratic upper bound for a binary split

The spread may be any nonnegative upper enclosure. The determinant
argument avoids selecting eigenvectors at degeneracies.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P Q : Gram} {x d p : ℝ} {γ : Angle} {t : Tree}


lemma roots (G P : Gram) :
    ∃ z : ℝ, z ∈ Set.Icc (0:ℝ) 1 ∧
      (pairing G P+radius G P)*z^2 = pairing G P-radius G P ∧
      (pairing G P+radius G P)*z = G.gap*P.gap := by
  have hr : 0 ≤ radius G P := Real.sqrt_nonneg _
  have hp := radius_le G P
  have ht := hr.trans hp
  have h₀ := add_nonneg ht hr
  have h₁ : (pairing G P+radius G P)*(pairing G P-radius G P) = (G.gap*P.gap)^2 := by
    linarith only [radius_sq G P]
  rcases h₀.eq_or_lt with he|he
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,by linarith only [he,hp,ht,hr],?_⟩
    rw [← he,zero_mul]
    rw [← he,zero_mul] at h₁
    nlinarith only [h₁]
  let z := Real.sqrt ((pairing G P-radius G P)/(pairing G P+radius G P))
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hu : z ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one he).mpr (by linarith only [hr]))
  have hs : (pairing G P+radius G P)*z^2 = pairing G P-radius G P := by
    rw [show z^2 = _ from Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hp) he.le),
      mul_div_cancel₀ _ he.ne']
  refine ⟨z,⟨hz,hu⟩,hs,(sq_eq_sq₀ (mul_nonneg he.le hz)
    (mul_nonneg G.gap_nonneg P.gap_nonneg)).mp ?_⟩
  rw [mul_pow,sq (pairing G P+radius G P),mul_assoc,hs,h₁]

/-- `quadratic` is given by `(v+s)/2 + (v-s)/2*z^2 + t*z`. -/
def quadratic (v s t z : ℝ) := (v+s)/2 + (v-s)/2*z^2 + t*z

lemma quadratic_mono {v s s' t z : ℝ} (hs : s ≤ s') (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    quadratic v s t z ≤ quadratic v s' t z := by
  unfold quadratic
  linarith only [mul_nonneg (sub_nonneg.mpr hs)
    (sub_nonneg.mpr (pow_le_pow_left₀ hz.1 hz.2 2))]

theorem split_quadratic {f : Face} {s t c : ℝ} (h : G.Split P Q)
    (hg : 0 < G.gap) (hs : 0 ≤ s) (hu : spreadSq f G ≤ s ^ 2)
    (hc : 0 ≤ c) (hb : ∀ z ∈ Set.Icc (0 : ℝ) 1, quadratic (f.fee G) s (t * G.gap) z ≤ c) :
    f.fee P + t*P.gap ≤ c := by
  obtain ⟨z,hz,hz',he⟩ := roots G P
  obtain ⟨ht,hr⟩ := radius_split h
  have hp : 0 ≤ pairing G P+radius G P :=
    add_nonneg ((Real.sqrt_nonneg _).trans (radius_le G P)) (Real.sqrt_nonneg _)
  have hl : pairing G P+radius G P ≤ G.gap^2 := by
    linarith only [radius_le G Q,ht,hr]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hg)
  have hv := mul_le_mul_of_nonneg_left (hb z hz) hp
  unfold quadratic at hv
  linarith only [hv,trace_bound hs hu P,mul_le_mul_of_nonneg_right hl hc,
    congrArg (fun x => (f.fee G-s)*x) hz',congrArg (fun x => t*G.gap*x) he]

lemma quadratic_max {v s t z : ℝ} (ht : 0 ≤ t) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    quadratic v s t z ≤ if -t ≤ v-s then v+t else (v+s-t^2/(v-s))/2 := by
  unfold quadratic
  split
  case isTrue h =>
    have h₁ := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hz.1 hz.2 2))
    linarith only [h₁,mul_nonneg ht (sq_nonneg (1-z))]
  case isFalse h =>
    have h₁ : v-s < 0 := by linarith
    apply le_of_mul_le_mul_left _ (neg_pos.mpr h₁)
    linarith only [sq_nonneg ((v-s)*z+t),div_mul_cancel₀ (t^2) h₁.ne]

end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
