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

public import Papers.quantum_learning_and_measurement.ResetBridgeLabelSource

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Data processing and arbitrary real reports for one draw
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Labels

universe u v w
variable {n : Type u} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
  {Ω : Type v} [Fintype Ω] {Λ : Type w} [Fintype Λ] {M : ℕ}

variable {H : Ω → Mat n} {F : Mat n} (s : Source Λ V)


lemma complete {p x : ℝ} (hp : 0 ≤ p) (hx : p = 0 → x = 0) (a h : ℝ) :
    2*a*(h*x) ≤ a^2*(x^2/p) + h^2*p := by
  rcases hp.eq_or_lt with rfl | hpos
  · simp [hx rfl]
  · rw [← mul_div_assoc,div_add',le_div_iff₀ hpos] <;>
      first | nlinarith only [sq_nonneg (a*x-h*p)] | exact hpos.ne'

lemma score_loss (p x : ℝ) : 2 * (x/p) * x - (x/p)^2 * p = x^2/p := by
  by_cases hp : p = 0
  · simp [hp]
  · field_simp
    ring

theorem Source.effect (hf : F.PosSemidef) :
    (rp F s.D)^2 / rp F s.X ≤ ∑ z, (s.d z)^2/s.p z * rp F (s.Z z) := by
  let h := rp F s.D / rp F s.X
  have he : (rp F s.D)^2 / rp F s.X = 2*h*rp F s.D - h^2*rp F s.X :=
    (score_loss _ _).symm
  rw [he,s.slope,s.measure,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have hb := complete (x:=s.d z) (s.positive z).le (fun hz => False.elim ((s.positive z).ne' hz))
    1 h
  have hc := mul_le_mul_of_nonneg_right hb (rp_nonneg hf (s.valid z).1)
  linarith only [hc]

theorem Source.one_upper (hh : ∀ y, (H y).PosSemidef) (ht : tester V (∑ y, H y)) :
    oneFisher H s.X s.D ≤ s.K := by
  refine (Finset.sum_le_sum (s:=Finset.univ) fun y _ => s.effect (hh y)).trans_eq ?_
  rw [Finset.sum_comm,Source.K]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : ∑ y, rp (H y) (s.Z z) = 1 := by
    rw [← ht.rp_eq (s.valid z),rp_sum]
    exact Finset.sum_congr rfl fun _ _ => rp_comm _ _
  rw [← Finset.mul_sum,he,mul_one]

theorem Source.one_bounded : BddAbove (oneValues V s.X s.D) := by
  refine ⟨s.K,?_⟩
  rintro _ ⟨_,_,hh,ht,rfl⟩
  exact s.one_upper hh ht

theorem Source.single (hh : ∀ y, (H y).PosSemidef) (ht : tester V (∑ y, H y)) :
    oneFisher H s.X s.D ≤ s.J :=
  le_csSup s.one_bounded (oneFisher_mem hh ht _ _)

variable [Nonempty n]

theorem Source.J_range (hv : traceless V) : 0 ≤ s.J ∧ s.J ≤ s.K := by
  have h := oneValues_nonempty hv s.X s.D
  obtain ⟨_,_,_,hh,ht,rfl⟩ := h
  refine ⟨(oneFisher_nonneg hh s.nominal.1 _).trans (s.single hh ht),?_⟩
  apply csSup_le (oneValues_nonempty hv s.X s.D)
  rintro _ ⟨_,_,hh,ht,rfl⟩
  exact s.one_upper hh ht

end QuantumLearning.Reset.Labels

end

end Papers.quantum_learning_and_measurement
