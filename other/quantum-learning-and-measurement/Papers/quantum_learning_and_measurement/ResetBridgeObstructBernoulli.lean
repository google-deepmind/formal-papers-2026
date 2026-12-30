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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructAffinity

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}


lemma one_minus_pow (hp : 0 ≤ p) (N : ℕ) :
    1 - p^N ≤ N * (1-p) := by
  have h := one_add_mul_le_pow (by linarith : -2 ≤ p - 1) N
  rw [show 1 + (p - 1) = p by ring] at h
  linarith only [h]

lemma root_chi (hp : 0 < p) (hq : 0 ≤ q) :
    (√p - √q)^2 ≤ (p-q)^2 / p := by
  have he : p-q = (√p - √q)*(√p + √q) := by
    nlinarith only [Real.sq_sqrt hp.le, Real.sq_sqrt hq]
  rw [le_div_iff₀ hp,he,mul_pow]
  exact mul_le_mul_of_nonneg_left
    ((Real.sq_sqrt hp.le).symm.le.trans (pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_right (by positivity)) _)) (sq_nonneg _)

lemma bit_chi (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    Hsq (bit p) (bit q) ≤ (p-q)^2 / (p*(1-p)) := by
  rw [Hsq,Fintype.sum_bool]
  have h := sub_pos.mpr hp.2
  refine (add_le_add (root_chi hp.1 hq.1) (root_chi h (sub_nonneg.mpr hq.2))).trans_eq ?_
  have := hp.1
  field_simp
  ring

omit [Nonempty n] [Fintype n] in
theorem Strategy.rare_Hsq (h : Strategy V R α N P)
    (ha : proc V A) (hb : proc V B) (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (hd : ∀ y, d y ∈ Set.Icc (0 : ℝ) 1) :
    Hsq (bit (P (blend A B p) d)) (bit (P (blend A B q) d)) ≤ N * Hsq (bit p) (bit q) := by
  have hx : proc V (blend A B p) := ha.blend hb hp.1.le hp.2
  have hy : proc V (blend A B q) := ha.blend hb hq.1.le hq.2
  rw [(bit_mass (h.unit hx d hd)).Hsq_eq (bit_mass (h.unit hy d hd)),
    (bit_mass ⟨hp.1.le,hp.2⟩).Hsq_eq (bit_mass ⟨hq.1.le,hq.2⟩)]
  have h1 := one_minus_pow (aff_nonneg (bit p) (bit q)) N
  have h2 := h.affinity ha hb hp hq hd
  unfold Compete.affinity at h2
  linarith only [h1,h2]

omit [Nonempty n] [Fintype n] in
theorem Strategy.rare_advantage (h : Strategy V R α N P)
    (ha : proc V A) (hb : proc V B) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (hd : ∀ y, d y ∈ Set.Icc (0 : ℝ) 1) :
    (P (blend A B p) d - P (blend A B q) d)^2 ≤ 4 * (N * ((p-q)^2 / (p*(1-p)))) := by
  exact (event_gap (h.unit (ha.blend hb hp.1.le hp.2.le) d hd)
    (h.unit (ha.blend hb hq.1.le hq.2) d hd)).trans (mul_le_mul_of_nonneg_left
      ((h.rare_Hsq ha hb ⟨hp.1,hp.2.le⟩ hq hd).trans (mul_le_mul_of_nonneg_left
        (bit_chi hp ⟨hq.1.le,hq.2⟩) (by positivity))) (by norm_num))

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
