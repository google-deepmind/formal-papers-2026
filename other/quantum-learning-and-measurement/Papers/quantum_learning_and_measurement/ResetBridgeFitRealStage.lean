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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitReliable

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

namespace Fit

variable {Ω : Type} [Fintype Ω] {H : Ω → Mat n} {f : Ω → ℝ}
variable {h η ξ : ℝ}

variable {α β γ ι : Type} {R N M : ℕ}


omit [Nonempty n] in
lemma enough_real {W : Mat n} (hh : 0 < h) (hy : proc V Y)
    (hc : Comparable V h X Y)
    (he : ∀ q ∈ reports V, normalizedMean Y h q (X - W) ^ 2 ≤ h ^ 2 / 128) :
    Accurate V h X W := by
  intro q hq
  have ht := he q hq
  have hd := denom_pos hy hh hq
  rw [normalizedMean,mean,rp_sub,div_pow,Real.sq_sqrt hd.le,div_le_iff₀ hd] at ht
  refine ht.trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left (hc _ hq).2 (sq_nonneg h)]

theorem real_stage (hv : traceless V) (hp : 0 < dim V) (hr : 0 < R)
    (hh : 0 < h) (hy : proc V Y) (hk : 0 < k)
    (hc : 2048 * dim V ≤ (k : ℝ) * h ^ 2 * ξ) :
    ∃ p : Eval n (Model V), Lab V R (Fintype.card (Slots V)*k) p ∧
      ∀ X, proc V X → Comparable V h X Y →
        p X (miss (fun W => Accurate V h X W.val)) ≤ ξ := by
  obtain ⟨v,hv0,hv1⟩ := real_design hv hp hy hh
  choose p hp' hg using fun i => real_trial hr (hv0 i) hy hh
  obtain ⟨q,hq,he⟩ := collect hk p hp'
  rw [mul_one] at hq
  let a := fun X i => normalizedMean Y h (v i) X
  have ha (i) : Continuous (fun X => a X i) :=
    (continuous_rp _).div_const _
  obtain ⟨p',hp'',hrisk⟩ := reliable (compact_processes hv)
    ⟨1,proc_one V⟩ (fun _ h => h) ha hq
  refine ⟨p',hp'',fun X hx hxy => ?_⟩
  apply hrisk X hx _ (h^2/512) ξ (by positivity)
  · intro W _ hW
    apply enough_real hh hy hxy
    intro q hq
    refine (hv1 _ hq _ (difference hx W.prop)).trans ?_
    have hs : ∑ i, normalizedMean Y h (v i) (X-W.val) ^ 2 =
        errors Finset.univ (a X) (a W.val) := by
      simp only [errors,risk,a,normMean_sub,Real.norm_eq_abs,sq_abs,sub_sq_comm]
    rw [hs]
    linarith only [hW]
  refine (he X hx (a X) 2 (by norm_num) (fun i => hg i X hx hxy)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [hc]

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
