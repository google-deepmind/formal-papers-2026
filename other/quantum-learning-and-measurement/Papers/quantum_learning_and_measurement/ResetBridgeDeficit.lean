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

public import Papers.quantum_learning_and_measurement.ResetBridgeQuotient

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Overlap deficit at a block with an arbitrary split after every call

The signal is computed with the actual mean survival of the two hypotheses.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

open Envelope
variable {m : Menu} {next : Fin m.L → Tree}


lemma Gram.drop_bound (G : Gram) (γ : Angle) {S : ℝ}
    (hs : 0 ≤ S) (he : G.weight - G.c ≤ S ^ 2 / 2) :
    G.c - (G.step γ).c ≤ S*(γ.θ*Real.sqrt G.weight) + (γ.θ*Real.sqrt G.weight)^2/2 := by
  have hw := G.weight_nonneg
  have ha : Real.sqrt (G.a*G.b - G.c^2) ≤ S*Real.sqrt G.weight := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hw]
    have hp : G.a*G.b ≤ G.weight^2 := by
      unfold weight mass
      nlinarith only [sq_nonneg (G.a-G.b)]
    linarith only [hp,sq_nonneg (G.weight-G.c),mul_le_mul_of_nonneg_right he hw]
  have hc : G.c * (1-γ.θ^2/2) ≤ G.c * γ.k :=
    mul_le_mul_of_nonneg_left Real.one_sub_sq_div_two_le_cos G.hc
  have hb : Real.sqrt (G.a*G.b-G.c^2)*γ.s ≤ S*Real.sqrt G.weight*γ.θ :=
    mul_le_mul ha (Real.sin_le γ.nonneg) γ.hs (by positivity)
  refine le_trans (sub_le_sub_left (le_max_right _ _) _) ?_
  rw [mul_pow,Real.sq_sqrt hw]
  linarith only [hc,hb,mul_le_mul_of_nonneg_right G.c_le (sq_nonneg γ.θ)]

namespace Plan

variable (p : m.Path)

/-- `meanLaw` is given by `(p.stop i).weight`. -/
def meanLaw (p : m.Path) (i : Fin m.L) : ℝ := (p.stop i).weight

lemma legal : m.Law p.meanLaw := by
  refine ⟨fun i => (p.stop i).weight_nonneg,p.sum_weight,fun i hi => ?_⟩
  rw [meanLaw,p.forbidden _ hi]
  change ((0:ℝ)+0)/2 = 0
  ring

lemma survival (k : Fin (m.L + 1)) : tailMass p.meanLaw k = (p.live k).weight := by
  induction k using Fin.reverseInduction with
  | last =>
    rw [tailMass_last,p.last]
    change (0:ℝ) = (0+0)/2
    ring
  | cast i ih =>
    rw [tail_next,ih]
    exact (Gram.weight_split (p.split i)).symm

/-- `loss` is given by `1 - (p.live k).c - ∑ i ∈ past k, (p.stop i).c`. -/
def loss (p : m.Path) (k : Fin (m.L + 1)) : ℝ :=
  1 - (p.live k).c - ∑ i ∈ past k, (p.stop i).c

lemma live_loss (k : Fin (m.L + 1)) : (p.live k).weight - (p.live k).c ≤ p.loss k := by
  have h := tail_past p.meanLaw k
  rw [p.legal.2.1,p.survival] at h
  have he : (∑ i ∈ past k, (p.stop i).c) ≤ ∑ i ∈ past k, p.meanLaw i :=
    Finset.sum_le_sum fun i _ => (p.stop i).c_le
  unfold loss
  linarith only [h,he]

lemma loss_bound (k : Fin (m.L + 1)) : p.loss k ≤ (m.earned p.meanLaw k)^2/2 := by
  induction k using Fin.induction with
  | zero =>
    rw [loss,p.first,m.earned_zero,past_zero,Finset.sum_empty]
    change (1:ℝ)-1-0 ≤ 0^2/2
    norm_num
  | succ i ih =>
    have h := (p.live i.castSucc).drop_bound (m.γ i) (m.earned_range p.meanLaw _).1
      ((p.live_loss i.castSucc).trans ih)
    rw [(p.split i).cross] at h
    rw [loss,sum_past_succ,m.earned_next,p.survival]
    unfold loss at ih
    linarith only [ih,h]

theorem deficit : 1 - (∑ i, (p.stop i).c) ≤ (m.signal p.meanLaw)^2/2 := by
  have h := p.loss_bound (Fin.last _)
  rw [loss,p.last,past_last,m.earned_last] at h
  change 1 - 0 - (∑ i, (p.stop i).c) ≤ _ at h
  rwa [sub_zero] at h

end Plan
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
