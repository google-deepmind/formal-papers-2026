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

public import Papers.quantum_learning_and_measurement.GatePairScore

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A measurement optimal for every declared continuation

The two resulting rank-one matrices have opposite likelihood gaps.
Their overlap per unit trace is the original one on each nonzero
branch. Consequently a classical record suffices for any fixed
future product of overlaps.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

namespace Gram

/-- `flip` is given by `⟨G.b,G.a,G.c,G.hb,G.ha,G.hc,G.bound.trans_eq (mul_comm ..)⟩`. -/
def flip (G : Gram) : Gram :=
  ⟨G.b,G.a,G.c,G.hb,G.ha,G.hc,G.bound.trans_eq (mul_comm ..)⟩

/-- `favor` in A measurement optimal for every declared continuation. -/
def favor (G : Gram) : Gram where
  a := (G.mass + G.score 1)/2
  b := (G.mass - G.score 1)/2
  c := G.c
  ha := div_nonneg (add_nonneg G.mass_nonneg (G.score_nonneg _)) (by norm_num)
  hb := div_nonneg (sub_nonneg.mpr (G.score_le _)) (by norm_num)
  hc := G.hc
  bound := by nlinarith [G.score_sq zero_le_one le_rfl]

theorem favor_rank (G : Gram) : G.favor.c ^ 2 = G.favor.a * G.favor.b := by
  unfold favor
  dsimp only
  nlinarith [G.score_sq zero_le_one le_rfl]

theorem scale_rank {G : Gram} (hr : G.c ^ 2 = G.a * G.b) {x : ℝ} (hx : 0 ≤ x) :
    (G.scale x hx).c^2 = (G.scale x hx).a * (G.scale x hx).b := by
  simp only [scale,mul_pow,hr]
  ring

theorem mix_weight (G : Gram) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ (2*x-1)*G.score 1 = G.a-G.b := by
  have hl := abs_le.mp G.gap_le
  rcases (G.score_nonneg 1).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  · have ht : 0 < 2*G.score 1 := by positivity
    refine ⟨(G.score 1 + (G.a-G.b))/(2*G.score 1),div_nonneg (by linarith) ht.le,
      (div_le_one ht).mpr (by linarith),?_⟩
    field_simp
    ring

theorem balanced (G : Gram) :
    ∃ P Q, G.Split P Q ∧ P.c ^ 2 = P.a*P.b ∧ Q.c ^ 2 = Q.a*Q.b ∧
      (P.a-P.b)+(Q.b-Q.a) = G.score 1 ∧
      ∀ k, P.score k + Q.score k = G.score k := by
  obtain ⟨x,hx,hu,hm⟩ := G.mix_weight
  have hy := sub_nonneg.mpr hu
  refine ⟨G.favor.scale x hx,G.favor.flip.scale (1-x) hy,?_,
    scale_rank G.favor_rank hx,
    scale_rank (G := G.favor.flip) (G.favor_rank.trans (mul_comm ..)) hy,?_,?_⟩
  · constructor <;> simp only [scale,flip,favor,mass] <;> nlinarith
  · simp only [scale,flip,favor]
    ring
  · intro k
    have hf : G.favor.mass = G.mass := by
      change (G.mass + G.score 1)/2 + (G.mass - G.score 1)/2 = _
      ring
    have he : G.favor.flip.mass = G.mass := (add_comm ..).trans hf
    rw [score_scale,score_scale,score,score,score,hf,he]
    change x * Real.sqrt (G.mass^2-(2*k*G.c)^2) +
      (1-x)*Real.sqrt (G.mass^2-(2*k*G.c)^2) = _
    ring

end Gram

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
