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

public import Papers.quantum_learning_and_measurement.ResetBridgeChain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# At a fresh prior a boundary split can only randomize the continuation
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gram

variable {ι : Type} [Fintype ι] {P : ι → Gram}

theorem prior_mass (h : Tree.prior.Parts P) : (∑ i, (P i).mass) = 1 := by
  simp only [mass,Finset.sum_add_distrib,← h.left,← h.right]
  change (1/2:ℝ)*1+1/2*1 = 1
  ring

theorem prior_parts (h : Tree.prior.Parts P) (i : ι) :
    (P i).a = (P i).c ∧ (P i).b = (P i).c := by
  have hs : (∑ i, ((P i).mass-2*(P i).c)) = 0 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,prior_mass h,← h.cross]
    change (1:ℝ)-2*(1/2*1) = 0
    ring
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sub_nonneg.mpr (P i).twice_le)).mp hs i (Finset.mem_univ _)
  unfold mass at he
  have hb := (P i).bound
  have hd : (P i).a = (P i).b := by
    nlinarith only [hb,sq_nonneg ((P i).a-(P i).b),
      congrArg (fun x => x^2) (sub_eq_zero.mp he)]
  constructor <;> linarith only [he,hd]

/-- `branchValue` is given by `Real.sqrt (G.weight^2-(k*G.c)^2)`. -/
def branchValue (G : Gram) (k : ℝ) := Real.sqrt (G.weight^2-(k*G.c)^2)

theorem prior_reward {G : Gram} (h : G.a = G.c ∧ G.b = G.c) (a : Bool)
    (S : Gram) (k : ℝ) :
    ((G.keep a).schur S).score k = G.mass * S.branchValue k := by
  have he : G.c^2 = G.a*G.b := by rw [h.1,h.2,sq]
  rw [keep_rank_one a he,branchValue,← Real.sqrt_mul_self G.mass_nonneg,
    ← Real.sqrt_mul (mul_nonneg G.mass_nonneg G.mass_nonneg)]
  simp only [score,mass,schur,h.1,h.2,weight]
  ring_nf

end Gram
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
