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

public import Papers.quantum_learning_and_measurement.ResetBridgeInitial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Reduction of two endings at the root to one split and two product scores
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Window
variable (w : Window)
variable {S T G : Gram}


/-- `suffixes` is given by `w.tree (Tree.chain w.γ l) (Tree.chain w.γ r)`. -/
def suffixes (l r : List ℕ) := w.tree (Tree.chain w.γ l) (Tree.chain w.γ r)

/-- `objective` is given by `S.branchValue (Tree.product w.γ l) + (T.calls w.γ w.B).branchValue
(Tree.product w.γ r)`. -/
def objective (l r : List ℕ) (S T : Gram) :=
  S.branchValue (Tree.product w.γ l) +
    (T.calls w.γ w.B).branchValue (Tree.product w.γ r)

theorem root_reward (l r : List ℕ) (a : Bool) (G S T : Gram)
    (h : G.a = G.c ∧ G.b = G.c) :
    w.reward (Tree.chain w.γ l) (Tree.chain w.γ r) a G S T =
      G.mass * w.objective l r S T := by
  rw [reward,Tree.chain_score,Tree.chain_score,Gram.prior_reward h,
    Gram.prior_reward h,objective,mul_add]

lemma root_lower (l r : List ℕ) (a : Bool) (h : w.opening.Split S T) :
    w.objective l r S T ≤ (w.suffixes l r).value a false Tree.prior := by
  have hh := w.lower (Tree.chain w.γ l) (Tree.chain w.γ r) a Tree.prior h
  have hm : Tree.prior.mass = 1 := by
    change (1/2:ℝ)*1+1/2*1 = 1
    ring
  rwa [w.root_reward l r a _ _ _ ⟨rfl,rfl⟩,hm,one_mul] at hh

theorem root_maximum (l r : List ℕ) (a : Bool) :
    IsGreatest {x | ∃ S T, w.opening.Split S T ∧ w.objective l r S T = x}
      ((w.suffixes l r).value a false Tree.prior) := by
  constructor
  · obtain ⟨P,S,T,hP,hT,he⟩ := w.branches (Tree.chain w.γ l) (Tree.chain w.γ r) a Tree.prior
    let f := fun i => w.objective l r (S i) (T i)
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    refine ⟨S j,T j,hT j,le_antisymm (w.root_lower l r a (hT j)) ?_⟩
    rw [suffixes,he]
    refine le_trans ?_ (show (∑ i, (P i).mass*f j) ≤ f j by
      rw [← Finset.sum_mul,Gram.prior_mass hP,one_mul])
    refine Finset.sum_le_sum fun i hi => ?_
    rw [w.root_reward l r a _ _ _ (Gram.prior_parts hP i)]
    exact mul_le_mul_of_nonneg_left (hj i hi) (P i).mass_nonneg
  · rintro _ ⟨S,T,h,rfl⟩
    exact w.root_lower l r a h

end Window
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
