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

public import Papers.quantum_learning_and_measurement.ResetBridgeWindowPath

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact two-ending recursion with arbitrary descendant trees
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Window
variable (w : Window)
variable {S T G : Gram}


/-- `next` is given by `if i = w.early then A else if i = w.late then B else .done`. -/
def next (A B : Tree) (i : Fin w.L) := if i = w.early then A else if i = w.late then B else .done

/-- `tree` is given by `Tree.node w.menu (w.next A B)`. -/
def tree (A B : Tree) := Tree.node w.menu (w.next A B)

/-- `reward` is given by `A.value a false ((G.keep a).schur S) + B.value a false ((G.keep a).schur
(T.calls w.γ w.B))`. -/
def reward (A B : Tree) (a : Bool) (G S T : Gram) :=
  A.value a false ((G.keep a).schur S) + B.value a false ((G.keep a).schur (T.calls w.γ w.B))

lemma after_eq (A B : Tree) (a : Bool) (G : Gram) (p : w.Path) :
    Tree.after (m := w.menu) (w.next A B) a false G p =
      A.value a false ((G.keep a).schur (p.stop w.early)) +
      B.value a false ((G.keep a).schur (p.stop w.late)) := by
  let f : Fin w.L → ℝ := fun i => (w.next A B i).value a false ((G.keep a).schur (p.stop i))
  change (∑ i, f i) = _
  have he : (∑ i, f i) = ∑ i ∈ ({w.early,w.late} : Finset _), f i := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro i _ hi
    have hn : ¬ (i = w.early ∨ i = w.late) := by simpa using hi
    unfold f
    rw [p.forbidden i hn,Gram.schur_zero,Tree.at_zero]
  rw [he,Finset.sum_pair w.ordered.ne]
  simp only [f,next,ite_true,ite_eq_right w.ordered.ne']

theorem branches (A B : Tree) (a : Bool) (G : Gram) :
    ∃ P S T : Fin 3 → Gram, G.Parts P ∧ (∀ i, w.opening.Split (S i) (T i)) ∧
      (w.tree A B).value a false G =
        ∑ i, w.reward A B a (P i) (S i) (T i) := by
  obtain ⟨P,p,hP,_,he⟩ := Tree.recursion w.menu (w.next A B) a false G
  refine ⟨P,fun i => (p i).stop w.early,fun i => (p i).live w.early.succ,hP,
    fun i => (w.path_split (p i)).1,he.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  exact (w.after_eq _ _ _ _ (p i)).trans (by rw [(w.path_split (p i)).2]; rfl)

theorem lower (A B : Tree) (a : Bool) (G : Gram) (h : w.opening.Split S T) :
    w.reward A B a G S T ≤ (w.tree A B).value a false G := by
  refine le_trans ?_ (Tree.single (m := w.menu) (next := w.next A B) (G := G)
    (p := w.plan h) (a := a) (d := false) (fun hh => (Bool.false_ne_true hh).elim))
  rw [w.after_eq A B a G (w.plan h)]
  change _ ≤ A.value a false ((G.keep a).schur ((w.plan h).stop w.early)) + _
  rw [w.plan_early h,w.plan_late h]
  exact le_rfl

end Window
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
