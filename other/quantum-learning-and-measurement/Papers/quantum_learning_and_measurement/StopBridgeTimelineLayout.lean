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

public import Papers.quantum_learning_and_measurement.StopBridgeGradientSide
public import Papers.quantum_learning_and_measurement.StopBridgeSublists
public import Papers.quantum_learning_and_measurement.StopBridgePhaseLaboratory

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge.Timeline
open StopHull StopTail Prices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m n k i j : ℕ} {F : Set (List ℕ)} {t u : Tree} {d : Choices} {c : ℕ → Tree}
  {a : ℕ → Gate E} {v : E} {p q : ℕ → ℝ} {D : Finset ℕ}
/-- `block` is given by `⟨d.count,d.pos,d.grid,fun j => a (k+j)⟩`. -/
def block (a : ℕ → Gate E) (k : ℕ) (d : Choices) : Block E :=
  ⟨d.count,d.pos,d.grid,fun j => a (k+j)⟩

/-- `install` in the companion construction. -/
def install (a : ℕ → Gate E) : Tree → ℕ → Layout E
  | .endRun,_ => .done
  | .node d c,k =>
    .node (block a k d) (fun i => install a (c (d.atIndex i)) (k + d.atIndex i))

theorem choices_ext {d e : Choices} (h : d.set = e.set) : d = e := by
  cases d
  cases e
  cases h
  rfl

theorem same (a : ℕ → Gate E) (h : t.allowed = u.allowed) : install a t = install a u := by
  induction t generalizing u with
  | endRun =>
    cases u with
    | endRun => rfl
    | node d c =>
      have hh : [] ∈ (Prices.Tree.node d c).allowed := by rw [← h]; simp [Tree.allowed]
      exact False.elim (Tree.nil_forbidden hh)
  | node d c ih =>
    cases u with
    | endRun =>
      have hh : [] ∈ (Prices.Tree.node d c).allowed := by rw [h]; simp [Tree.allowed]
      exact False.elim (Tree.nil_forbidden hh)
    | node e b =>
      have he := Tree.head_inclusion h.subset
      have hd := Tree.head_inclusion h.symm.subset
      have hh : e = d := choices_ext (Subset.antisymm hd.1 he.1)
      subst e
      funext k
      rw [install,install]
      apply congrArg (Layout.node (block a k d))
      funext i
      have hc := ih (d.atIndex i) (u:=b (d.atIndex i))
        (Set.Subset.antisymm (he.2 _ (d.mem i)) (hd.2 _ (d.mem i)))
      exact congrFun hc _

/-- `policy` is given by `install a h.realized.choose k`. -/
def policy (a : ℕ → Gate E) (k : ℕ) (h : Family m F) := install a h.realized.choose k

theorem policy_eq (a : ℕ → Gate E) (k : ℕ) (h : Family m F)
    (ht : t.allowed = F) : policy a k h = install a t k :=
  congrFun (same a (h.realized.choose_spec.trans ht.symm)) _

end QuantumLearning.StopBridge.Timeline
end

end Papers.quantum_learning_and_measurement
