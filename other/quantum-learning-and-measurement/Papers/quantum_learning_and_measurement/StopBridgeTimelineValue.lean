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

public import Papers.quantum_learning_and_measurement.StopBridgeTimelineReward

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
/-- `opportunities` is given by `payoff a k n v D R '' {q | Weights D q}`. -/
def opportunities (a : ℕ → Gate E) (k n : ℕ) (v : E) (D : Finset ℕ) (R : ℕ → ℝ) :=
  payoff a k n v D R '' {q | Weights D q}

theorem greatest (a : ℕ → Gate E) (k : ℕ) (v : E) (hn : d.last ≤ n)
    (C : ℕ → Layout E) :
    IsGreatest (opportunities a k n v d.set (fun i => (C i).value v))
      ((Layout.node (block a k d) (fun i => C (d.atIndex i))).value v) := by
  constructor
  · let p := Layout.choice (block a k d) (fun i => C (d.atIndex i)) v
    have he (i : Fin d.count) : p i = d.unload p (d.atIndex i) := (d.inverse p i).symm
    exact ⟨_,d.unload_law (Layout.chosen (block a k d) (fun i => C (d.atIndex i)) v),
      ((Layout.bellman (block a k d) (fun i => C (d.atIndex i)) v).trans
        (evaluate he hn C)).symm⟩
  rintro _ ⟨q,hq,rfl⟩
  have he (i : Fin d.count) : d.load q i = q (d.atIndex i) := by
    rw [Choices.load,Choices.point_at]
  exact (evaluate he hn C).symm.trans_le
    (Layout.upper (block a k d) (fun i => C (d.atIndex i)) v (d.load_law hq))

theorem install_value (a : ℕ → Gate E) (k : ℕ) (v : E) (hn : d.last ≤ n)
    (c : ℕ → Tree) :
    IsGreatest (opportunities a k n v d.set (fun i => (install a (c i) (k+i)).value v))
      ((install a (.node d c) k).value v) :=
  greatest a k v hn fun i => install a (c i) (k+i)

theorem eq_of_agree {R R' : ℕ → ℝ} (h : ∀ i ∈ D, R i = R' i) :
    opportunities a k n v D R = opportunities a k n v D R' := by
  have he : payoff a k n v D R = payoff a k n v D R' := by
    funext q
    exact congrArg (_+·) (sum_congr rfl fun i hi => congrArg (q i * ·) (h i hi))
  rw [opportunities,opportunities,he]

end QuantumLearning.StopBridge.Timeline
end

end Papers.quantum_learning_and_measurement
