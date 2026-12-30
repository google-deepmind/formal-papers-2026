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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineChoices

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Replacing trials by private mixtures with the same laws on selected models
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Info
open ProductTest Samples

variable {X Y J O I U : Type} [Fintype J] [Fintype U]
    {x : J → X} {y : J → Y} {S : Menu X} {T : Menu Y} {r N k : ℕ}
    {f : I → O → ℝ} {K : X → I → ℝ}

theorem Policy.finiteChoice (w : Law U) {Q : U → X → I → ℝ}
    (h : ∀ u, Policy S f r N (Q u)) :
    Policy S f r N (fun z i => w.avg fun u => Q u z i) := by
  let e := (Fintype.equivFin U).symm
  let W : Law (Fin (Fintype.card U)) := ⟨fun u => w.p (e u),fun u => w.pos _,
    (e.sum_comp w.p).trans w.total⟩
  have he (z i) : w.avg (fun u => Q u z i) = W.avg (fun u => Q (e u) z i) :=
    (e.sum_comp (fun u => w.p u * Q u z i)).symm
  simp_rw [he]
  exact Policy.random W (Q := fun u => Q (e u)) fun u => h _

/-- `Simulates` is given by `∀ (W : Type) [Fintype W] (L : X → Law W), S _ L → ∃ (V : Type) (_ :
Fintype V) (w : Law V) (Q : V → Y → Law W), (∀ v, T _ (Q v)) ∧ ∀ j a, (L (x j)).p a = w.avg fun v
=> (Q v (y j)).p a`. -/
def Simulates (S : Menu X) (T : Menu Y) (x : J → X) (y : J → Y) : Prop :=
  ∀ (W : Type) [Fintype W] (L : X → Law W), S _ L →
    ∃ (V : Type) (_ : Fintype V) (w : Law V) (Q : V → Y → Law W),
      (∀ v, T _ (Q v)) ∧ ∀ j a, (L (x j)).p a = w.avg fun v => (Q v (y j)).p a

omit [Fintype J] in
theorem Simulates.batch (h : Simulates S T x y) (D : Batch S k) :
    ∃ (V : Type) (_ : Fintype V) (w : Law V)
      (Q : V → ∀ i, Y → Law (D.Ω i)),
      (∀ v i, T _ (Q v i)) ∧ ∀ j (a : D.Record),
        (D.run (x j)).p a = w.avg fun v => ∏ i, (Q v i (y j)).p (a i) := by
  choose V g w Q hQ he using fun i => h (D.Ω i) (D.law i) (D.allowed i)
  let : ∀ i, Fintype (V i) := g
  refine ⟨(∀ i, V i),inferInstance,independent w,(fun v i => Q i (v i)),
    fun v i => hQ i _,fun j a => ?_⟩
  exact (prod_congr rfl fun i _ => he i j (a i)).trans
    (independent_mul w (fun i v => (Q i v (y j)).p (a i))).symm


end Info
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
