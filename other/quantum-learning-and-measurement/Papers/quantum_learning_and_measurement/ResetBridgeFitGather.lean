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

public import Papers.quantum_learning_and_measurement.ResetBridgeFitRepeat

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

variable {E : Type} [NormedAddCommGroup E] {p : ι → Eval n E}


/-- `errors` is given by `∑ i ∈ s, risk (a i) (x i)`. -/
def errors (s : Finset ι) (a x : ι → E) := ∑ i ∈ s, risk (a i) (x i)

lemma errors_insert [DecidableEq ι] {s : Finset ι} {j : ι} (hj : j ∉ s) (a x : ι → E) (y : E) :
    errors (insert j s) a (Function.update x j y) = risk (a j) y + errors s a x := by
  rw [errors,Finset.sum_insert hj,Function.update_self,errors]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by
    rw [Function.update_of_ne (show i ≠ j by rintro rfl; exact hj hi)]

omit [Nonempty n] in
lemma gather_partial (hp : ∀ i, Lab V R N (p i)) (s : Finset ι) :
    ∃ q : Eval n (ι → E), Lab V R (s.card*N) q ∧
      ∀ X, proc V X → ∀ a : ι → E, q X (errors s a) = ∑ i ∈ s, p i X (risk (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨ret 0, ?_, fun _ _ _ => by simp [ret,errors]⟩
    rw [Finset.card_empty,zero_mul]
    exact Lab.pure _
  | @insert j s hj ih =>
    obtain ⟨q,hq,he⟩ := ih
    rw [Finset.card_insert_of_notMem hj,Nat.succ_mul]
    refine ⟨_, Lab.chain hq (fun x => (hp j).map (fun y => Function.update x j y)), ?_⟩
    intro X hx a
    simp only [bind,mapped,errors_insert hj,((hp j).expectation hx).add_const]
    rw [(hq.expectation hx).const_add,he X hx,Finset.sum_insert hj]

omit [Nonempty n] in
theorem gather [Fintype ι] (hp : ∀ i, Lab V R N (p i)) :
    ∃ q : Eval n (ι → E), Lab V R (Fintype.card ι*N) q ∧
      ∀ X, proc V X → ∀ a : ι → E, q X (errors Finset.univ a) = ∑ i, p i X (risk (a i)) :=
  gather_partial hp Finset.univ

omit [Nonempty n] in
theorem gather_bound [Fintype ι] (hp : ∀ i, Lab V R N (p i)) :
    ∃ q : Eval n (ι → E), Lab V R (Fintype.card ι*N) q ∧
      ∀ X, proc V X → ∀ (a : ι → E) (t : ℝ), (∀ i, p i X (risk (a i)) ≤ t) →
        q X (errors Finset.univ a) ≤ Fintype.card ι * t := by
  obtain ⟨q,hq,he⟩ := gather hp
  refine ⟨q,hq,fun X hx a t ht => ?_⟩
  rw [he X hx]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])

end Fit
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
