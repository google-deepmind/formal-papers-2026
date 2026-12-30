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

public import Papers.quantum_learning_and_measurement.StopBridgeDyadQuantum

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Dyadic
open WordFamily StopTail

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {n m k l i j N : ℕ}

open QuantumLearning.Reset.Precision
variable [DecidableEq A] [Nonempty A] {V : Submodule ℝ (Mat A)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}

variable {ι : Type} [Fintype ι] {depth : ι → ℕ} {β : ι → Type}
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
  {C : ∀ i, Operation (Fin (depth i) → A) (β i)}

open Declared
variable [DecidableEq B] {X : E → Mat B}
    {Y : ∀ i, E → Mat (β i)} {P : ι → Ω → E → ℝ} {z b : ℝ}


omit [∀ i, DecidableEq (β i)] [DecidableEq B] in
theorem advance (hx : Regular (line v X)) (hy : ∀ i, Regular (line v (Y i)))
    (ht : ∀ t, ∑ i, mass (line v (Y i)) t = 1) (u : ι → ℝ)
    (hb : ∑ i, qfi (line v (Y i)) ≤ b * ∑ i, mass (line v (Y i)) 0 * u i)
    (hn : ∀ i, Assessment v (fun x => X x ⊗ₖ Y i x) (P i) (b * (z - u i))) :
    Assessment v X (marginal P) (b * z) := by
  classical
  have hs := fun i => (hn i).smooth
  let g := line v X
  let w := fun i => line v (Y i)
  refine ⟨merge_smooth hs,fun t => ?_,(merge_information hs).trans ?_⟩
  · change ∑ y, ∑ i, observe v (P i) y t = _
    rw [sum_comm]
    refine (sum_congr rfl fun i _ => (hn i).total t).trans ?_
    change ∑ i, mass (attach g (w i)) t = mass g t
    simp only [g,w,fun i => mass_attach (line v X) (hy i),← Finset.mul_sum,ht,mul_one]
  · refine (sum_le_sum fun i _ => (hn i).bound).trans ?_
    change ∑ i, (qfi (attach g (w i)) + mass (attach g (w i)) 0 * (b * (z - u i))) ≤ _
    dsimp only [g,w]
    rw [sum_add_distrib,archive_additivity hx hy ht]
    simp only [fun i => mass_attach (line v X) (hy i),mul_assoc,← Finset.mul_sum,add_assoc]
    rw [← mul_add]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (hx.mass_nonneg 0)
    refine (add_le_add_left hb _).trans_eq ?_
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    calc
      _ = ∑ i, mass (line v (Y i)) 0 * (b*z) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by rw [← Finset.sum_mul,ht,one_mul]

omit [∀ i, DecidableEq (β i)] [DecidableEq B] in
theorem Valid.advance (h : Valid V depth C) (s : Surface V f D) (hx : Regular (line v X))
    (hl : ∀ i, depth i ≤ m)
    (hn : ∀ i, Assessment v (fun x => X x ⊗ₖ output depth C f i x) (P i)
      (factor m * (z - allInfo V f D v (depth i)))) :
    Assessment v X (marginal P) (factor m * z) := by
  classical
  exact Dyadic.advance hx (output_regular s v) (h.total s v) (fun i => allInfo V f D v (depth i))
    (h.quantum s v hl) hn

end QuantumLearning.StopBridge.Dyadic
end

end Papers.quantum_learning_and_measurement
