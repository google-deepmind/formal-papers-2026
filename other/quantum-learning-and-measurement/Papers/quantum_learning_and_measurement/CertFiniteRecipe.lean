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

public import Papers.quantum_learning_and_measurement.CertFiniteChoose

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite certification protocols under all three caps
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open Integrated.Cuts
open UnitaryMemory
open Real
open QuantumLearning.CombFactor (Ket)
variable {D : Type} [Fintype D] [DecidableEq D] {ε η S : ℝ} {k n L t : ℕ}
variable {C : Mat (D × D)}

/-- Laboratory in finite certification protocols under all three caps. -/
inductive Laboratory (D : Type) [Fintype D] [DecidableEq D] (n L k : ℕ) (S : ℝ) :
    (Mat (D × D) → ℝ) → Prop
  | independent (hn : 0 < n) (hl : 0 < L) (hs : 0 ≤ S) :
      Laboratory D n L k S (fun C => accepts C ^ n)
  | coherent (r : Ket D) (W : Samples D → Matrix D (Fin k) ℂ)
      (hr : ‖r‖ = 1) (hw : ∀ s, (W s)ᴴ * W s = 1) (hk : 0 < k)
      (t : ℕ) (ht : 0 < t) (hn : t ≤ n) (hl : t ≤ L)
      (hs : ((t-1:ℕ):ℝ)*k ≤ S) :
      Laboratory D n L k S (fun C => (1-blockReject W r t C)^(n/t))

theorem Laboratory.budget {P : Mat (D × D) → ℝ} (h : Laboratory D n L k S P) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a*b ≤ n ∧ b ≤ L ∧ ((b-1:ℕ):ℝ)*k ≤ S := by
  cases h with
  | independent hn hl hs => exact ⟨n,1,hn,one_pos,by simp,hl,by simpa using hs⟩
  | coherent _ _ _ _ _ t ht hn hl hs =>
    exact ⟨n/t,t,Nat.div_pos hn ht,ht,Nat.div_mul_le_self n t,hl,hs⟩

theorem Laboratory.perfect [Nonempty D] {P : Mat (D × D) → ℝ}
    (h : Laboratory D n L k S P) : P (choiOp 1) = 1 := by
  cases h with
  | independent => simp only [bell_target,one_pow]
  | coherent _ _ hr hw => simp only [target hr hw,sub_zero,one_pow]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
