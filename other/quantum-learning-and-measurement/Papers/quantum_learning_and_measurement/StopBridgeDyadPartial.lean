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

public import Papers.quantum_learning_and_measurement.StopBridgeDyadTensor

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Dyadic
open WordFamily StopTail

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {n m k l i j N : ℕ}


/-- `removeLeft` is given by `Matrix.of fun i j => ∑ a, ∑ b, H (a,i) (b,j) * X b a`. -/
def removeLeft (H : Mat (A × B)) (X : Mat A) : Mat B :=
  Matrix.of fun i j => ∑ a, ∑ b, H (a,i) (b,j) * X b a

lemma removeLeft_pair (H : Mat (A × B)) (X : Mat A) (Y : Mat B) :
    (removeLeft H X * Y).trace = (H * (X ⊗ₖ Y)).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,removeLeft,
    of_apply,kroneckerMap_apply,Finset.sum_mul,mul_assoc]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]

omit [Fintype B] in
lemma removeLeft_psd [Finite B] {H : Mat (A × B)} {X : Mat A} (hh : H.PosSemidef) (hx :
    X.PosSemidef) :
    (removeLeft H X).PosSemidef := by
  let _ := Fintype.ofFinite B
  apply posSemidef_iff_dotProduct_mulVec_of_complex.mpr
  intro v
  have hy := hx.kronecker (posSemidef_vecMulVec_self_star v)
  have hp : 0 ≤ (H * (X ⊗ₖ vecMulVec v (star v))).trace := by
    rw [← trace_real hh.isHermitian hy.isHermitian,Complex.nonneg_iff]
    exact ⟨rp_nonneg hh hy,rfl⟩
  rw [← removeLeft_pair,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at hp
  exact hp

/-- `removeRight` is given by `removeLeft (H.submatrix Prod.swap Prod.swap) Y`. -/
def removeRight (H : Mat (A × B)) (Y : Mat B) : Mat A :=
  removeLeft (H.submatrix Prod.swap Prod.swap) Y

lemma removeRight_pair (H : Mat (A × B)) (X : Mat A) (Y : Mat B) :
    (removeRight H Y * X).trace = (H * (X ⊗ₖ Y)).trace := by
  have he : (X ⊗ₖ Y).submatrix Prod.swap Prod.swap = Y ⊗ₖ X := by
    ext i j
    exact mul_comm _ _
  rw [removeRight,removeLeft_pair,← he]
  exact trace_pair (Equiv.prodComm B A) _ _

omit [Fintype A] in
lemma removeRight_psd [Finite A] {H : Mat (A × B)} {Y : Mat B} (hh : H.PosSemidef) (hy :
    Y.PosSemidef) :
    (removeRight H Y).PosSemidef := by
  let _ := Fintype.ofFinite A
  exact removeLeft_psd (hh.submatrix _) hy

lemma drop_left (H : Mat (Fin (n + m) → A)) (X : Mat A) (Y : Fin (n + m) → Mat A)
    (h : ∀ i : Fin n, Y (Fin.castAdd m i) = X) :
    (removeLeft (H.submatrix (split A n m) (split A n m)) (copies n X) *
      Phase.tensor (fun i => Y (Fin.natAdd n i))).trace = (H * Phase.tensor Y).trace := by
  rw [removeLeft_pair,← trace_pair (split A n m) H,split_tensor]
  simp only [h,copies]

lemma drop_right (H : Mat (Fin (n + m) → A)) (X : Mat A) (Y : Fin (n + m) → Mat A)
    (h : ∀ i : Fin m, Y (Fin.natAdd n i) = X) :
    (removeRight (H.submatrix (split A n m) (split A n m)) (copies m X) *
      Phase.tensor (fun i => Y (Fin.castAdd m i))).trace = (H * Phase.tensor Y).trace := by
  rw [removeRight_pair,← trace_pair (split A n m) H,split_tensor]
  simp only [h,copies]

end QuantumLearning.StopBridge.Dyadic
end

end Papers.quantum_learning_and_measurement
