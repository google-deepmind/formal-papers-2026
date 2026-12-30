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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputMap
public import Papers.quantum_learning_and_measurement.ResetBridgeHermitianNorm

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Unmeasured quantum outputs have the same discrimination optimum
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

universe u v
variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y F G Z J S T : Mat n} {M : ℕ}
variable {Ω : Type v} [Fintype Ω]

open QuantumLearning.Block.Lower
open QuantumLearning.Block.Last
open scoped Kronecker
variable {k : Type u} [Fintype k] [DecidableEq k]
  {φ : Mat n →ₗ[ℂ] Mat k} {K : Ω → Matrix k n ℂ}


/-- `unmeasured` is given by `{z | ∃ (k : Type u) (_ : Fintype k) (_ : DecidableEq k) (φ : Mat n
→ₗ[ℂ] Mat k), CP φ ∧ (∀ X, S X → (φ X).trace = 1) ∧ traceNorm (φ J) = z}`. -/
def unmeasured (S : Mat n → Prop) (J : Mat n) : Set ℝ :=
  {z | ∃ (k : Type u) (_ : Fintype k) (_ : DecidableEq k) (φ : Mat n →ₗ[ℂ] Mat k),
    CP φ ∧ (∀ X, S X → (φ X).trace = 1) ∧ traceNorm (φ J) = z}

omit [Nonempty n] [DecidableEq n] [DecidableEq k] in
lemma oneKraus_trace (L : Matrix k n ℂ) (X : Mat n) :
    (oneKraus L X).trace = (Lᴴ*L*X).trace := trace_mul_cycle _ _ _

omit [Nonempty n] in
theorem quantum_mem {S : Mat n → Prop} (hs : ∀ X, S X → X.PosSemidef)
    (ht : T.PosSemidef) (hn : ∀ X, S X → rp T X = 1) (J : Mat n) :
    compressedNorm J T ∈ unmeasured S J := by
  refine ⟨n,inferInstance,inferInstance,_,oneKraus_cp (CFC.sqrt T),?_,?_⟩
  · intro X hx
    rw [oneKraus_trace,root,CFC.sqrt_mul_sqrt_self _ ht.nonneg,← trace_re_eq ht (hs X hx),
      hn X hx,Complex.ofReal_one]
  · change traceNorm (CFC.sqrt T * J * (CFC.sqrt T)ᴴ) = _
    rw [root]
    rfl

theorem quantum_maximum (hv : traceless V) (hj : J.IsHermitian) :
    IsGreatest (unmeasured (proc V) J) (support V J) := by
  constructor
  · obtain ⟨T,ht,he⟩ := (tester_maximum hv hj).1
    have hh : tester V T := ht
    rw [← he]
    exact quantum_mem (fun _ hx => hx.1) hh.1 (fun _ hx => (rp_comm _ _).trans (hh.rp_eq hx)) _
  rintro _ ⟨k,_,_,φ,hp,hn,rfl⟩
  obtain ⟨F,G,hf,hg,ht,he⟩ := cp_bit hp hj
  rw [← he]
  apply binary_bound hv _ hf hg
  apply (tester_iff (hf.add hg)).mpr
  intro X hx
  rw [rp_comm,ht,hn X hx,Complex.one_re]

theorem quantum_distance (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hp : CP φ) (hn : ∀ W, proc V W → (φ W).trace = 1) :
    traceNorm (φ Y - φ X)/2 ≤ tAll V 1 X Y := by
  rw [(single_identity hv hx hy).1,← map_sub]
  exact div_le_div_of_nonneg_right
    ((quantum_maximum hv (hy.1.isHermitian.sub hx.1.isHermitian)).2
      ⟨k,inferInstance,inferInstance,_,hp,hn,rfl⟩) (by norm_num)

end QuantumLearning.Reset.Testing

namespace QuantumLearning.Reset.Learning

universe u

open QuantumLearning.Reset.Testing
open QuantumLearning.Block.Last QuantumLearning.Block.Lower

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {pre : Earlier T} {X Y J : Mat (B × T × A)}

omit [DecidableEq B] in
theorem quantum_maximum (pre : Earlier T) (hj : IsSelfAdjoint J) :
    IsGreatest (unmeasured pre.Deterministic J) (strategyNorm pre J) := by
  classical
  constructor
  · obtain ⟨T,ht,he⟩ := (norm_formula pre hj).1
    rw [← he]
    exact quantum_mem (fun _ hx => Matrix.nonneg_iff_posSemidef.mp hx.1)
      (Matrix.nonneg_iff_posSemidef.mp ht.1) ht.2 _
  rintro _ ⟨k,_,_,φ,hp,hn,rfl⟩
  obtain ⟨F,G,hf,hg,ht,he⟩ := cp_bit hp (show J.IsHermitian from hj)
  have hb : Binary pre F G := by
    refine ⟨hf.nonneg,hg.nonneg,?_⟩
    intro W hw
    exact (ht W).trans (by rw [hn _ hw,Complex.one_re])
  rw [← he]
  exact hb.le _

omit [DecidableEq B] in
theorem quantum_distance (hx : pre.Deterministic X) (hy : pre.Deterministic Y)
    {k : Type u} [Fintype k] [DecidableEq k] {φ : Mat (B × T × A) →ₗ[ℂ] Mat k}
    (hp : CP φ) (hn : ∀ W, pre.Deterministic W → (φ W).trace = 1) :
    traceNorm (φ X - φ Y)/2 ≤ pre.dist X Y/2 := by
  classical
  rw [← map_sub]
  exact div_le_div_of_nonneg_right
    ((quantum_maximum pre (hx.1.isSelfAdjoint.sub hy.1.isSelfAdjoint)).2
      ⟨k,inferInstance,inferInstance,_,hp,hn,rfl⟩) (by norm_num)

end QuantumLearning.Reset.Learning

end

end Papers.quantum_learning_and_measurement
