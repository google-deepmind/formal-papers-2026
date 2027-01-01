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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructHidden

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


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}


omit [Nonempty n] [Fintype n] in
lemma Packet.slot_blend (hg : Packet V G c) (T : Batch n k) (j : Fin k)
    (A B : Mat n) (t : ℝ) (y : Ω) :
    G (Function.update T j (blend A B t)) y =
      (1-t)*G (Function.update T j A) y + t*G (Function.update T j B) y := by
  obtain ⟨L,h⟩ := hg.slot T j y
  rw [h,h,h,blend,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

omit [Nonempty n] [Fintype n] in
lemma Packet.overlay_blend (hg : Packet V G c) (T : Batch n k) (j : Fin k)
    (A B : Mat n) (t : ℝ) (y : Ω) :
    G (overlay (j.val+1) (blend A B t) T) y =
      (1-t)*G (overlay j.val (blend A B t) (Function.update T j A)) y +
      t*G (overlay j.val (blend A B t) (Function.update T j B)) y := by
  rw [overlay_succ, overlay_step, overlay_step,hg.slot_blend]

omit [Nonempty n] [Fintype n] in
lemma updated_proc {T : Batch n k} (hT : ∀ i, proc V (T i)) (ha : proc V A) (j i : Fin k) :
    proc V (Function.update T j A i) := by
  by_cases he : i = j
  · subst i; rwa [Function.update_self]
  rw [Function.update_of_ne he]
  exact hT i

omit [Nonempty n] [Fintype n] in
lemma Packet.overlay_nonneg (hg : Packet V G c) (hX : proc V X) {T : Batch n k}
    (hT : ∀ i, proc V (T i)) (j : ℕ) (y : Ω) : 0 ≤ G (overlay j X T) y := by
  apply (hg.mass _ _).1
  intro i
  unfold overlay
  split
  · exact hX
  · exact hT i

omit [Nonempty n] [Fintype n] in
theorem Packet.overlay_compare (hg : Packet V G c)
    (ha : proc V A) (hb : proc V B) (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (y : Ω) {j : ℕ} (hj : j ≤ k) (T : Batch n k) (hT : ∀ i, proc V (T i)) :
    affinity p q ^ j * G (overlay j (blend A B (middle p q)) T) y ≤
      √(G (overlay j (blend A B p) T) y) * √(G (overlay j (blend A B q) T) y) := by
  induction j generalizing T with
  | zero =>
    have h (Z : Mat n) : overlay 0 Z T = T := by funext i; simp [overlay]
    rw [pow_zero,one_mul,h,h,h,← Real.sqrt_mul ((hg.mass T hT).1 _),
      Real.sqrt_mul_self ((hg.mass T hT).1 _)]
  | succ j ih =>
    let i : Fin k := ⟨j,hj⟩
    have h₁ := ih (Nat.le_of_succ_le hj) _ (updated_proc hT ha i)
    have h₂ := ih (Nat.le_of_succ_le hj) _ (updated_proc hT hb i)
    have h₃ := ha.blend hb hp.1.le hp.2
    have h₄ := ha.blend hb hq.1.le hq.2
    rw [hg.overlay_blend T i,hg.overlay_blend T i,hg.overlay_blend T i,pow_succ,mul_assoc,
      middle_identity hp.1 hq.1,mul_add,mul_left_comm _ (√_ * √_),mul_left_comm _ (√p*√q)]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans
      (binary_geometric ⟨hp.1.le,hp.2⟩ ⟨hq.1.le,hq.2⟩
        (hg.overlay_nonneg h₃ (updated_proc hT ha i) _ _)
        (hg.overlay_nonneg h₄ (updated_proc hT ha i) _ _)
        (hg.overlay_nonneg h₃ (updated_proc hT hb i) _ _)
        (hg.overlay_nonneg h₄ (updated_proc hT hb i) _ _))

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
