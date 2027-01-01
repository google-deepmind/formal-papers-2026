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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructPacket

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


omit [Nonempty n] in
theorem phase_packet (hz : cross V Z) (k : ℕ) :
    ∃ E : Bit → Mat (Fin k → n), (∀ i, (E i).PosSemidef) ∧
    _root_.Papers.quantum_learning_and_measurement.Phase.normalized V (∑ i, E i) ∧
      ∀ X, proc V X → ∀ i, responses E (same k X) i = prob (z Z X ^ k) i := by
  obtain ⟨F,H,hf,hh,hb⟩ := hz
  let S := fun u => quadrature (copies k F) (copies k Z) (copies k H) u
  let E := fun i => (1 / 2 : ℝ) • S (axis i)
  have he (i) := quadrature_joint k hf hh hb (axis_unit i)
  refine ⟨E,fun i => (he i).1.smul (by norm_num : (0:ℝ) ≤ 1/2),?_,?_⟩
  · have hj (b : Bool) : _root_.Papers.quantum_learning_and_measurement.Phase.normalized V (S (axis
      (b,true)) + S (axis (b,false))) := by
      rw [show axis (b,false) = -axis (b,true) by cases b <;> simp [axis]]
      exact (he _).2.2
    intro T hT
    have hr (b : Bool) : ((∑ i, E (b,i)) * tensor T).trace = 1/2 := by
      unfold E
      rw [Fintype.sum_bool,← smul_add,Matrix.smul_mul,trace_smul,hj b T hT]
      norm_num
    rw [Fintype.sum_prod_type,Fintype.sum_bool,Matrix.add_mul,trace_add,hr,hr]
    norm_num
  · intro X hx i
    change rp ((1/2:ℝ) • S (axis i)) (copies k X) = _
    rw [rp_comm,rp_smul,rp_comm]
    unfold S
    rw [quadrature_probability k hf hh hx,prob,z]
    ring

omit [Nonempty n] in
theorem phase_allowed (hz : cross V Z) (hk : k ≤ R) :
    ∃ P : Eval n Bit, Strategy V R Bit k P ∧ ∀ X, proc V X → P X = phase k Z X := by
  obtain ⟨E,hp,hn,he⟩ := phase_packet hz k
  refine ⟨_, (fixed_packet hp hn).draw hk, fun X hx => ?_⟩
  funext g
  simp only [Fit.draw,phase,he X hx]

omit [Nonempty n] in
theorem broad (hp : Lab V R N P) :
    ∃ Q : Eval n α, Strategy V R α N Q ∧ ∀ X, proc V X → Q X = P X := by
  induction hp with
  | pure a => exact ⟨_,.endAt a,fun _ _ => rfl⟩
  | single hr hp ht => exact ⟨_,single_allowed hr hp ht,fun _ _ => rfl⟩
  | coherent _ hr hz => exact phase_allowed hz hr
  | chain _ _ ih ih' =>
    obtain ⟨p,hp,he⟩ := ih
    choose q hq hq' using ih'
    refine ⟨_,hp.append hq, fun X hx => ?_⟩
    funext g
    simp only [Fit.bind,he X hx,fun i => hq' i X hx]
  | cap _ h ih =>
    obtain ⟨p,hp,he⟩ := ih
    exact ⟨p,hp.cap h,he⟩

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
