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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteJointDevice

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.FinitePorts
open QuantumLearning.Block QuantumLearning.Block.Last QuantumLearning.Block.Lower
open Finset
variable {B P κ Ω I D T A : Type}
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω] [Fintype I] [DecidableEq I]
  [Fintype T] [DecidableEq T] [Nonempty T] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D]
  {n : ℕ} {ε η : ℝ}
  {H : Mat (Half B × P)} {ha : Admissible H}
  {t : Block.Tester Ω I (Mat D)} {w : Wires I (B × P) (Mat D)}
  {q : Coordinates (Half B × P) κ}
open QuantumLearning.CombFactor
variable {p q' : List Port} {pre : Earlier T}
  {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {e : history p ≃ B × T × A}
variable {F : Ω → Mat (Fin n → history p)}

omit [DecidableEq B] [Fintype A] in
theorem Joint.identified [Finite A] (hf : Joint p F)
    {Y : Ω → Sq p ℂ} (hy : ∀ y, Physical p (Y y))
    (hs : ∀ X, Physical p X →
      (1 : ℝ) / 2 ≤ Block.Learn.chance (productLaw F X) (fun y => Forecast p X (Y y) ε))
    (h : Trimming p q') (hg : Packing n h.extend)
    {e : history q' ≃ B × T × A} (hc : Corresponds pre e)
    (hb : 2 ≤ Fintype.card B) (he : 0 < ε)
    (he' : Block.Lower.scale * (2 * ε) ≤ 1 / 2) :
    ((inputDim q' * outputDim q' : ℕ) : ℝ)^2 <
      72 * Block.Lower.scale^2 * n * ε^2 := by
  classical
  let _ := Fintype.ofFinite A
  classical
  let g := (packIndex n e).chain hg
  let s := split (T × A) (halves B)
  have ht := hf.independent g (h.hard hc)
  have hl : Learns s (jointLaw (measurePacked g hf.1)
      (Registers.wires (Fin n) (B × T × A))) (fun y => arrange e.symm (h.restrict (Y y)))
      (2*ε) := by
    intro H ha
    rw [hf.law g]
    have hd : Block.Last.Device (s.base H) := valid _ H ha
    have hi := hs _ (h.hard hc _ hd)
    unfold Block.Learn.chance at hi
    refine ⟨_,hi,?_⟩
    intro y hmem
    have hh := (h.hard_iff hc _ hd (hy y)).mp (mem_filter.mp hmem).2
    exact pre.binary_of_dist hh
  have hm := ht.lower hb (by positivity) he' hl
  rw [Fintype.card_fin] at hm
  rw [← Ports.size q', Fintype.card_congr e]
  linarith only [hm]

theorem Joint.lower (hf : Joint p F)
    (hi : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hn : core p ≠ []) (he : 0 < ε) (he' : ε < smallError)
    {Y : Ω → Sq p ℂ} (hy : ∀ y, Physical p (Y y))
    (hs : ∀ X, Physical p X →
      (1 : ℝ) / 2 ≤ Block.Learn.chance (productLaw F X) (fun y => Forecast p X (Y y) ε)) :
    ((inputDim (core p) * outputDim (core p) : ℕ) : ℝ)^2 <
      72 * Block.Lower.scale^2 * n * ε^2 := by
  obtain ⟨a,q,hq,hb⟩ := (core_head ho).resolve_left hn
  have hu := packed_trim p hi ho
  rw [hq] at hu ⊢
  obtain ⟨h,_,hg⟩ := hu
  obtain ⟨g⟩ := hg n
  have hi' : Fintype.card a.input * inputDim q ≠ 0 := h.coreIn
  have ho' : Fintype.card a.output * outputDim q ≠ 0 := h.coreOut
  have : Nonempty a.input :=
    Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hi').1)
  have : Nonempty a.output := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T,_,_,_,pre,e,hp⟩ := earlier q
    (mul_ne_zero_iff.mp hi').2 (mul_ne_zero_iff.mp ho').2
  exact hf.identified hy hs h g (hp.last_corresponds h.coreIn h.coreOut) hb he
    (small_iff.mp he').le

end QuantumLearning.Reset.FinitePorts

end

end Papers.quantum_learning_and_measurement
