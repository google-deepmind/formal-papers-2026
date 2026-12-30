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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructPhaseCost
public import Papers.quantum_learning_and_measurement.ResetBridgeEnter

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
variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real
open Precision
open scoped Kronecker
variable {L : Set (List ℕ)} {l : List ℕ} {U : Ω → Mat n → ℝ}
variable {ι' ζ : Type} [Fintype ι'] [DecidableEq ι'] [Fintype ζ]

omit [Nonempty n] in
theorem run_extend (h : Run (tests V id) l U) (hl : l ∈ L)
    (B : Mat n → Mat ι') (K : ζ → Ω → Mat ι') (hk : ∀ y, POVM (fun z => K z y)) :
    ∃ W, Declared.Protocol (blocks V id) ζ L B W ∧
      ∀ X, proc V X → ∀ z, W z X = ∑ y, rp (K z y) (B X) * U y X := by
  classical
  induction h generalizing ι' L with
  | empty =>
    exact ⟨_,.measure B hl (hk ()), fun _ _ _ => by simp⟩
  | @cons m l ι Ω _ _ Q P hq _ ih =>
    obtain ⟨H,hh,ht,rfl⟩ := hq
    obtain ⟨Y,hy,he⟩ := readout_map hh ht id
    have hp (X) (hx : proc V X) : (Y X).PosSemidef := by
      obtain ⟨C,_,rfl⟩ := hy
      exact C.push_psd (copies_psd _ hx.1)
    have hl' : l ∈ Declared.after L m := hl
    obtain ⟨W,hw,hW⟩ := ih hl' (fun x => B x ⊗ₖ Y x) (Output.combine K Output.pin)
      (Output.combined hk Output.pins)
    refine ⟨W,.step m hy hw,fun X hx z => ?_⟩
    rw [hW X hx,Output.combined_read Output.pins (hp X hx) (B X) z K (fun y => P y X)]
    simp only [he,StopBridge.independent,StopBridge.chain]

omit [Nonempty n] in
theorem run_future (h : Run (tests V id) l U) (hl : l ∈ L) :
    ∃ W, Downstream V L W ∧ ∀ X, proc V X → ∀ y, W y X = U y X := by
  classical
  have hw (y : Ω) : POVM (fun z : Ω => if z = y then (1:Mat Unit) else 0) := by
    refine ⟨fun z => ?_,by simp⟩
    split
    · exact .one
    · exact .zero
  obtain ⟨W,hW,he⟩ := run_extend h hl (fun _ => (1:Mat Unit))
    (fun z y => if z = y then 1 else 0) hw
  refine ⟨W,⟨Unit,inferInstance,inferInstance,1,.one,by simp,hW⟩,fun X hx y => ?_⟩
  rw [he X hx]
  simp [rp,apply_ite,ite_mul]

omit [Nonempty n] in
theorem run_bound (h : Run (tests V id) l U) (hl : l ∈ L)
    (hx : proc V X) (hy : proc V Y) {d : Ω → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    |expect U d Y - expect U d X| ≤ distance V L X Y := by
  obtain ⟨W,hW,he⟩ := run_future h hl
  simpa only [expect,he X hx,he Y hy] using hW.le_distance hx hy hd

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
