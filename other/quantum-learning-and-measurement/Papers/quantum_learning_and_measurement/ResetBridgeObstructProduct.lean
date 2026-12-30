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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructBinary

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

variable {p₀ p₁ : ℕ → ℝ}

omit [Nonempty n] in
theorem paired_run (h : ∀ m ∈ l, Paired V X Y m (p₀ m) (p₁ m)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (U : Ω → Mat n → ℝ) (e : Ω ≃ Word l.length),
      Run (tests V id) l U ∧ (∀ y, U y X = trial l p₀ (e y)) ∧
      (∀ y, U y Y = trial l p₁ (e y)) := by
  induction l with
  | nil =>
    refine ⟨Unit,inferInstance,_,Equiv.ofUnique Unit (Word 0),.empty,?_,?_⟩ <;>
      simp [trial,product]
  | cons m l ih =>
    obtain ⟨Ω,_,U,e,hU,hX,hY⟩ := ih fun i hi => h _ (List.mem_cons_of_mem _ hi)
    obtain ⟨W,hW,ha,hb⟩ := h m List.mem_cons_self
    refine ⟨_,_,_,prepend e,.cons hW hU,fun y => ?_,fun y => ?_⟩
    · rw [trial_prepend,← hX,← ha]
      rfl
    · rw [trial_prepend,← hY,← hb]
      rfl

omit [Nonempty n] in
theorem trial_bound (h : ∀ m ∈ l, Paired V X Y m (p₀ m) (p₁ m)) (hl : l ∈ L)
    (hx : proc V X) (hy : proc V Y)
    {d : Word l.length → ℝ} (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) :
    |Compete.average (trial l p₁) d - Compete.average (trial l p₀) d| ≤ distance V L X Y := by
  obtain ⟨Ω,_,U,e,hU,hX,hY⟩ := paired_run h
  have hu := run_bound hU hl hx hy (d := d ∘ e) (fun i => hd (e i))
  have ha : expect U (d ∘ e) X = Compete.average (trial l p₀) d :=
    Fintype.sum_equiv e _ _ fun i => by rw [hX,mul_comm]; rfl
  have hb : expect U (d ∘ e) Y = Compete.average (trial l p₁) d :=
    Fintype.sum_equiv e _ _ fun i => by rw [hY,mul_comm]; rfl
  rwa [ha,hb] at hu

omit [Nonempty n] in
lemma trial_at (h : ∀ m ∈ l, Paired V X Y m (p₀ m) (p₁ m)) (hl : l ∈ L)
    (hx : proc V X) (hy : proc V Y) (y : Word l.length) :
    |trial l p₁ y - trial l p₀ y| ≤ distance V L X Y := by
  classical
  have ht := trial_bound h hl hx hy (d := fun x => if x = y then 1 else 0)
    (fun x => by split <;> simp)
  simpa [Compete.average] using ht

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
