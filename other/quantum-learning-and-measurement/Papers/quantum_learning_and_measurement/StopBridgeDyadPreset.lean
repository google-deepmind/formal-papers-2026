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

public import Papers.quantum_learning_and_measurement.StopBridgeDyadEstimate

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

open Declared
variable [DecidableEq B] {X : E → Mat B} {P : Ω → E → ℝ}
    {F : Set (List ℕ)} {l₀ : List ℕ} {z : ℝ}

variable {ζ : Type} [Fintype ζ]

omit [Nonempty A] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem extend (h : Run (tests V f) l₀ P) (hf : ∀ x, proc V (f x)) (hl : l₀ ∈ F)
    (X : E → Mat B) (K : ζ → Ω → Mat B) (hk : ∀ y, POVM (fun z => K z y)) :
    Stopped V f ζ F X (fun z x => ∑ y, rp (K z y) (X x) * P y x) := by
  classical
  induction h generalizing B F with
  | empty =>
    simp only [Fintype.sum_unique,mul_one]
    exact .measure X hl (hk _)
  | @cons m l ι Ω _ _ Q P hq _ ih =>
    obtain ⟨H,hh,ht,rfl⟩ := hq
    obtain ⟨Y,hy,he⟩ := readout_map hh ht f
    have hp (x : E) : (Y x).PosSemidef := by
      obtain ⟨C,_,rfl⟩ := hy
      exact C.push_psd (copies_psd _ (hf x).1)
    have ht' : l ∈ after F m := hl
    refine Stopped.preset hy ⟨l,ht'⟩ ?_
    have hc := ih ht' (fun x => X x ⊗ₖ Y x) (Output.combine K Output.pin)
      (Output.combined hk Output.pins)
    convert hc using 1
    funext z x
    rw [Output.combined_read Output.pins (hp x) (X x) z K (fun y => P y x)]
    simp only [he,StopBridge.independent,StopBridge.chain]

omit [Nonempty A] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem preset (h : Run (tests V f) l₀ P) (hf : ∀ x, proc V (f x)) (hl : l₀ ∈ F) :
    Feasible V f F P := by
  classical
  have hw (y : Ω) : POVM (fun z : Ω => if z = y then (1:Mat Unit) else 0) := by
    refine ⟨fun z => ?_,by simp⟩
    split
    · exact .one
    · exact .zero
  have he := extend h hf hl (fun _ => (1:Mat Unit)) (fun z y => if z = y then 1 else 0) hw
  refine ⟨Unit,inferInstance,inferInstance,1,.one,by simp,?_⟩
  convert he using 1
  funext z x
  simp [rp,apply_ite,ite_mul]

end QuantumLearning.StopBridge.Dyadic
end

end Papers.quantum_learning_and_measurement
