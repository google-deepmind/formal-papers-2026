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

public import Papers.quantum_learning_and_measurement.StopBridgeDyadPreset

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


/-- `values` is given by `{z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ), Feasible V f F P
∧ earned P v = z}`. -/
def values (V : Submodule ℝ (Mat A)) (f : E → Mat A) (F : Set (List ℕ)) (v : E) :=
  {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → E → ℝ), Feasible V f F P ∧ earned P v = z}

/-- `information` is given by `sSup (values V f F v)`. -/
def information (V : Submodule ℝ (Mat A)) (f : E → Mat A) (F : Set (List ℕ)) (v : E) :=
  sSup (values V f F v)

theorem attainable (s : Surface V f D) (hs : Reset.Schedules m F) (v : E) :
    (values V f F v).Nonempty := by
  obtain ⟨l,hl⟩ := hs.nonempty
  obtain ⟨Ω,_,P,hp⟩ := run_exists s.proper f l
  exact ⟨_,Ω,_,P,preset hp s.valid hl,rfl⟩

theorem limited (s : Surface V f D) (hs : Reset.Schedules m F) (v : E) :
    factor m * optimum V f F v ∈ upperBounds (values V f F v) := by
  rintro _ ⟨_,_,_,hp,rfl⟩
  exact (hp.upper s hs v).2.2

theorem price (s : Surface V f D) (hs : Reset.Schedules m F) (v : E) :
    optimum V f F v ≤ information V f F v ∧
      information V f F v ≤ (2 * ((1+m.log2 : ℕ) : ℝ)) * optimum V f F v := by
  have hb : BddAbove (values V f F v) := ⟨_,limited s hs v⟩
  refine ⟨?_,csSup_le (attainable s hs v) (limited s hs v)⟩
  rw [s.info_eq hs v]
  obtain ⟨l,hl,he⟩ := (greatest hs (allInfo V f D v)).1
  rw [← he]
  refine s.cost_lower l ?_
  intro Ω inst P hp
  exact le_csSup hb ⟨Ω,inst,P,preset hp s.valid hl,rfl⟩

theorem ratio (s : Surface V f D) (hs : Reset.Schedules m F)
    (hp : 0 < optimum V f F v) :
    1 ≤ information V f F v / optimum V f F v ∧
      information V f F v / optimum V f F v ≤ 2 * ((1+m.log2 : ℕ) : ℝ) :=
  ⟨(one_le_div hp).mpr (price s hs v).1,(div_le_iff₀ hp).mpr (price s hs v).2⟩

theorem zero (s : Surface V f D) (hs : Reset.Schedules m F)
    (hp : optimum V f F v = 0) : information V f F v = 0 := by
  have hh := price s hs v
  rw [hp,mul_zero] at hh
  exact le_antisymm hh.2 hh.1

end QuantumLearning.StopBridge.Dyadic
end

end Papers.quantum_learning_and_measurement
