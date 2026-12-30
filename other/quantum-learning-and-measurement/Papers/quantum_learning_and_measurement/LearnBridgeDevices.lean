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

public import Papers.quantum_learning_and_measurement.LearnBridgeBornTree
public import Papers.quantum_learning_and_measurement.LearnBridgeBinaryCalibration

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Classes with varying Hilbert space and a common operation budget
-/

open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace QuantumLearning.Control

open Spin Calibration

universe u

variable {a T δ ε : ℝ} {n p q : ℕ} {X : Type*}

/-- Fields of `Device` for classes with varying Hilbert space and a common operation budget: `E`,
`bath`. -/
structure Device (a : ℝ) where
  /-- `Device.E` has type `Type u`. -/
  E : Type u
  [normE : NormedAddCommGroup E]
  [innerE : InnerProductSpace ℂ E]
  [completeE : CompleteSpace E]
  /-- `Device.bath` has type `Bath E a`. -/
  bath : Bath E a

attribute [instance] Device.normE Device.innerE Device.completeE

/-- `binary` is given by `⟨B.read (M x).bath, B.bounds _⟩`. -/
def binary (T : ℝ) (M : X → Device a) (B : Bit T) (x : X) : Set.Icc (0:ℝ) 1 :=
  ⟨B.read (M x).bath, B.bounds _⟩

/-- `Comparison` is given by `Contractive (binary T M) d ∧ ∀ x y, Truncation T (M x).bath (M
y).bath (d x y)`. -/
def Comparison (T : ℝ) (M : X → Device a) (d : X → X → ℝ) :=
  Contractive (binary T M) d ∧ ∀ x y, Truncation T (M x).bath (M y).bath (d x y)

theorem uniform_inverse (ha : 0 < a) (hT : 0 < T) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ M N : Device.{u} a, ∀ d : ℝ,
      oneBit T M.bath N.bath ≤ δ → Truncation T M.bath N.bath d → d ≤ modulus δ := by
  filter_upwards [balanced (by positivity : 0 ≤ 6*a*T) (finiteConstant_pos ha.le hT.le)]
    with δ hh
  obtain ⟨hδ,hδ',n,_,hn⟩ := hh
  intro M N d hb hd
  exact (hd n).trans ((add_le_add_left
    (partialGap_rate ha hT hδ hδ' (finite_tests ha.le hT hb) n) _).trans hn)

variable {M : X → Device.{u} a} {d : X → X → ℝ}

theorem Comparison.resolves (h : Comparison T M d) (ha : 0 < a) (hT : 0 < T) :
    Resolves (binary T M) d := by
  intro ε he
  have hs := (uniform_inverse.{u} ha hT).and
    ((modulus_limit.eventually (gt_mem_nhds he)).and self_mem_nhdsWithin)
  obtain ⟨δ,hr,hle,hδ⟩ := hs.exists
  refine ⟨δ,hδ,?_⟩
  intro x y hb
  have h₀ : 0 < δ := hδ
  exact (hr (M x) (M y) (d x y) (oneBit_le h₀.le hb) (h.2 x y)).trans (le_of_lt hle)

theorem spin_calibration [Nonempty X] (h : Comparison T M d) (ha : 0 < a) (hT : 0 < T) :
    Calibrates (binary T M) d ↔ Covered d := by
  let : Nonempty (Bit T) := ⟨⟨.finish hT.le, false⟩⟩
  exact calibration_iff h.1 (h.resolves ha hT)


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
