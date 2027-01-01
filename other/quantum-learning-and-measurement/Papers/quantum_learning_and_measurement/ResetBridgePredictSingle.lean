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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictChoice

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.CalibrationDecisions
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}
open Reuse.Fit
variable {N R : ℕ} {ξ ε : ℝ}
open QuantumLearning.Block.Lower
variable {G : Type} [Fintype G] [DecidableEq G]
  {r : Mat A → ℝ} {δ η : ℝ}
  {B : Procedures (Mat A)} {Y' : Mat A → Mat G} {H : Ω → Mat A}

/-- `single` is given by `fun Ω _ P => ∃ H : Ω → Mat A, (∀ y, (H y).PosSemidef) ∧ tester V (∑ y, H
y) ∧ P = fun y X => rp (H y) X`. -/
def single (V : Submodule ℝ (Mat A)) : Procedures (Mat A) := fun Ω _ P =>
  ∃ H : Ω → Mat A, (∀ y, (H y).PosSemidef) ∧ tester V (∑ y, H y) ∧
    P = fun y X => rp (H y) X

omit [Nonempty A] in
theorem single_law (hx : proc V X) : Laws (single V) X := by
  rintro Ω _ _ ⟨H,hp,ht,rfl⟩
  refine ⟨fun y => rp_nonneg (hp y) hx.1,?_⟩
  simp only [rp,← Complex.re_sum,← trace_sum,← Matrix.mul_sum,trace_mul_comm _ X,ht.2 X hx,
    Complex.one_re]

theorem single_max (hv : traceless V) (hx : proc V X) (hy : proc V Y) :
    IsGreatest {z : ℝ | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → Mat A → ℝ),
      single V Ω P ∧ variation P X Y = z} (tAll V 1 X Y) := by
  rw [(Testing.single_identity hv hx hy).1]
  constructor
  · obtain ⟨Ω,_,H,hp,ht,he⟩ := (Testing.classical_maximum.{0,0} hv
      (hy.1.isHermitian.sub hx.1.isHermitian)).1
    refine ⟨_,_,_,⟨H,hp,ht,rfl⟩,?_⟩
    simpa only [variation,rp_sub] using congrArg (fun x : ℝ => x/2) he
  rintro _ ⟨Ω,_,_,⟨H,hp,ht,rfl⟩,rfl⟩
  have hh := Testing.signed hv (Y-X) hp ht
  simp only [rp_sub] at hh
  exact div_le_div_of_nonneg_right hh (by norm_num)

theorem single_iff (hv : traceless V) (hx : proc V X) (hy : proc V Y) :
    Accuracy (single V) X Y ε ↔ tAll V 1 X Y ≤ ε := by
  rw [accuracy_iff (single_law hx) (single_law hy)]
  have hh := single_max hv hx hy
  constructor
  · intro h
    obtain ⟨Ω,_,P,hp,he⟩ := hh.1
    exact he ▸ h _ _ hp
  exact fun ht _ _ _ hp => (hh.2 ⟨_,_,_,hp,rfl⟩).trans ht

theorem single_certified (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (ht : tAll V 1 X Y ≤ ε) : Certified (single V) X Y ε :=
  ⟨single_law hx,single_law hy,(single_iff hv hx hy).mpr ht⟩

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
