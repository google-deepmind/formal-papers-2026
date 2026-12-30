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

public import Papers.quantum_learning_and_measurement.ResetBridgePredictArbitrary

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
open QuantumLearning.CombFactor
variable {p : List Port} {g : Register} {x y : Sq p ℂ} {c c' : Circuit p} {z z' : ℂ}

theorem binary_single (hv : traceless V) (hx : proc V X) (hy : proc V Y) :
    ∃ P : Bool → Mat A → ℝ, single V Bool P ∧
      |P true Y - P true X| = tAll V 1 X Y := by
  obtain ⟨F,K,hf,hk,ht,he⟩ := Testing.binary_maximum hv
    (hy.1.isHermitian.sub hx.1.isHermitian)
  let H : Bool → Mat A := fun i => if i then F else K
  have hp (i : Bool) : (H i).PosSemidef := by cases i <;> simp [H,hf,hk]
  have hs : tester V (∑ i, H i) := by simpa [H] using ht
  refine ⟨fun i x => rp (H i) x,⟨H,hp,hs,rfl⟩,?_⟩
  have law := fun Z (hZ : proc V Z) =>
    (single_law hZ _ (fun i x => rp (H i) x) ⟨_,hp,hs,rfl⟩).2
  have ha := law X hx
  have hb := law Y hy
  simp only [Fintype.sum_bool,H,↓reduceIte,Bool.false_eq_true] at ha hb
  have hh : rp K Y - rp K X = -(rp F Y - rp F X) := by linarith only [ha,hb]
  rw [rp_sub,rp_sub,hh,abs_neg] at he
  change |rp F Y - rp F X| = _
  rw [(Testing.single_identity hv hx hy).1]
  linarith only [he]

theorem greatest_event (hv : traceless V) (hx : proc V X) (hy : proc V Y) :
    IsGreatest {z : ℝ | ∃ r, Event (single V) r ∧ |r Y - r X| = z} (tAll V 1 X Y) := by
  constructor
  · obtain ⟨P,hp,he⟩ := binary_single hv hx hy
    refine ⟨_,⟨Bool,_,P,fun i => if i then 1 else 0,hp,by rintro (_|_) <;> simp,rfl⟩,?_⟩
    simpa [expect] using he
  rintro _ ⟨_,hr,rfl⟩
  exact (single_iff hv hx hy).mpr le_rfl _ hr

theorem physical_event (ha : inputDim p ≠ 0) (ho : outputDim p ≠ 0)
    (hc : c.ValidAt z) (hc' : c'.ValidAt z') :
    IsGreatest {u : ℝ | ∃ (T : Tester p (history p)) (E : Bool → Sq p ℂ),
      POVM E ∧ |rp (E true) (T.run c' z' * (T.run c' z')ᴴ) -
        rp (E true) (T.run c z * (T.run c z)ᴴ)| = u}
      (tAll (portSpace p) 1 (c.scaled z) (c'.scaled z')) := by
  let _ := history_nonempty p ha ho
  have hx := c.physical z hc
  have hy := c'.physical z' hc'
  have hv := portSpace_traceless p
  constructor
  · obtain ⟨P,hp,he⟩ := binary_single hv hx hy
    obtain ⟨T,E,hE,rfl⟩ := (realizable ha ho).mp hp
    exact ⟨T,E,hE,by simpa only [terminal_eq ho] using he⟩
  rintro _ ⟨T,E,hE,rfl⟩
  have hh := (single_iff hv hx hy).mpr le_rfl
  have ht := hh.bound (terminal_readable ha ho T Bool E hE)
    (d := fun i => if i then 1 else 0) (by rintro (_|_) <;> simp)
  simpa [expect,terminal_eq ho] using ht

end QuantumLearning.Reset.CalibrationDecisions

end

end Papers.quantum_learning_and_measurement
