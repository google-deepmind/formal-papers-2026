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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewSegment

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge Precision Reuse

variable {A Ω α : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  [Fintype α] [DecidableEq α]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {P : Ω → Mat A → ℝ} {L : Set (List ℕ)} {X Y Z D : Mat A}
  {t w : ℝ} {d : Ω → ℝ}

/-- `stopErrors` is given by `{z | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → Mat A → ℝ) (d : Ω → ℝ),
Future V L P ∧ (∀ y, d y ∈ Set.Icc (0:ℝ) 1) ∧ |expect P d Y - expect P d X| = z}`. -/
def stopErrors (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (X Y : Mat A) : Set ℝ :=
  {z | ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → Mat A → ℝ) (d : Ω → ℝ),
    Future V L P ∧ (∀ y, d y ∈ Set.Icc (0:ℝ) 1) ∧
      |expect P d Y - expect P d X| = z}

/-- `dstop` is given by `sSup (stopErrors V L X Y)`. -/
def dstop (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (X Y : Mat A) :=
  sSup (stopErrors V L X Y)

omit [Nonempty A] in
lemma errors_one (hx : proc V X) (hy : proc V Y) : (1:ℝ) ∈ upperBounds (stopErrors V L X Y) := by
  rintro _ ⟨_,_,_,_,hp,hd,rfl⟩
  exact hp.trivial hx hy hd

omit [Nonempty A] in
theorem dstop_range (hx : proc V X) (hy : proc V Y) (L : Set (List ℕ)) :
    dstop V L X Y ∈ Set.Icc 0 1 := by
  refine ⟨Real.sSup_nonneg ?_,Real.sSup_le (fun _ he => errors_one hx hy he) zero_le_one⟩
  rintro _ ⟨_,_,_,_,_,_,rfl⟩
  exact abs_nonneg _

omit [Nonempty A] in
theorem Future.le_dstop (h : Future V L P) (hx : proc V X) (hy : proc V Y)
    (hd : ∀ y, d y ∈ Set.Icc (0 : ℝ) 1) :
    |expect P d Y - expect P d X| ≤ dstop V L X Y :=
  le_csSup ⟨_,errors_one hx hy⟩ ⟨Ω,inferInstance,P,d,h,hd,rfl⟩

omit [Nonempty A] in
theorem dstop_comm (V : Submodule ℝ (Mat A)) (L : Set (List ℕ)) (X Y : Mat A) :
    dstop V L X Y = dstop V L Y X := by
  unfold dstop stopErrors
  simp only [abs_sub_comm (expect _ _ Y)]

omit [Nonempty A] in
theorem dstop_triangle (hx : proc V X) (hy : proc V Y) (hz : proc V Z)
    (L : Set (List ℕ)) :
    dstop V L X Z ≤ dstop V L X Y + dstop V L Y Z := by
  refine Real.sSup_le ?_ (add_nonneg (dstop_range hx hy L).1 (dstop_range hy hz L).1)
  rintro _ ⟨_,_,P,d,h,hd,rfl⟩
  rw [add_comm (dstop V L X Y)]
  exact (abs_sub_le (expect P d Z) (expect P d Y) (expect P d X)).trans
    (add_le_add (h.le_dstop hy hz hd) (h.le_dstop hx hy hd))

theorem segment (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hs : Schedules m L) (hb : 0 < b) :
    dstop V L X Y ≤ min 1 (√(60 * price m b L) * proxy V X Y b) := by
  refine Real.sSup_le ?_ (le_min zero_le_one
    (mul_nonneg (Real.sqrt_nonneg _) (proxy_nonneg V X Y b)))
  rintro _ ⟨_,_,_,_,hp,hd,rfl⟩
  exact hp.segment hv hx hy hs hb hd

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
