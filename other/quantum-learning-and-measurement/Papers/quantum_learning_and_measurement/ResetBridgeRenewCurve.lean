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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewFuture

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

omit [Nonempty A] in
theorem restrict {U : Mat A → Mat α} (h : Dyadic.Stopped V id Ω L U P)
    (f : ℝ → Mat A) :
    Dyadic.Stopped V f Ω L (U ∘ f) (fun y => P y ∘ f) := by
  induction h with
  | measure _ hl hh => exact .measure _ hl hh
  | process hc _ ih => exact .process hc ih
  | step hc hl _ ih => exact .step hc hl ih

omit [Nonempty A] in
theorem Future.restrict (h : Future V L P) (f : ℝ → Mat A) :
    Dyadic.Feasible V f L (fun y => P y ∘ f) := by
  obtain ⟨α,_,_,Z,hz,ht,hP⟩ := h
  exact ⟨α,inferInstance,inferInstance,Z,hz,ht,Renewal.restrict hP f⟩

omit [Nonempty A] in
theorem protocol_diff {U : Mat A → Mat α} (h : Dyadic.Stopped V id Ω L U P)
    {f : ℝ → Mat A} (hf : HasDerivAt f D t) (hu : DifferentiableAt ℝ (U ∘ f) t)
    (y : Ω) : DifferentiableAt ℝ (P y ∘ f) t := by
  induction h with
  | @measure α _ _ _ X H _ _ =>
    exact (hasDerivAt_rp hu.hasDerivAt (H y)).differentiableAt
  | @process α ι _ _ _ B _ _ C S X P hc _ ih =>
    exact (HasDerivAt.fun_sum fun i _ => (ih i
      ((C i).map.toContinuousLinearMap.differentiableAt.comp t hu)).hasDerivAt).differentiableAt
  | @step α ι _ _ _ B _ _ depth C S U P hc _ _ ih =>
    have he (i : ι) := (C i).map.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (copies_derivative hf (depth i))
    exact (HasDerivAt.fun_sum fun i _ => (ih i
      (Archive.tensor_derivative hu.hasDerivAt (he
          i)).differentiableAt).hasDerivAt).differentiableAt

omit [Nonempty A] in
theorem Future.continuous (h : Future V L P) (X Y : Mat A) (y : Ω) :
    Continuous (P y ∘ blend X Y) := by
  obtain ⟨_,_,_,_,_,_,hP⟩ := h
  exact continuous_iff_continuousAt.mpr fun s =>
    (protocol_diff hP (Archive.blend_derivative X Y s) (differentiableAt_const _) y).continuousAt

theorem Future.information (h : Future V L P) (hv : traceless V)
    (hx : proc V X) (hy : proc V Y) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hs : Schedules m L) (hb : 0 < b) :
    Smooth (record P X Y t) ∧ (∀ s, ∑ y, record P X Y t y s = 1) ∧
      StopFilter.information (record P X Y t) ≤
        6 * (localInfo V X Y t b / b) * price m b L := by
  let W := (1 : ℝ →L[ℝ] ℝ).smulRight (Y-X)
  have hw : Surface V (visit X Y t) W := local_model hv (isOpen_Ioo.mem_nhds ht) (along hx hy)
    (Archive.blend_derivative X Y t).hasFDerivAt
  have hz : center t (Set.Ioo 0 1) 0 = t := by simp [center]
  have ha : W 1 = Y-X := one_smul ℝ _
  have hh := upper (h.restrict (visit X Y t)) hw hs 1 hb
  have he : observe 1 (fun y => P y ∘ visit X Y t) = record P X Y t := by
    funext y z
    rw [observe,StopBridge.line,smul_eq_mul,_root_.mul_one]
    rfl
  rw [earned,he,coefficient,allInfo,ha] at hh
  have ho : visit X Y t 0 = blend X Y t := by rw [visit,Function.comp_apply,hz]
  rw [ho] at hh
  exact hh

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
