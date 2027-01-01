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

public import Papers.quantum_learning_and_measurement.ResetBridgeClockReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integrating the sharp phase slope with adaptive choices between blocks
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


open QuantumLearning.GuardedPhase Phase.UnitaryMemory
namespace Precision.Clock

variable {M : ℕ} {L : Set (List ℕ)} {t : ℝ}


open Archive
variable {α : Type} [Fintype α] [DecidableEq α]
  {P : Mat Wire → Mat α → ℝ} {Z : Mat α}

lemma block_bound (t : ℝ) (L : Set (List ℕ)) :
    BlockBounds channelSpace (X t) (D t) L duration := by
  intro l hs i hi ι _ H hh ht
  have h := fisher_le_jAll channel_traceless (valid t) (amplitude t) ⟨W t,centered t⟩ hh ht
  exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,h.trans (all_bound i t)⟩

lemma sufficient (hl : Schedules M L) : Budget L duration (weight L) M := by
  intro l hs
  exact ⟨cost_upper hl hs _,(Nat.cast_le.mpr (hl.total l hs).le)⟩

lemma free : support channelSpace 0 = 0 := by
  obtain ⟨Y,_,he⟩ := (support_duality channel_traceless 0).1.1
  rw [← he,rp,zero_mul,trace_zero,Complex.zero_re]

theorem slope_bound (hl : Schedules M L) (hp : Plan channelSpace L P)
    (hz : Z.PosSemidef) (ht : Z.trace = 1) (t : ℝ) :
    ∃ d, HasDerivAt (fun u => P (X u) Z) d t ∧ |d| ≤ Real.sqrt (weight L) := by
  obtain ⟨_,_,he,_,hh,_⟩ := curve_data (show t ∈ Set.Ioo (t-1) (t+1) by constructor <;> linarith)
    (fun u _ => valid u) (derivative t) (amplitude t)
  have h := hp.derivative (R := 0) channel_traceless (valid t) he (kernel t)
    (by simpa only [add_zero]) (by simpa only [add_zero] using derivative t)
    (block_bound t L) (sufficient hl) hz ht
  simpa only [free,mul_zero,add_zero] using h

theorem contrast_bound (hl : Schedules M L) (hp : Plan channelSpace L P)
    (hz : Z.PosSemidef) (ht : Z.trace = 1) (t : ℝ) :
    contrast P (X 0) (X t) Z ≤ |t| * Real.sqrt (weight L) / 2 := by
  choose d hd hb using slope_bound hl hp hz ht
  have h (a b : ℝ) (hab : a ≤ b) :
      |P (X b) Z-P (X a) Z| ≤ (b-a)*Real.sqrt (weight L) := by
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun u => P (X u) Z) (a := a) (b := b) (f' := d)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x _ => (Real.norm_eq_abs _).trans_le (hb x)) b (Set.right_mem_Icc.mpr hab)
    rwa [Real.norm_eq_abs,mul_comm] at hh
  unfold contrast
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rcases le_total 0 t with hu|hu
  · simpa only [sub_zero,abs_of_nonneg hu] using h 0 t hu
  · rw [abs_sub_comm,abs_of_nonpos hu]
    simpa only [zero_sub] using h t 0 hu

theorem archive_bound (hl : Schedules M L) (hm : 0 < M) (t : ℝ) :
    archiveValue channelSpace L (X 0) (X t) ≤ |t| * Real.sqrt (weight L)/2 := by
  obtain ⟨p,hp,_⟩ := hardware_binary channel_traceless (valid 0) (valid t) hm hl
  apply csSup_le ⟨_,hp.member hl (valid 0) (valid t)⟩
  rintro _ ⟨α,_,_,P,Z,h,hz,ht,rfl⟩
  exact contrast_bound hl h hz ht t

end Precision.Clock
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
