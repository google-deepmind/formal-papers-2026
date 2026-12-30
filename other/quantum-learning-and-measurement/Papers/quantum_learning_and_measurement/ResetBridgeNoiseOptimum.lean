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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseDeadline

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact protected information and an identical arm pair
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}


theorem coherent (hv : Valid v) (hm : 0 < m) :
    uniformH m (noise v) ^ 2 = formula m v := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let b := uniform m (strength m v)
  let d := uniform m 1
  let C := uniform m (noise v)
  have hb : b ∈ cube (Fin m) := fun _ =>
    ⟨(strength_range hv hm).1.le,(strength_range hv hm).2⟩
  have hmax := (stationary_iff_max (d:=d) (C:=C) (fun _ => zero_lt_one)
    (fun _ => noise_pos hv) hb).mp (stationary hv hm)
  have hg : IsGreatest (response d C '' cube (Fin m)) (response d C b) := by
    refine ⟨⟨_,hb,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hmax y hy
  have he : response d C b = (m:ℝ) * strength m v * kept m v ^ m := by
    simp [response_product,b,C,d,uniform,kept,retained]
  change (sSup (response d C '' cube (Fin m)))^2 = _
  rw [hg.csSup_eq,he,← reward_eq hv hm,reward,slopeSize]
  have hpow : kept m v ^ m = kept m v ^ (m-1) * kept m v := by
    rw [← pow_succ,Nat.sub_add_cancel hm]
  rw [hpow]
  ring

theorem design (hv : Valid v) (hm : 0 < m) :
    ∃ Z, Arm v Z (kept m v) (slopeSize m v) := by
  obtain ⟨Z,hz,he,hd⟩ := phase_block hv
    (show strength m v ∈ Set.Icc (0:ℝ) 1 from
      ⟨(strength_range hv hm).1.le,(strength_range hv hm).2⟩)
  refine ⟨Z,hz,he,?_⟩
  rw [hd,slopeSize,kept,Complex.ofReal_mul,mul_assoc]

theorem optimum (hv : Valid v) (hm : 0 < m) :
    IsGreatest (protectedValues (uniform m v) (uniform m 1)) (formula m v) := by
  rw [← coherent hv hm]
  exact protected_optimum (v:=uniform m v) (d:=uniform m 1) (fun _ => hv) (fun _ => zero_le_one)

theorem lower (hv : Valid v) (hm : 0 < m) : formula m v ≤ J m v := by
  obtain ⟨Z,hZ⟩ := design hv hm
  rw [← reward_eq hv hm]
  exact hZ.lower (visible hv) _

theorem sign_optimum (hv : Valid v) (hm : 0 < m) :
    ∃ (Z : Mat Wire) (E : Bool → Mat Q),
      Arm v Z (kept m v) (slopeSize m v) ∧ (∀ b, (E b).PosSemidef) ∧ ∑ b, E b = 1 ∧
      (∀ b, rp (E b) (state (coherence (uniform m v) (fun _ => Z))) = 1/2) ∧
      protectedInfo (uniform m v) (uniform m 1) (fun _ => Z) E = formula m v := by
  obtain ⟨Z,hZ⟩ := design hv hm
  obtain ⟨E,he,ht,hb,hi⟩ := hZ.sign m
  exact ⟨Z,E,hZ,he,ht,hb,hi.trans (reward_eq hv hm)⟩

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
