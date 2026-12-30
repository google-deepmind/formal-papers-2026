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

public import Papers.quantum_learning_and_measurement.DustUniformHistory

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Measurability when contact is counted at any time in the exposure
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open MeasureTheory
open QuantumLearning.Receiver.Grain.Uniform

variable (p : Uniform.Run)

lemma along_plane (z : ℂ) {t : ℝ} (ht : t ∈ Icc 0 p.T) :
    p.track z t = z.re • p.track 1 t + z.im • p.track Complex.I t := by
  have hplus (a b : ℂ) : p.track (a+b) t = p.track a t + p.track b t := by
    have he := p.agrees (z:=a+b) (p.add_motion a b)
      (by simp only [Pi.add_apply,(p.motion a).2.1,(p.motion b).2.1])
      (by simp only [Pi.add_apply,(p.motion a).2.2,(p.motion b).2.2,add_zero])
    exact (he ht).symm
  have hscale (c : ℝ) (a : ℂ) : p.track (c • a) t = c • p.track a t := by
    have he := p.agrees (z:=c • a) (p.scale_motion c a)
      (by simp only [Pi.smul_apply,(p.motion a).2.1])
      (by simp only [Pi.smul_apply,(p.motion a).2.2,smul_zero])
    exact (he ht).symm
  have he : z.re • (1:ℂ) + z.im • Complex.I = z := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  exact (congrArg (fun u => p.track u t) he).symm.trans
    ((hplus _ _).trans (congrArg₂ (· + ·) (hscale _ _) (hscale _ _)))

lemma continuous_track :
    Continuous (fun x : ℂ × Icc (0:ℝ) p.T => p.track x.1 x.2) := by
  have hc (z : ℂ) : Continuous (fun x : ℂ × Icc (0:ℝ) p.T => p.track z x.2) :=
    (path_continuous (p.motion z).1).domRestrict.comp continuous_snd
  have g := ((Complex.continuous_re.comp continuous_fst).smul (hc 1)).add
    ((Complex.continuous_im.comp continuous_fst).smul (hc Complex.I))
  exact g.congr fun x => (along_plane p x.1 x.2.property).symm

/-- Includes the release time. The trajectory is followed without an intervening collision. -/
def anyContact (r : ℝ) :=
  {z : ℂ | z ∈ impact r ∧ ∃ t ∈ Icc 0 p.T, ‖p.track z t‖ ≤ r}

theorem anyContact_compact (r : ℝ) : IsCompact (anyContact p r) := by
  let T := Icc (0:ℝ) p.T
  let S := {x : ℂ × T | ‖p.track x.1 x.2‖ ≤ r}
  have hc : IsClosed S := isClosed_le (continuous_track p).norm continuous_const
  have hd : IsCompact (impact r) := isCompact_closedBall _ _
  have he : anyContact p r = Prod.fst '' ((impact r ×ˢ (univ : Set T)) ∩ S) := by
    ext z
    constructor
    · rintro ⟨hz,t,ht,hr⟩
      exact ⟨(z,⟨t,ht⟩),⟨⟨hz,mem_univ _⟩,hr⟩,rfl⟩
    rintro ⟨⟨x,t⟩,⟨⟨hx,_⟩,hr⟩,rfl⟩
    exact ⟨hx,t.val,t.property,hr⟩
  rw [he]
  exact ((hd.prod isCompact_univ).inter_right hc).image continuous_fst

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
