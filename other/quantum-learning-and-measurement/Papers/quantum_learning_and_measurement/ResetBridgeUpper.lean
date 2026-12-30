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

public import Papers.quantum_learning_and_measurement.ResetBridgeLine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The binary upper bound for a schedule-constrained archive

The two endpoints may be singular.  All choices of the archive
instrument, fresh positive block, and subsequent quantum readout
can depend on the previous record.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open Archive

/-- `phaseValue` is given by `familyNorm L (blockValue V (mid X Y) (Y-X))`. -/
def phaseValue {n : Type} [Fintype n] [DecidableEq n]
    (V : Submodule ℝ (Mat n)) (X Y : Mat n) (L : Set (List ℕ)) : ℝ :=
  familyNorm L (blockValue V (mid X Y) (Y-X))

/-- `contrast` is given by `|P Y Z - P X Z| / 2`. -/
def contrast {n α : Type} (P : Mat n → Mat α → ℝ) (X Y : Mat n) (Z : Mat α) : ℝ :=
  |P Y Z - P X Z| / 2

variable {n α : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable [Fintype α] [DecidableEq α]
variable {V : Submodule ℝ (Mat n)} {X Y E R : Mat n} {M : ℕ} {L : Set (List ℕ)}
  {P : Mat n → Mat α → ℝ} {Z : Mat α}

omit [Nonempty n] in
theorem contrast_le_one (hp : Plan V L P) (hx : proc V X) (hy : proc V Y)
    (hZ : Z.PosSemidef) (h₁ : Z.trace = 1) : contrast P X Y Z ≤ 1 := by
  have h := (abs_sub (P Y Z) (P X Z)).trans
    (add_le_add ((hp.readout hy).bounded hZ) ((hp.readout hx).bounded hZ))
  rw [h₁,Complex.one_re] at h
  unfold contrast
  linarith

theorem archive_slope (hp : Plan V L P) (hv : traceless V)
    (hx : proc V X) (hy : proc V Y) (hl : Schedules M L)
    (hZ : Z.PosSemidef) (h₁ : Z.trace = 1)
    (he : E.IsHermitian) (hs : respects (mid X Y) E) (hd : Y - X = E + R)
    (hb : phaseValue V X Y L ≤ 9 / 50) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ d, HasDerivAt (fun u => P (blend X Y u) Z) d t ∧
      |d| ≤ infoWeight * Real.sqrt M * Real.sqrt (jOne V (mid X Y) E) /
          Real.sqrt (2*min t (1-t)) +
        2*(defectWeight * M * support V R + phaseWeight * phaseValue V X Y L) := by
  let a := Real.sqrt (jOne V (mid X Y) E) / Real.sqrt (2*min t (1-t))
  let b := blockValue V (mid X Y) (Y-X)
  have ha : 0 ≤ a := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hr := support_nonneg hv R
  have hf : HasDerivAt (blend X Y) (E+R) t := hd ▸ blend_derivative X Y t
  have hz (F : Mat n) (hF : tester V F) : rp F (E+R) = 0 := by
    rw [← hd,rp_comm,rp,difference_zero hx hy F hF,Complex.zero_re]
  have hu : BlockBounds V (blend X Y t) E L (fun i => blockLimit a (b i) (support V R) i) := by
    intro l h i hi ω _ G hG hg
    have ht' : b i ≤ 9/50 :=
      (member_le_path b hi).trans ((path_le hl h b).trans hb)
    exact segment_block hv hx hy hs he hd ht ht' hG hg
  obtain ⟨d,h₀,h⟩ := hp.derivative hv (hx.blend hy ht.1.le ht.2.le) he (hs.move hx.1 hy.1 ht)
    hz hf hu (block_budget hl ha hr b) hZ h₁
  rw [Real.sqrt_sq (allowance_nonnegative ha (family_nonneg hl b) hr M)] at h
  refine ⟨d,h₀,h.trans_eq ?_⟩
  change allowanceSum M a (phaseValue V X Y L) (support V R) + _ = _
  unfold allowanceSum a
  ring

theorem archive_upper (hp : Plan V L P) (hv : traceless V)
    (hx : proc V X) (hy : proc V Y) (hm : 0 < M) (hl : Schedules M L)
    (hZ : Z.PosSemidef) (h₁ : Z.trace = 1)
    (hb : phaseValue V X Y L ≤ 9 / 50) :
    contrast P X Y Z ≤ 109/20 * reportValue V (mid X Y) (Y-X) M +
      phaseWeight * phaseValue V X Y L := by
  obtain ⟨E,R,he,_,hd,hs,h⟩ := finite_split hv (hx.mid hy).1
    (hy.1.isHermitian.sub hx.1.isHermitian) hm
  have hu := full_segment (hp.along X Y Z) (fun _ ht =>
    archive_slope hp hv hx hy hl hZ h₁ he hs hd hb ht)
  have h₀ : blend X Y 0 = X := by simp [blend]
  have h₂ : blend X Y 1 = Y := by simp [blend]
  rw [h₀,h₂] at hu
  unfold contrast
  linarith only [hu,h]

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
