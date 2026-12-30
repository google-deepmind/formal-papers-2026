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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateCapped

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Euclidean distances and a uniform noise envelope from the projected spectrum
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0 : ℝ) 1} {U V : Feature ι}

open scoped Classical in
/-- `gap` is given by `Original.size (U-V)`. -/
def gap (U V : Feature ι) := Original.size (U-V)

open scoped Classical in
theorem gap_eq (U V : Feature ι) :
    gap U V = ‖(WithLp.toLp 2 U : EuclideanSpace ℂ (Dark.Index ι)) - WithLp.toLp 2 V‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

open scoped Classical in
theorem gap_nn (U V : Feature ι) : 0 ≤ gap U V := Original.size_nonneg _

open scoped Classical in
theorem gap_comm (U V : Feature ι) : gap U V = gap V U := by
  rw [gap_eq,gap_eq,norm_sub_rev]

open scoped Classical in
theorem triangle (U V W : Feature ι) : gap U W ≤ gap U V + gap V W := by
  rw [gap_eq,gap_eq,gap_eq]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

open scoped Classical in
/-- `scale` is given by `1 + traceFactor ι * (1 + Project.smoothCost ι M s)`. -/
def scale (ι : Type) [Fintype ι] (M s : ℝ) :=
  1 + traceFactor ι * (1 + Project.smoothCost ι M s)

open scoped Classical in
theorem smoothCost_nn (ι : Type) [Fintype ι] (hm : 0 ≤ M) (s : ℝ) :
    0 ≤ Project.smoothCost ι M s := by
  have := Project.amp_nn s
  unfold Project.smoothCost Original.dimension
  positivity

open scoped Classical in
theorem scale_ge (ι : Type) [Fintype ι] (hm : 0 ≤ M) (s : ℝ) : 1 ≤ scale ι M s := by
  have := smoothCost_nn ι hm s
  unfold scale traceFactor
  exact le_add_of_nonneg_right (by positivity)

open scoped Classical in
/-- Fields of `Geometry` for euclidean distances and a uniform noise envelope from the projected
spectrum: `lower`, `nonneg`, `trace`. -/
structure Geometry (P : Spectrum ι M) (n : ℤ) (W : Feature ι) (v h : ℝ) : Prop where
  /-- `Geometry.lower` has type `1 ≤ v`. -/
  lower : 1 ≤ v
  /-- `Geometry.nonneg` has type `0 ≤ h`. -/
  nonneg : 0 ≤ h
  /-- `Geometry.trace` has type `P.both n ≤ v * (h + gap (target P n) W)`. -/
  trace : P.both n ≤ v * (h + gap (target P n) W)

open scoped Classical in
theorem projection (hp : Moment P s) (a : Project.Index ℓ) :
    Geometry P a.val (Project.project s (Project.field P ℓ) a) (scale ι M s)
      (Project.height s ℓ) := by
  have hm := P.nonneg
  have hs := smoothCost_nn ι hm s
  have ht := Project.height_nn s ℓ
  have hc : 0 ≤ traceFactor ι := by unfold traceFactor; positivity
  have he := Project.projected_field hp a
  set V := Project.project s (Project.field P ℓ) a
  have hu := gap_nn (target P a.val) V
  refine ⟨scale_ge ι hm s,ht,?_⟩
  have hv := baseline_power P a.val (show radius V ≤
    traceFactor ι * (Project.smoothCost ι M s * Project.height s ℓ) from
      mul_le_mul_of_nonneg_left ((Original.norm_size _).trans he) hc)
  have hn : near (target P a.val) V ≤ traceFactor ι * gap (target P a.val) V :=
    mul_le_mul_of_nonneg_left (Original.norm_size _) hc
  unfold scale
  linarith [mul_nonneg hc ht,mul_nonneg (mul_nonneg hc hs) hu]

open scoped Classical in
/-- `weight` is given by `Dark.level T * v`. -/
def weight (T : Tuning M G) (v : ℝ) := Dark.level T * v

open scoped Classical in
theorem weight_ge (T : Tuning M G) (hv : 1 ≤ v) : 1 ≤ weight T v :=
  one_le_mul_of_one_le_of_one_le (level_one T) hv

open scoped Classical in
theorem Geometry.proxy (hg : Geometry P n U v h) (B : BinaryDevice) (T : Tuning M G)
    (z : Menu ι) : Proxy B (weight T v) (h + gap (target P n) U)
      (weightAt T P n z) (ideal T P n z) :=
  lift_proxy (Dark.proxy B T P n z) hg.lower hg.trace


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
