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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateTotal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Probability of surviving the first stages with a common random projection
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
variable {N L i i₀ : ℕ}
variable {steps : Fin (L + 1) → ℕ}

open scoped Classical in
theorem count_le (ℓ : ℕ) : (Fintype.card (Project.Index ℓ):ℝ) ≤ 2*size ℓ := by
  let f (a : Project.Index ℓ) : Fin (2^(ℓ+1)) :=
    ⟨a.val.natAbs,(shell_iff.mp (mem_filter.mp a.property).1).1⟩
  have hi : Function.Injective f := by
    intro a b hab
    have he : a.val.natAbs = b.val.natAbs := congrArg Fin.val hab
    have hh := (mem_filter.mp a.property).2
    have hu := (mem_filter.mp b.property).2
    exact Subtype.ext (by omega)
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin,pow_succ'] at hc
  unfold size
  exact_mod_cast hc

open scoped Classical in
/-- `probability` is given by `(Project.observeBatch B T P s t ℓ).avg fun data => (screen B T P
a.val steps).avg fun w => mark (live B T (scale ι M s) t (Project.estimator B T s t ℓ data a) w
j)`. -/
def probability (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (s t : ℝ) (a : Project.Index ℓ) (steps : Fin (L + 1) → ℕ) (j : ℕ) :=
  (Project.observeBatch B T P s t ℓ).avg fun data =>
    (screen B T P a.val steps).avg fun w =>
      mark (live B T (scale ι M s) t (Project.estimator B T s t ℓ data a) w j)

open scoped Classical in
theorem probability_unit (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (s t : ℝ) (a : Project.Index ℓ) (steps : Fin (L + 1) → ℕ) (j : ℕ) :
    probability B T P s t a steps j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Law.nonneg _ fun _ => Law.nonneg _ fun _ => mark_pos _,
    Law.upper _ fun _ => Law.upper _ fun _ => mark_le _⟩

variable [Nonempty ι]

open scoped Classical in
theorem likelihood (T : Tuning M G) (hp : Moment P s)
    (hb : Valid B t (Project.height s ℓ) (extent ℓ) N steps)
    (a : Project.Index ℓ) (j : ℕ) (i : Fin (L + 1)) :
    probability B T P s t a steps (i.val+1) ≤
      keepFactor ι * (Real.exp (-rung (extent ℓ) L i.val) +
        Original.size (Project.residual s P ℓ a) / t) + Project.risk B T P s t j a / t^(2*j) := by
  have ht := hb.accuracy
  have h (data : Project.BatchData B ι s t ℓ) :=
    retained T hb (projection hp a) (Project.estimator B T s t ℓ data a) i
      (fun w => live B T (scale ι M s) t (Project.estimator B T s t ℓ data a) w (i.val+1))
      (fun w hw => hw i (Nat.lt_succ_self _)) (2*j)
  apply le_of_mul_le_mul_right _ (show 0 < t^(2*j) by positivity)
  unfold probability
  rw [← Law.right]
  refine (Law.mono _ h).trans ?_
  rw [Law.add,Law.const,add_mul,div_mul_cancel₀ _ (by positivity : t^(2*j) ≠ 0)]
  rw [mul_assoc (keepFactor _) _ (t^(2*j)),add_mul,mul_comm (t^(2*j)) (fraction _ _)]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
    (zero_le_one.trans (keepFactor_one ι))) le_rfl


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
