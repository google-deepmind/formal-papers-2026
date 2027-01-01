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

public import Papers.quantum_learning_and_measurement.LearnBridgeApproxRecord
public import Papers.quantum_learning_and_measurement.LearnBridgeNoisyCriterion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Ideal bits and general classical records
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}
namespace Operational
open Info ProductTest Calibration Bands Spectrum Wick

variable {X Y J O I U : Type} [Fintype J] [Fintype U]
    {D : X → Spectrum ι M} {G ε p β : ℝ} {B : BinaryDevice}
    {r N k : ℕ} {i : ι} {P : Spectrum ι M}
open Lines
open Lines.Visible (Restricted Hit)
open Dark (Hardware Achievable mark)

open scoped Classical in
/-- `clean` has type `BinaryDevice` in ideal bits and general classical records. -/
def clean : BinaryDevice := ⟨1,0,by norm_num,le_rfl,le_rfl,by norm_num⟩

open scoped Classical in
theorem clean_law (P : Law Bool) : clean.noisy P = P := by
  have he : (clean.noisy P).p = P.p := by
    funext a
    cases a <;> simp [BinaryDevice.noisy,BinaryDevice.background,clean]
  exact (show ∀ L : Law Bool, L.p = P.p → L = P from by
    intro L h
    cases L; cases P; cases h; rfl) _ he

omit [Fintype J] in
open scoped Classical in
theorem clean_simulates (G : ℝ) (v : J → Line) :
    Simulates (Physical G (some clean)) (Physical G none) v v := by
  intro W hW L h
  cases h with
  | read D A =>
    refine ⟨Unit,inferInstance,Dark.solo,fun _ => records D A,fun _ => .ideal D A,
      fun j a => ?_⟩
    rw [Law.const,bits,clean_law]

open scoped Classical in
/-- Plan in ideal bits and general classical records. -/
inductive Plan (G : ℝ) (D : X → Spectrum ι M) (f : I → O → ℝ) :
    ℕ → ℕ → (X → I → ℝ) → Prop
  | bits {r N : ℕ} {K : X → I → ℝ} (P : Policy (Noisy G D clean) f r N K) : Plan G D f r N K
  | lottery {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      {r N : ℕ} (K : Y → X → I → ℝ)
      (hi : ∀ x i, Integrable (fun y => K y x i) ν)
      (tail : ∀ y, Plan G D f r N (K y)) :
      Plan G D f r N (fun x i => ∫ y, K y x i ∂ν)
  | trial {Y : Type} [MeasurableSpace Y] {μ : X → Measure Y}
      (h : During.Recorded G D μ) {r N : ℕ} (K : Y → X → I → ℝ)
      (hi : ∀ x i, Integrable (fun y => K y x i) (μ x))
      (tail : ∀ y, Plan G D f r N (K y)) :
      Plan G D f (r+1) (N+1) (fun x i => ∫ y, K y x i ∂μ x)
  | cap {r N r' N' : ℕ} {K : X → I → ℝ}
      (hr : r ≤ r') (hn : N ≤ N') (h : Plan G D f r N K) : Plan G D f r' N' K

variable {f : I → O → ℝ} {K : X → I → ℝ}

open scoped Classical in
theorem Plan.unit (h : Plan G D f r N K) (hf : ∀ j o, f j o ∈ Set.Icc (0 : ℝ) 1) :
    ∀ x i, K x i ∈ Set.Icc (0:ℝ) 1 := by
  induction h with
  | bits P => exact P.unit hf
  | cap _ _ _ ih => exact ih
  | lottery ν K hi _ ih =>
    intro x i
    exact ⟨integral_nonneg fun y => (ih y x i).1,
      (integral_mono (hi x i) (integrable_const (1:ℝ)) (fun y => (ih y x i).2)).trans_eq
        (by simp)⟩
  | trial h K hi _ ih =>
    intro x i
    have := h.1 x
    exact ⟨integral_nonneg fun y => (ih y x i).1,
      (integral_mono (hi x i) (integrable_const (1:ℝ)) (fun y => (ih y x i).2)).trans_eq
        (by simp)⟩


end Operational
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
