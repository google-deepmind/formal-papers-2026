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

public import Papers.quantum_learning_and_measurement.VectorInstrument

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Adaptive histories of the unitary experiment

Histories are dependent pairs. Both the outcome type and the prepared
workspace can vary with the whole classical history. At a cut the quantum
memory is E. Extra classical records, including initial ensemble labels,
are unrestricted except for finiteness.
-/

noncomputable section
namespace Phase.VectorMemory
open Module

variable {p k m d : ℕ} {H E F : Type*} [Fintype H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {B : H → Type*} [∀ h, Fintype (B h)]
    {W : H → Type*} [∀ h, NormedAddCommGroup (W h)] [∀ h, InnerProductSpace ℂ (W h)]
    [∀ h, CompleteSpace (W h)]

/-- A refined family has unit total mass everywhere and its actual
coordinate derivatives at zero satisfy the stated energy bound. -/
structure WithBudget (k m : ℕ) (X : H → Params p → E) : Prop where
  /-- `WithBudget.mass` has type `∀ θ, ∑ h, ‖X h θ‖ ^ 2 = 1`. -/
  mass : ∀ θ, ∑ h, ‖X h θ‖ ^ 2 = 1
  /-- `WithBudget.derivatives` in adaptive histories of the unitary experiment. -/
  derivatives : ∃ y : H → Fin p → E,
    (∀ h i, HasDerivAt (fun t : ℝ => X h (Pi.single i t)) (y h i) 0) ∧
    ∑ h, budget (X h 0) (y h) ≤ f p k m

theorem initial_budget (k : ℕ) (x : H → E) (h : ∑ a, ‖x a‖ ^ 2 = 1) :
    WithBudget k 0 (fun a (_ : Params p) => x a) := by
  exact ⟨fun _ => h, fun _ _ => 0, fun a _ => hasDerivAt_const _ _, by simp⟩

/-- A free instrument, including a possible readout with a different
output space. -/
def process (X : H → Params p → E) (A : ∀ h, Instrument E F (B h)) :
    (Σ h, B h) → Params p → F := fun a θ => (A a.1).op a.2 (X a.1 θ)

theorem process_budget {X : H → Params p → E} (hX : WithBudget k m X)
    (A : ∀ h, Instrument E F (B h)) : WithBudget k m (process X A) := by
  refine ⟨fun θ => ?_, ?_⟩
  · rw [Fintype.sum_sigma]
    simp only [process, Instrument.complete]
    exact hX.mass θ
  obtain ⟨y, hy, hu⟩ := hX.derivatives
  refine ⟨fun a i => (A a.1).op a.2 (y a.1 i),
    fun a i => fixed_map_derivative _ (hy a.1 i), ?_⟩
  rw [Fintype.sum_sigma]
  exact (Finset.sum_le_sum fun h _ => instrument_budget (A h) (X h 0) (y h)).trans hu

/-- A preparation, a physical unitary call and an instrument returning
the persistent memory. Only the new call depends on the parameter. -/
def advance (X : H → Params p → E) (V : ∀ h, E →ₗᵢ[ℂ] Probe p (W h))
    (A : ∀ h, Instrument (Probe p (W h)) E (B h)) :
    (Σ h, B h) → Params p → E :=
  fun a θ => (A a.1).op a.2 (pulse (W a.1) θ (V a.1 (X a.1 θ)))

theorem advance_budget [FiniteDimensional ℂ E] (hd : finrank ℂ E ≤ d)
    {X : H → Params p → E} (hX : WithBudget (min p (d - 1)) m X)
    (V : ∀ h, E →ₗᵢ[ℂ] Probe p (W h)) (A : ∀ h, Instrument (Probe p (W h)) E (B h)) :
    WithBudget (min p (d-1)) (m+1) (advance X V A) := by
  refine ⟨fun θ => ?_, ?_⟩
  · rw [Fintype.sum_sigma]
    refine Eq.trans (Finset.sum_congr rfl fun h _ => ?_) (hX.mass θ)
    exact ((A h).complete (pulse (W h) θ (V h (X h θ)))).trans
      (congrArg (fun r : ℝ => r ^ 2) ((pulse_norm θ _).trans ((V h).norm_map _)))
  obtain ⟨y, hy, hu⟩ := hX.derivatives
  let v := fun h => callTangent (V h) (X h 0) (y h)
  refine ⟨fun a i => (A a.1).op a.2 (v a.1 i), ?_, ?_⟩
  · exact fun a i => fixed_map_derivative _ (call_derivative (V a.1)
      (X := X a.1) (y := y a.1) i (hy a.1 i))
  rw [Fintype.sum_sigma]
  simp only [advance, pulse_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  refine le_trans (Finset.sum_le_sum ?_) (sum_growth (fun h => ‖X h 0‖ ^ 2)
    (fun h => budget (X h 0) (y h)) (fun _ => sq_nonneg _) (fun _ => budget_nonneg _ _)
    (hX.mass 0) hu)
  intro h _
  exact (instrument_budget (A h) (V h (X h 0)) (v h)).trans
    (branch_growth hd (V h) (X h 0) (y h))

/-- A finite refined protocol built from arbitrary initial ensembles,
parameter-independent instruments and adaptive calls. Different memory
dimensions at different nodes fit a common space by padding. -/
inductive Adaptive (p : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    (m : ℕ) → {H : Type} → [Fintype H] → (H → Params p → E) → Prop
  | start {H : Type} [Fintype H] (x : H → E) (hx : ∑ h, ‖x h‖ ^ 2 = 1) :
      Adaptive p E 0 (fun h _ => x h)
  | free {H : Type} [Fintype H] {B : H → Type} [∀ h, Fintype (B h)]
      {m : ℕ} {X : H → Params p → E} (old : Adaptive p E m X)
      (A : ∀ h, Instrument E E (B h)) :
      Adaptive p E m (process X A)
  | call {H : Type} [Fintype H] {B W : H → Type} [∀ h, Fintype (B h)]
      [∀ h, NormedAddCommGroup (W h)] [∀ h, InnerProductSpace ℂ (W h)]
      [∀ h, CompleteSpace (W h)] {m : ℕ} {X : H → Params p → E} (old : Adaptive p E m X)
      (V : ∀ h, E →ₗᵢ[ℂ] Probe p (W h)) (A : ∀ h, Instrument (Probe p (W h)) E (B h)) :
      Adaptive p E (m+1) (advance X V A)

theorem adaptive_budget {H E : Type} [Fintype H] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (hd : finrank ℂ E ≤ d)
    {X : H → Params p → E} (hc : Adaptive p E m X) :
    WithBudget (min p (d-1)) m X := by
  induction hc with
  | start x hx => exact initial_budget _ x hx
  | free _ A ih => exact process_budget ih A
  | call _ V A ih => exact advance_budget hd ih V A

end Phase.VectorMemory
end

end Papers.quantum_learning_and_measurement
