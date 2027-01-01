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

public import Papers.quantum_learning_and_measurement.StopBridgeAggregate

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

variable {E F H : Type} [Fintype H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {B : H → Type} [∀ a, Fintype (B a)] {c : Counter p}

/-- Total derivative energy includes the classical part.
The second invariant tracks every spectral tail left in the register. -/
structure Track (c : Counter p) (X : H → Params p → E) : Prop where
  /-- `Track.mass` has type `∀ θ, ∑ a, ‖X a θ‖^2 = 1`. -/
  mass : ∀ θ, ∑ a, ‖X a θ‖^2 = 1
  /-- `Track.derivatives` in the companion construction. -/
  derivatives : ∃ y : H → Fin p → E,
    (∀ a i, HasDerivAt (fun t : ℝ => X a (Pi.single i t)) (y a i) 0) ∧
    (∑ a, budget (X a 0) (y a) ≤ c.info) ∧
    TailLE (totals (fun a => X a 0) y) c.x

theorem Track.start (p : ℕ) (x : H → E) (hx : ∑ a, ‖x a‖ ^ 2 = 1) :
    Track (Counter.initial p) (fun a _ => x a) := by
  refine ⟨fun _ => hx,fun _ _ => 0,fun _ _ => hasDerivAt_const _ _,?_,?_⟩
  · simp [Counter.initial]
  apply tail_mono
  intro i
  have he (a) : retained (x a) (fun _ : Fin p => 0) = 0 := by
    ext v
    simp [retained_apply,columns_apply]
  simp [totals,scales,he,spectrum,Counter.initial]

variable {X : H → Params p → E}

theorem Track.free (ht : Track c X) (A : ∀ a, Instrument E F (B a)) :
    Track c (process X A) := by
  obtain ⟨y,hy,hb,hs⟩ := ht.derivatives
  refine ⟨?_,fun a i => (A a.1).op a.2 (y a.1 i),
    fun a i => fixed_map_derivative _ (hy a.1 i),?_,?_⟩
  · intro θ
    rw [Fintype.sum_sigma]
    simp only [process,Instrument.complete]
    exact ht.mass θ
  · rw [Fintype.sum_sigma]
    exact (sum_le_sum (fun a _ => instrument_budget (A a) (X a 0) (y a))).trans hb
  refine TailLE.trans ?_ hs
  intro j
  unfold totals
  simp only [Fintype.sum_sigma,tail_sum]
  refine sum_le_sum fun a _ => ?_
  have hh := free_tail (A a) (X a 0) (y a) j
  unfold outcomes at hh
  rw [tail_sum] at hh
  exact hh

variable {W : H → Type} [∀ a, NormedAddCommGroup (W a)] [∀ a, InnerProductSpace ℂ (W a)]
  [∀ a, CompleteSpace (W a)]

/-- `query` is given by `(A h.1).op h.2 (pulse (W h.1) θ (V h.1 (X h.1 θ)))`. -/
def query (X : H → Params p → E) (V : ∀ a, E →ₗᵢ[ℂ] Probe p (W a))
    (A : ∀ a, Instrument (Probe p (W a)) F (B a)) (h : Σ a, B a) (θ : Params p) :=
  (A h.1).op h.2 (pulse (W h.1) θ (V h.1 (X h.1 θ)))

theorem Track.call (ht : Track c X) (V : ∀ a, E →ₗᵢ[ℂ] Probe p (W a))
    (A : ∀ a, Instrument (Probe p (W a)) F (B a))
    {k : ℕ} (hk : finrank ℂ F ≤ k + 1) :
    Track (c.step k) (query X V A) := by
  obtain ⟨y,hy,hb,hs⟩ := ht.derivatives
  let z := fun a => callTangent (V a) (X a 0) (y a)
  let v := fun (h : Σ a, B a) i => (A h.1).op h.2 (z h.1 i)
  refine ⟨?_,v,?_,?_,?_⟩
  · intro θ
    rw [Fintype.sum_sigma]
    refine Eq.trans (sum_congr rfl fun a _ => ?_) (ht.mass θ)
    exact ((A a).complete (pulse (W a) θ (V a (X a θ)))).trans
      (congrArg (fun r : ℝ => r^2) ((pulse_norm θ _).trans ((V a).norm_map _)))
  · exact fun a i => fixed_map_derivative _ (call_derivative (V a.1)
      (X:=X a.1) (y:=y a.1) i (hy a.1 i))
  · rw [Fintype.sum_sigma]
    simp only [query,pulse_zero,ContinuousLinearMap.one_def,ContinuousLinearMap.id_apply]
    exact (sum_le_sum fun a _ => instrument_budget (A a) (V a (X a 0)) (z a)).trans
      (calls_gain (fun a => X a 0) y V (ht.mass 0) hs hb k)
  apply c.step_tail k (totals_sorted _ _) (totals_supported _ _ hk)
  refine TailLE.trans ?_ (proposals_tail (fun a => X a 0) y (ht.mass 0) hs)
  intro j
  unfold totals proposals
  simp only [query,pulse_zero,ContinuousLinearMap.one_def,ContinuousLinearMap.id_apply,
    Fintype.sum_sigma,tail_sum]
  refine sum_le_sum fun a _ => ?_
  have hh := query_tail (V a) (A a) (X a 0) (y a) j
  unfold outcomes at hh
  rw [tail_sum] at hh
  exact hh

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
