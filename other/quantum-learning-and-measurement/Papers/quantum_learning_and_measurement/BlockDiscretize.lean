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

public import Papers.quantum_learning_and_measurement.BlockPlans

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact finite replacement of instruments with densities

A single finite survey agrees with the original learner on any chosen
finite list of measurable tests, simultaneously on every physical last
channel. The quadrature step first applies to finitely many channels.
Matching the determining probes and then one further arbitrary point
removes this restriction without taking any limit.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v w

open MeasureTheory
namespace Last

variable {B P M : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M]
  {r k n : ℕ} {Ω : Type v} [MeasurableSpace Ω]
  {ρ : Mat (B × P) → Mat M} {p : Source B P → Set Ω → ℝ}

/-- Laboratory with a normalized start at a complete block boundary. -/
def Learner (r n : ℕ) (p : Source B P → Set Ω → ℝ) : Prop :=
  ∃ (M : Type u) (_ : Fintype M) (_ : DecidableEq M) (σ : Mat M),
    0 ≤ σ ∧ Matrix.trace σ = 1 ∧ Dynamics r 0 n (fun _ => σ) p

theorem Dynamics.finite (h : Dynamics r k n ρ p) (S : Finset (Source B P))
    (T : Finset (Set Ω)) (hT : ∀ s ∈ T, MeasurableSet s) :
    ∃ C : Plan Ω r k n ρ, ∀ X ∈ S, ∀ s ∈ T, C.mass X s = p X s := by
  classical
  induction h with
  | @emit M _ _ k n ρ y =>
    refine ⟨Plan.close ρ k (Report.say_bound y), ?_⟩
    intro X hx s hs
    rw [Plan.close_mass, Report.say_mass]
    simp [Set.indicator]
  | final room next ih =>
    obtain ⟨C, he⟩ := ih
    exact ⟨Plan.deliver room C, he⟩
  | @reset M N _ _ _ _ k n ρ σ hp ht p next ih =>
    obtain ⟨C, he⟩ := ih
    refine ⟨Plan.close ρ k (C.launch_bound hp ht), ?_⟩
    intro X hx s hs
    rw [Plan.close_mass, Plan.launch_mass, he _ hx _ hs]
  | @branch M N G _ _ _ _ _ k n ρ I _ μ _ K hi ht q hq next ih =>
    let f := fun i (z : S × T) => q i z.1.val z.2.val
    have hf (z : S × T) : Integrable (fun i => f i z) μ :=
      hq _ _ (hT _ z.2.property)
    obtain ⟨m, b, w, hw, hk, he⟩ := Cubature.simultaneous hi (q := f) hf
    rw [ht] at hk
    choose C hc using ih
    refine ⟨Plan.sample (fun i => K (b i)) w hw hk (fun i => C (b i)), ?_⟩
    intro X hx s hs
    rw [Plan.sample_mass]
    exact (sum_congr rfl fun i _ => congrArg (w i * ·) (hc (b i) _ hx _ hs)).trans
      (he (⟨X, hx⟩, ⟨s, hs⟩))

namespace Learner

theorem finite (h : Learner r n p) (S : Finset (Source B P))
    (T : Finset (Set Ω)) (hT : ∀ s ∈ T, MeasurableSet s) :
    ∃ R : Report B P Ω r, R.Bounded n ∧ ∀ X ∈ S, ∀ s ∈ T, R.mass X s = p X s := by
  obtain ⟨M, _, _, σ, hp, ht, hd⟩ := h
  obtain ⟨C, he⟩ := hd.finite S T hT
  refine ⟨C.launch hp ht, C.launch_bound hp ht, ?_⟩
  intro X hx s hs
  rw [Plan.launch_mass, he _ hx _ hs]

/-- Finite replacement with exact agreement for every physical last channel. -/
theorem exact_report (h : Learner r n p) (T : Finset (Set Ω)) (hT : ∀ s ∈ T, MeasurableSet s) :
    ∃ R : Report B P Ω r, R.Bounded n ∧ ∀ X, ∀ s ∈ T, R.mass X s = p X s := by
  classical
  obtain ⟨S, hS⟩ := Degree.probes (B := B) (P := P) n
  obtain ⟨R, hr, he⟩ := h.finite S T hT
  refine ⟨R, hr, ?_⟩
  intro X s hs
  obtain ⟨Q, hq, ha⟩ := h.finite (insert X S) T hT
  have hh := hS _ _ (R.degree hr s) (Q.degree hq s) (by
    intro Y hy
    rw [he Y hy _ hs, ha Y (mem_insert_of_mem hy) _ hs])
  exact (Complex.ofReal_injective (congrFun hh X)).trans (ha X (mem_insert_self _ _) _ hs)

theorem mono (h : Learner r n p) (X : Source B P)
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) (hle : s ⊆ t) :
    p X s ≤ p X t := by
  obtain ⟨M, _, _, σ, hp, _, hd⟩ := h
  exact hd.mono X hp hs ht hle

end Learner
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
