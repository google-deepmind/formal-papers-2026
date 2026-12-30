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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorSurvey

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}
variable {W : Type} [MeasurableSpace W]

open Finset
variable {p : Source B P → Set W → ℝ}

theorem events (h : Learner r n p) (loss : Source B P → W → ℝ)
    (hl : ∀ X Z y, loss X y ≤ ‖X.val - Z.val‖ + loss Z y)
    (hm : ∀ X e, MeasurableSet {y | loss X y ≤ e})
    {u : ℝ} (he : ε < u) (hs : ∀ X, 1 / 2 + γ ≤ p X {y | loss X y ≤ ε}) :
    ∃ R : Report B P W r, R.Bounded n ∧ ∀ X : Source B P,
      SucceedsAt (R.prob X.val) γ (fun a => loss X (R.output a) ≤ u) := by
  classical
  let δ := (u - ε) / 2
  obtain ⟨S,hS⟩ := source_net B P (show 0 < δ by unfold δ; linarith)
  let E (Z : Source B P) := {y | loss Z y ≤ ε + δ}
  obtain ⟨R,hr,heq⟩ := h.exact_report (S.image E) (by
    intro s ht
    obtain ⟨Z,_,rfl⟩ := mem_image.mp ht
    exact hm _ _)
  refine ⟨R,hr,fun X => ?_⟩
  obtain ⟨Z,hz,hx⟩ := hS X
  refine ⟨R.event (E Z),?_,?_⟩
  · change 1/2 + γ ≤ R.mass X (E Z)
    rw [heq X _ (mem_image_of_mem _ hz)]
    refine (hs X).trans (h.mono X (hm _ _) (hm _ _) ?_)
    intro y hy
    have hh := hl Z X y
    rw [norm_sub_rev] at hh
    exact hh.trans ((add_le_add hx (show loss X y ≤ ε from hy)).trans_eq (add_comm _ _))
  · intro a ha
    have hu : loss Z (R.output a) ≤ ε + δ := (mem_filter.mp ha).2
    have hh := hl X Z (R.output a)
    unfold δ at hu hx
    linarith

theorem arbitrary (h : Learner r n p) (hb : 2 ≤ Fintype.card B)
    (he : 0 < ε) (he' : 48 * gain * ε < 1) (hγ : 0 < γ)
    (C : Criterion (B × P)) (Y : W → Mat (B × P))
    (hl : ∀ X Z y, C.gap X (Y y) ≤ ‖X - Z‖ + C.gap Z (Y y))
    (hm : Measurable Y)
    (hs : ∀ X, 1 / 2 + γ ≤ p X {y | C.gap X.val (Y y) ≤ ε}) :
    (Fintype.card (B × P) : ℝ)^2 ≤ factor γ * n * ε^2 ∧
    (Fintype.card (B × P) : ℝ)^3 ≤ 12 * factor γ * n * Real.sqrt r * ε^2 := by
  have hi : Tendsto (fun u => u) (𝓝[>] ε) (𝓝 ε) := nhdsWithin_le_nhds
  have ha := (hi.const_mul (48 * gain)).eventually_lt_const he'
  have hu : ∀ᶠ u in 𝓝[>] ε, ε < u := eventually_mem_nhdsWithin
  have hu' := (ha.and hu).mono (fun u hy => by
    obtain ⟨R,hR,hc⟩ := events h (fun X y => C.gap X.val (Y y))
      (fun _ _ _ => hl _ _ _) (fun X _ => measurableSet_le ((C.cont _).measurable.comp hm)
        measurable_const) hy.2 hs
    exact survey R.run hb hR (he.trans hy.2) hy.1.le hγ
      (C := C) (Y := Y ∘ R.output) (fun X hx => hc ⟨X,hx⟩))
  exact ⟨ge_of_tendsto ((hi.pow 2).const_mul _) (hu'.mono fun _ hy => hy.1.le),
    ge_of_tendsto ((hi.pow 2).const_mul _) (hu'.mono fun _ hy => hy.2.le)⟩

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
