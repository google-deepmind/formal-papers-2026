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

public import Papers.quantum_learning_and_measurement.BlockDiscretize
public import Papers.quantum_learning_and_measurement.BlockNormBounds
public import Mathlib.Analysis.Matrix.MeasurableSpace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From finite event replacement to general reported values

For every strictly larger error threshold match the probabilities of
success events at a finite net of actual devices. Selecting the nearest
net point in the analysis costs the radius twice, once to enlarge the
event and once to interpret it at the true device. There is no loss in
the success probability.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v w

open MeasureTheory
namespace Last

open Lower

variable {B P : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Nonempty B] [Nonempty P]
  {r k n : ℕ} {Ω : Type v} [MeasurableSpace Ω]
  {p : Source B P → Set Ω → ℝ}

theorem source_bound (X : Source B P) :
    ‖X.val‖ ≤ (Fintype.card (B × P) : ℝ) := by
  have hp : 0 ≤ normalized X.val :=
    ((Matrix.nonneg_iff_posSemidef.mp X.property.1).smul (invCard_nonneg _)).nonneg
  have ht : Matrix.trace (normalized X.val) = 1 := by
    rw [← bell_output, channel_tp X.val X.property, bell_trace]
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mpr
    (trace_le_one hp (by rw [ht, Complex.one_re]))
  rw [normalized, norm_smul, invCard, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity), mul_one] at hn
  exact hn

theorem source_net (B P : Type u) [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
    [Nonempty B] [Nonempty P] {δ : ℝ} (hd : 0 < δ) :
    ∃ S : Finset (Source B P), ∀ X : Source B P, ∃ Z ∈ S, ‖X.val - Z.val‖ ≤ δ := by
  classical
  let t := Set.range fun X : Source B P => X.val
  have hb : TotallyBounded t := by
    refine (isCompact_closedBall (0 : Mat (B × P))
      (Fintype.card (B × P) : ℝ)).totallyBounded.subset ?_
    rintro _ ⟨X, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact source_bound X
  obtain ⟨s, hs, hf, h⟩ := Metric.finite_approx_of_totallyBounded hb _ hd
  let lift : s → Source B P := fun z => (hs z.property).choose
  have : Fintype s := hf.fintype
  refine ⟨univ.image lift, fun X => ?_⟩
  obtain ⟨z, hz, hx⟩ := Set.mem_iUnion₂.mp (h ⟨X, rfl⟩)
  refine ⟨lift ⟨z, hz⟩, mem_image_of_mem _ (mem_univ _), ?_⟩
  have he : (lift ⟨z, hz⟩).val = z := (hs hz).choose_spec
  rw [he, ← dist_eq_norm]
  exact (Metric.mem_ball.mp hx).le

theorem Learner.approximate (h : Learner r n p) (loss : Source B P → Ω → ℝ)
    (hl : ∀ X Z y, loss X y ≤ ‖X.val - Z.val‖ + loss Z y)
    (hm : ∀ X e, MeasurableSet {y | loss X y ≤ e})
    {ε e : ℝ} (he : ε < e) (hs : ∀ X, 1 / 2 ≤ p X {y | loss X y ≤ ε}) :
    ∃ R : Report B P Ω r, R.Bounded n ∧ ∀ X : Source B P,
      Succeeds (R.prob X.val) (fun a => loss X (R.output a) ≤ e) := by
  classical
  let δ := (e - ε) / 2
  obtain ⟨S, hS⟩ := source_net B P (show 0 < δ by dsimp [δ]; linarith)
  let E := fun Z => {y | loss Z y ≤ ε + δ}
  obtain ⟨R, hr, heq⟩ := h.exact_report (S.image E) (by
    intro s ht
    obtain ⟨Z, _, rfl⟩ := mem_image.mp ht
    exact hm _ _)
  refine ⟨R, hr, fun X => ?_⟩
  obtain ⟨Z, hz, hx⟩ := hS X
  refine ⟨R.event (E Z), ?_, ?_⟩
  · change 1 / 2 ≤ R.mass X (E Z)
    rw [heq X _ (mem_image_of_mem _ hz)]
    refine (hs X).trans (h.mono X (hm _ _) (hm _ _) ?_)
    intro y hy
    have hh := hl Z X y
    rw [norm_sub_rev] at hh
    exact hh.trans ((add_le_add hx (show loss X y ≤ ε from hy)).trans_eq (add_comm _ _))
  · intro a ha
    have hu : loss Z (R.output a) ≤ ε + δ := (mem_filter.mp ha).2
    have hh := hl X Z (R.output a)
    dsimp [δ] at hu hx
    linarith

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
