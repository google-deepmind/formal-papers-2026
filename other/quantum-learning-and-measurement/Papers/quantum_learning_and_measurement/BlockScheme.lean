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

public import Papers.quantum_learning_and_measurement.BlockSmooth
public import Papers.quantum_learning_and_measurement.BlockOperational

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A single adaptive scheme on the full parameter family

The learner fixes a finite decision tree before H is supplied. Every
complete transcript has an explicit likelihood and sample charge.
The earlier pointwise protocol is then derived at each H.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

open Lower

variable {B P : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Nonempty B] [Nonempty P] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A parameter-independent decision tree of laboratory blocks. -/
inductive Scheme (B P : Type u) [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
    [Nonempty B] [Nonempty P] (R : ℕ) :
    {Ω : Type v} → [Fintype Ω] → (Mat (Half B × P) → Ω → ℝ) → (Ω → ℕ) → Prop
  | stop : Scheme B P R (Ω := PUnit.{v+1}) (fun _ _ => 1) (fun _ => 0)
  | step {Ω I : Type v} [Fintype Ω] [Fintype I] [DecidableEq I]
      {M : Type u} [Fintype M] [DecidableEq M] (r : BlockRun Ω I B P M)
      (cap : Fintype.card I ≤ R)
      {Γ : Ω → Type v} [∀ y, Fintype (Γ y)]
      (f : ∀ y, Mat (Half B × P) → Γ y → ℝ) (g : ∀ y, Γ y → ℕ)
      (next : ∀ y, Scheme B P R (f y) (g y)) :
      Scheme B P R (Ω := Σ y, Γ y) (fun H z => r.prob H z.1 * f z.1 H z.2)
        (fun z => (r.live z.1).card + g z.1 z.2)

namespace Scheme

variable {R : ℕ} {Ω : Type v} [Fintype Ω] {p : Mat (Half B × P) → Ω → ℝ} {c : Ω → ℕ}

theorem smooth (h : Scheme B P R p c) (y : Ω) : ContDiff ℝ 1 (fun H => p H y) := by
  induction h with
  | stop => exact contDiff_const
  | step r _ f _ _ ih => exact (r.smooth y.1).mul (ih y.1 y.2)

theorem experiment (h : Scheme B P R p c) (H : Mat (Half B × P)) (ha : Admissible H)
    (q : Coordinates (Half B × P) κ) :
    ∃ e, Protocol H ha q R e c ∧ AtPoint q p H e := by
  induction h with
  | stop => exact ⟨Experiment.empty κ, .stop, ⟨rfl, fun _ _ _ => rfl⟩⟩
  | @step Ω I _ _ _ M _ _ r cap Γ _ f g next ih =>
    choose e he hpt using ih
    refine ⟨(r.experiment H ha q).thenRun e, .step r cap e g he, ?_⟩
    have hr := r.local_law H ha q
    constructor
    · funext z
      change (r.experiment H ha q).p z.1 * (e z.1).p z.2 = _
      rw [hr.base, (hpt z.1).base]
    · intro z a x
      change (r.experiment H ha q).path z.1 a x * (e z.1).path z.2 a x = _
      rw [hr.paths, (hpt z.1).paths]

theorem normalized (h : Scheme B P R p c) (H : Mat (Half B × P)) (ha : Admissible H) :
    (∀ y, 0 ≤ p H y) ∧ ∑ y, p H y = 1 := by
  obtain ⟨e, _, he⟩ := h.experiment H ha (Coordinates.canonical (Half B × P))
  rw [← he.base]
  exact ⟨e.nonneg, e.total⟩

theorem regular (h : Scheme B P R p c) (q : Coordinates (Half B × P) κ)
    {L : ℝ} (hi : ∀ H ha e, Protocol H ha q R e c → AtPoint q p H e → e.info ≤ L) :
    Regular q p L where
  smooth := h.smooth
  local_info H ha := by
    obtain ⟨e, hp, he⟩ := h.experiment H ha q
    exact ⟨e, he, hi H ha e hp he⟩

theorem sample (h : Scheme B P R p c) (q : Coordinates (Half B × P) κ)
    {N : ℕ} (hc : ∀ y, c y ≤ N) : Regular q p (12 * (N : ℝ) * Real.sqrt R) :=
  h.regular q fun _ _ _ hp _ => hp.sample_bound hc

theorem expected (h : Scheme B P R p c) (q : Coordinates (Half B × P) κ)
    {N : ℝ} (hc : ∀ H, Admissible H → ∑ y, p H y * (c y : ℝ) ≤ N) :
    Regular q p (12 * Real.sqrt R * N) := by
  apply h.regular q
  intro H ha e hp he
  apply hp.expected.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Experiment.mean, he.base]
  exact hc H ha

end Scheme
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
