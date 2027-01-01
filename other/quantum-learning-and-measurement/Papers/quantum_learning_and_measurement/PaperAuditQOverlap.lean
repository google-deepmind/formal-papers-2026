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

public import Papers.quantum_learning_and_measurement.StopBridgeBernoulli

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact Bernoulli overlaps in the arc bound

The two error constraints are inequalities under different hypotheses.
The two extremal pairs of laws below attain the stated overlap bounds.
-/

open Real
noncomputable section
namespace Phase.Certification.Integrated

/-- `decisionOverlaps` is given by `{t | ∃ P Q : Bool → ℝ, (∀ y, 0 ≤ P y) ∧ (∀ y, 0 ≤ Q y) ∧ (∑ y,
P y = 1) ∧ (∑ y, Q y = 1) ∧ P false ≤ α ∧ Q true ≤ β ∧ t = affinity P Q}`. -/
def decisionOverlaps (α β : ℝ) : Set ℝ :=
  {t | ∃ P Q : Bool → ℝ, (∀ y, 0 ≤ P y) ∧ (∀ y, 0 ≤ Q y) ∧
    (∑ y, P y = 1) ∧ (∑ y, Q y = 1) ∧ P false ≤ α ∧ Q true ≤ β ∧
    t = affinity P Q}

variable {η : ℝ}

theorem perfect_overlap (he : 0 ≤ η) (hu : η ≤ 1) :
    IsGreatest (decisionOverlaps 0 η) (√η) := by
  constructor
  · refine ⟨(fun b => if b then 1 else 0), (fun b => if b then η else 1-η),
      ?_,?_,?_,?_,le_rfl,le_rfl,?_⟩
    · intro y
      cases y <;> norm_num
    · intro y
      cases y <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> linarith
    · simp
    · simp
    · simp [affinity]
  · rintro _ ⟨P,Q,hp,_,ht,_,hf,hq,rfl⟩
    rw [Fintype.sum_bool] at ht
    have hz := le_antisymm hf (hp false)
    exact bernoulli_perfect (by linarith only [ht,hz]) hz hq

theorem two_sided_overlap (he : 0 < η) (hu : η ≤ 1 / 2) :
    IsGreatest (decisionOverlaps η η) (radius η) := by
  constructor
  · refine ⟨(fun b => if b then 1-η else η), (fun b => if b then η else 1-η),
      ?_,?_,?_,?_,le_rfl,le_rfl,?_⟩
    · intro y
      cases y <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> linarith
    · intro y
      cases y <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> linarith
    · simp
    · simp
    · simp only [affinity,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,radius]
      ring
  · rintro _ ⟨P,Q,hp,hq,ht,ht',hi,hj,rfl⟩
    exact bernoulli_two he hu hp hq ht ht' hi hj

open Matrix UnitaryMemory
open scoped Matrix Matrix.Norms.L2Operator

/-- The sharp overlap for the specified error convention enters both
the single-coordinate and cyclic-neighbor lower bounds. -/
theorem confidence.sharp_arc {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
    {B : Bool → Mat (Slots n D)} {ε : ℝ}
    (hc : confidence B ε η) (ht : JointTester B)
    (hd : 2 ≤ Fintype.card D) (he : 0 < ε) (he' : ε ≤ 1)
    (hη : 0 < η) (hu : η ≤ 1 / 2) (perfect : Bool)
    (hn : if perfect then law B 1 true = 1 else law B 1 false ≤ η) :
    let ρ := if perfect then √η else radius η
    IsGreatest (decisionOverlaps (if perfect then 0 else η) η) ρ ∧
    (Fintype.card D:ℝ) * √(1-ε^2) / (π*ε) * log (1/ρ) ≤ n ∧
    (3 ≤ Fintype.card D → (Fintype.card D:ℝ) / (3*π) * log (1/ρ) ≤ n) := by
  have aux (ρ : ℝ) (hr : 0 < ρ) (h : covered B ε ρ) :=
    And.intro (h.arc ht hd he he' hr) (fun hd' => h.cyclic ht hd' he' hr)
  cases perfect
  · exact ⟨two_sided_overlap hη hu,
      aux _ (by unfold radius; have : 0 < 1-η := by linarith
                positivity) (hc.two ht hη hu hn)⟩
  · exact ⟨perfect_overlap hη.le (by linarith),aux (√η) (Real.sqrt_pos.mpr hη) (hc.perfect ht hn)⟩

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
