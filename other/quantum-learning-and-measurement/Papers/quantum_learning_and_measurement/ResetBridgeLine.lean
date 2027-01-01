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

public import Papers.quantum_learning_and_measurement.ResetBridgeIntegral

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The pathwise square bound and regularity of the response
-/
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open Archive

variable {M : ℕ} {L : Set (List ℕ)} {b : ℕ → ℝ}

/-- `allowanceSum` is given by `infoWeight * Real.sqrt M * a + 2 * phaseWeight * B +
(2*defectWeight-2)*M*r`. -/
def allowanceSum (M : ℕ) (a B r : ℝ) :=
  infoWeight * Real.sqrt M * a + 2 * phaseWeight * B + (2*defectWeight-2)*M*r

theorem block_budget {a r : ℝ} (hl : Schedules M L) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (b : ℕ → ℝ) :
    Budget L (fun i => blockLimit a (b i) r i) ((allowanceSum M a (familyNorm L b) r)^2) M := by
  intro l h
  have he := hl.total l h
  refine ⟨?_,by rw [he]⟩
  have hi := infoWeight_pos
  have hp := phaseWeight_pos
  have ht : 0 ≤ 2*defectWeight-2 := by linarith [defectWeight_gt]
  let c := fun i : ℕ => infoWeight * a * Real.sqrt i
  let d := fun i : ℕ => 2 * phaseWeight * b i
  let e := fun i : ℕ => (2*defectWeight-2) * r * i
  have heq : (fun i => blockLimit a (b i) r i) = (fun i => (c i + d i) + e i) := by
    funext i
    unfold blockLimit c d e
    ring
  have hc : pathNorm c l = infoWeight * a * Real.sqrt M := by
    unfold c
    rw [path_scale (fun i => Real.sqrt i) l (by positivity),path_root,he]
  have hd : pathNorm d l ≤ 2 * phaseWeight * familyNorm L b := by
    unfold d
    rw [path_scale b l (by positivity)]
    exact mul_le_mul_of_nonneg_left (path_le hl h b) (by positivity)
  have hu : pathNorm e l ≤ (2*defectWeight-2) * r * M := by
    unfold e
    rw [path_scale (fun i => (i:ℝ)) l (by positivity)]
    exact mul_le_mul_of_nonneg_left ((path_lengths l).trans_eq (congrArg Nat.cast he)) (by
        positivity)
  rw [heq,← path_sq]
  apply pow_le_pow_left₀ (path_nonneg _ _) _ 2
  refine (path_triangle (fun i => c i + d i) e l).trans ?_
  unfold allowanceSum
  linarith only [path_triangle c d l,hc,hd,hu]

lemma allowance_nonnegative {a B r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ B) (hr : 0 ≤ r) (M : ℕ) :
    0 ≤ allowanceSum M a B r := blockLimit_nonneg ha hb hr M

namespace Archive
variable {n α : Type} [Fintype n] [DecidableEq n] [Fintype α] [DecidableEq α]
variable {V : Submodule ℝ (Mat n)} {P : Mat n → Mat α → ℝ}

theorem Plan.smooth (hp : Plan V L P) {f : ℝ → Mat n} {D : Mat n} {t : ℝ}
    (hf : HasDerivAt f D t) {ρ : ℝ → Mat α} {Z : Mat α} (hρ : HasDerivAt ρ Z t) :
    DifferentiableAt ℝ (fun u => P (f u) (ρ u)) t := by
  induction hp with
  | finish _ hm =>
    obtain ⟨H,K,_,_,_,h⟩ := hm
    simp only [h]
    exact ((hasDerivAt_rp hρ H).sub (hasDerivAt_rp hρ K)).differentiableAt
  | @next α ι _ _ _ _ β γ _ _ _ _ L ℓ A B P _ _ _ _ ih =>
    exact (HasDerivAt.fun_sum (fun i _ =>
      (ih i (branch_derivative (A i) (B i) hρ hf)).hasDerivAt)).differentiableAt

omit [DecidableEq n] [Fintype n] in
lemma blend_derivative [Finite n] (X Y : Mat n) (t : ℝ) : HasDerivAt (blend X Y) (Y-X) t := by
  classical
  let _ := Fintype.ofFinite n
  have h := (((hasDerivAt_const t 1).sub (hasDerivAt_id' t)).smul_const X).add
    ((hasDerivAt_id' t).smul_const Y)
  rw [zero_sub,neg_smul,one_smul,one_smul,neg_add_eq_sub] at h
  exact h

theorem Plan.along (hp : Plan V L P) (X Y : Mat n) (Z : Mat α) :
    Continuous (fun t => P (blend X Y t) Z) := by
  rw [continuous_iff_continuousAt]
  exact fun t => (hp.smooth (blend_derivative X Y t) (hasDerivAt_const t Z)).continuousAt

end Archive
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
