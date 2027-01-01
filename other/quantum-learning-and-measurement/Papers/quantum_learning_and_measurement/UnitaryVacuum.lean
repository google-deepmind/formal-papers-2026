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

public import Papers.quantum_learning_and_measurement.UnitaryIndicator

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Coherent suffixes and their survival under repeated unitary calls
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {p r h m : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
    {q : Fin h → ℝ} {R : Matrix (Fin r) (Fin h) ℝ} {G : Matrix (Fin h) (Fin p) ℝ}

/-- `survived` in coherent suffixes and their survival under repeated unitary calls. -/
def survived (K : MatrixPath r p) : ℕ → (Fin p → ℝ) → Direction r → ℂ
  | 0, _ => fun i => (basis none i : ℂ)
  | j+1, θ => K θ *ᵥ survived K j θ

/-- `survival` is given by `rawMass (survived K j θ)`. -/
def survival (K : MatrixPath r p) (θ : Fin p → ℝ) (j : ℕ) := rawMass (survived K j θ)

theorem Adapted.vacuum (hk : Adapted K D) (j : ℕ) :
    RealResponse D (survived K j) (basis none) (fun i => (j:ℝ) • basis (some i)) := by
  induction j with
  | zero =>
    refine ⟨fun _ => rfl,fun i a => ?_⟩
    exact ⟨0,hasDerivAt_const _ _,by simp⟩
  | succ j ih =>
    have hh : RealResponse D (survived K j) ((1:ℝ) • basis none)
        (fun i => (j:ℝ) • basis (some i)) := by rw [one_smul]; exact ih
    have h := hh.signal hk
    simp only [one_smul] at h
    simp only [survived,Nat.cast_succ,add_smul,one_smul,add_comm ((j:ℝ) • _)]
    exact h

theorem survival_init (K : MatrixPath r p) (θ : Fin p → ℝ) : survival K θ 0 = 1 := by
  unfold survival
  change ‖liftKet (basis (none : Direction r))‖^2 = _
  rw [norm_liftKet_basis,one_pow]

theorem Adapted.survival_decreases (hk : Adapted K D) (θ : Fin p → ℝ) (j : ℕ) :
    survival K θ (j+1) ≤ survival K θ j := hk.short θ _

theorem Adapted.survival_nominal (hk : Adapted K D) (j : ℕ) : survival K 0 j = 1 := by
  have he : survived K j 0 = survived K 0 0 := funext (hk.vacuum j).nominal
  rw [survival,he]
  exact survival_init _ _

theorem Adapted.survival_diff (hk : Adapted K D) (i : Fin p) (j : ℕ) :
    HasDerivAt (fun t : ℝ => survival K (Pi.single i t) j) 0 0 := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => (hk.vacuum j).outcome i a)
  simp only [survival,rawMass,EuclideanSpace.norm_sq_eq]
  convert hd using 1
  symm
  refine Finset.sum_eq_zero fun a _ => ?_
  cases a <;> simp [basis]

/-- `reading` is given by `‖realAction M (survived K j) θ w‖ ^ 2`. -/
def reading (K : MatrixPath r p) (M : Matrix (Fin h) (Direction r) ℝ)
    (j : ℕ) (θ : Fin p → ℝ) (w : Fin h) :=
  ‖realAction M (survived K j) θ w‖ ^ 2

theorem read_sum {M : Matrix (Fin h) (Direction r) ℝ} (hm : Mᵀ * M = 1)
    (j : ℕ) (θ : Fin p → ℝ) : ∑ w, reading K M j θ w = survival K θ j := by
  have h : rawMass (realAction M (survived K j) θ) = rawMass (survived K j θ) :=
    congrArg (fun a : ℝ => a^2) ((liftIso M hm).norm_map (WithLp.toLp 2 (survived K j θ)))
  rw [survival,← h,rawMass,EuclideanSpace.norm_sq_eq]
  rfl

theorem at_basis {α β : Type} [Fintype α] [DecidableEq α] (M : Matrix β α ℝ)
    (a : α) (b : β) : (M *ᵥ basis a) b = M b a := by
  simp [mulVec,dotProduct,basis]

theorem Adapted.read_nominal (hk : Adapted K D) (hn : ∀ w, 0 ≤ q w)
    (j : ℕ) (w : Fin h) : reading K (outcomeRows q R) j 0 w = q w := by
  rw [reading,((hk.vacuum j).fixed _).nominal,at_basis]
  simp [outcomeRows,Complex.norm_real,Real.norm_eq_abs,Real.sq_sqrt (hn w)]

theorem Adapted.read_diff (hk : Adapted K D) (hn : ∀ w, 0 ≤ q w)
    (R : Matrix (Fin r) (Fin h) ℝ) (j : ℕ) (w : Fin h) (i : Fin p) :
    HasDerivAt (fun t : ℝ => reading K (outcomeRows q R) j (Pi.single i t) w)
      ((indicatorCov q * Rᵀ * (((2:ℝ)*j) • D)) w i) 0 := by
  have hd := ((hk.vacuum j).fixed (outcomeRows q R)).outcome i w
  unfold reading
  convert hd using 1
  rw [Matrix.mul_apply]
  simp only [centered_adjoint,Matrix.smul_apply,smul_eq_mul,mulVec_smul,Pi.smul_apply,
    at_basis,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [outcomeRows,Matrix.of_apply]
  linear_combination -2 * (j:ℝ) * shift q R a w * D a i * Real.sq_sqrt (hn w)

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
