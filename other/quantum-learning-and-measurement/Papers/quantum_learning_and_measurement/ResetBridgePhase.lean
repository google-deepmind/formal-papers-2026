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

public import Papers.quantum_learning_and_measurement.ResetBridgeFisher
public import Papers.quantum_learning_and_measurement.PhaseAngles
public import Papers.quantum_learning_and_measurement.PhaseInterpolation

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Loss-constrained phase values at a reset

Use the exact feasible set, its directed linear programs, and a common
dilution toward an idle tester.  The comparison of the two loss budgets
does not require invertibility at the midpoint.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {F X D Y Z C R E : Mat n}
variable {M : ℕ} {Ω : Type} [Fintype Ω] {H : Ω → Mat (Fin M → n)}

variable {t : ℝ}

/-- `phaseSet` is given by `{Z | cross V Z ∧ scaledLoss M C Z ≤ 7/25}`. -/
def phaseSet (V : Submodule ℝ (Mat n)) (C : Mat n) (M : ℕ) : Set (Mat n) :=
  {Z | cross V Z ∧ scaledLoss M C Z ≤ 7/25}

/-- `signal` is given by `M * ‖(D*Z).trace‖`. -/
def signal (D : Mat n) (M : ℕ) (Z : Mat n) : ℝ := M * ‖(D*Z).trace‖

/-- `blockValue` is given by `sSup (signal D M '' phaseSet V C M)`. -/
def blockValue (V : Submodule ℝ (Mat n)) (C D : Mat n) (M : ℕ) : ℝ :=
  sSup (signal D M '' phaseSet V C M)

theorem phase_compact (V : Submodule ℝ (Mat n)) (C : Mat n) (M : ℕ) :
    IsCompact (phaseSet V C M) :=
  (cross_compact V).inter_right (isClosed_le (continuous_scaledLoss M C) continuous_const)

theorem phase_nonempty (hv : traceless V) (hc : proc V C) (M : ℕ) :
    (phaseSet V C M).Nonempty := by
  refine ⟨_, (uniform_tester hv).cross_self, ?_⟩
  rw [scaledLoss, (uniform_tester hv).rp_eq hc]
  norm_num

theorem block_greatest (hv : traceless V) (hc : proc V C) (D : Mat n) (M : ℕ) :
    IsGreatest (signal D M '' phaseSet V C M) (blockValue V C D M) := by
  have h : Continuous (signal D M) :=
    continuous_const.mul (continuous_trace_mul D).norm
  obtain ⟨Z,hz,hm⟩ := (phase_compact V C M).exists_isMaxOn
    (phase_nonempty hv hc M) h.continuousOn
  have hg : IsGreatest (signal D M '' phaseSet V C M) (signal D M Z) := by
    refine ⟨⟨Z,hz,rfl⟩,?_⟩
    rintro _ ⟨W,hw,rfl⟩
    exact isMaxOn_iff.mp hm W hw
  rwa [blockValue, hg.csSup_eq]

omit [Nonempty n] [DecidableEq n] in
lemma signal_nonneg (D : Mat n) (M : ℕ) (Z : Mat n) : 0 ≤ signal D M Z :=
  mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)

lemma block_nonneg (hv : traceless V) (hc : proc V C) (D : Mat n) (M : ℕ) :
    0 ≤ blockValue V C D M := by
  obtain ⟨Z,_,he⟩ := (block_greatest hv hc D M).1
  exact (signal_nonneg D M Z).trans_eq he

/-- Thirty-two linear programs, all with the same loss constraint. -/
def phaseGrid (V : Submodule ℝ (Mat n)) (C D : Mat n) (M : ℕ)
    (W : Fin 32 → Mat n) : Prop :=
  ∀ j, W j ∈ phaseSet V C M ∧
    ∀ Z ∈ phaseSet V C M, (root32 j * (D*Z).trace).re ≤ (root32 j * (D*W j).trace).re

theorem grid_exists (hv : traceless V) (hc : proc V C) (D : Mat n) (M : ℕ) :
    ∃ W, phaseGrid V C D M W := by
  have h (j : Fin 32) : Continuous (fun Z => (root32 j * (D*Z).trace).re) :=
    Complex.continuous_re.comp (continuous_const.mul (continuous_trace_mul D))
  choose W hw using fun j => (phase_compact V C M).exists_isMaxOn
    (phase_nonempty hv hc M) (h j).continuousOn
  exact ⟨W,fun j => ⟨(hw j).1,isMaxOn_iff.mp (hw j).2⟩⟩

theorem grid_optimal {W : Fin 32 → Mat n} (hv : traceless V) (hc : proc V C)
    (hg : phaseGrid V C D M W) :
    ∃ j, W j ∈ phaseSet V C M ∧ (∀ i, signal D M (W i) ≤ signal D M (W j)) ∧
      63/64 * blockValue V C D M ≤ signal D M (W j) ∧
      signal D M (W j) ≤ blockValue V C D M := by
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image
    (fun i => signal D M (W i)) Finset.univ_nonempty
  have hb := block_greatest hv hc D M
  refine ⟨j,(hg j).1,fun i => hj i (Finset.mem_univ i),?_,hb.2 ⟨_,(hg j).1,rfl⟩⟩
  obtain ⟨Z,hz,hmax⟩ := hb.1
  obtain ⟨i,hi⟩ := phase_rounding (D*Z).trace
  refine le_trans ?_ (hj i (Finset.mem_univ i))
  rw [← hmax,signal,signal,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right cos_grid.le (norm_nonneg _)).trans
    (hi.trans (((hg i).2 Z hz).trans ((Complex.re_le_norm _).trans_eq ?_)))
  rw [norm_mul,norm_root32,one_mul]

omit [Nonempty n] in
lemma dilute_loss (hf : tester V F) (hc : proc V C) (Z : Mat n) (M : ℕ) (t : ℝ) :
    scaledLoss M C (t • Z + (1-t) • F) = t * scaledLoss M C Z := by
  rw [scaledLoss,scaledLoss,rp_add,rp_smul,rp_smul,hf.rp_eq hc]
  ring

omit [Nonempty n] [DecidableEq n] in
lemma dilute_signal (hz : (D * F).trace = 0) (ht : 0 ≤ t) (Z : Mat n) (M : ℕ) :
    signal D M (t • Z + (1-t) • F) = t * signal D M Z := by
  rw [signal,signal,mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul,
    hz,smul_zero,add_zero,norm_smul,Real.norm_of_nonneg ht,mul_left_comm]

theorem phase_dilution (hv : traceless V) (hc : proc V C)
    (hd : ∀ F, tester V F → (D * F).trace = 0)
    (hz : cross V Z) (M : ℕ) :
    signal D M Z ≤ blockValue V C D M * max 1 (scaledLoss M C Z/(7/25)) := by
  let u := max 1 (scaledLoss M C Z/(7/25))
  have hu : 1 ≤ u := le_max_left _ _
  have hp : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hf := uniform_tester hv
  have hw := hz.mix hf.cross_self (inv_nonneg.mpr hp.le)
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hu)) (by ring)
  have hl : u⁻¹ * scaledLoss M C Z ≤ 7/25 := by
    rw [inv_mul_le_iff₀ hp]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 7/25)).mp (le_max_right 1 _)
  have hs := (block_greatest hv hc D M).2
    ⟨_, ⟨hw,(dilute_loss hf hc Z M _).trans_le hl⟩,rfl⟩
  rw [dilute_signal (hd _ hf) (inv_nonneg.mpr hp.le),inv_mul_le_iff₀ hp,mul_comm u] at hs
  exact hs

theorem phase_mixture (hv : traceless V) (hc : proc V C) (hx : proc V X)
    (hd : ∀ F, tester V F → (D * F).trace = 0)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (M : ℕ) :
    blockValue V (blend X C t) (t • D) M ≤ blockValue V C D M := by
  obtain ⟨Z,⟨hz,hl⟩,he⟩ := (block_greatest hv (hx.blend hc ht ht') (t • D) M).1
  have hf := uniform_tester hv
  have hw := hz.mix hf.cross_self ht (sub_nonneg.mpr ht') (by ring)
  have h : t * scaledLoss M C Z ≤ scaledLoss M (blend X C t) Z := by
    rw [scaledLoss,scaledLoss,blend_loss,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr ht') (hz.loss_nonneg hx))) (Nat.cast_nonneg _)
  have hs := (block_greatest hv hc D M).2
    ⟨_,⟨hw,(dilute_loss hf hc Z M _).trans_le (h.trans hl)⟩,rfl⟩
  rw [dilute_signal (hd _ hf) ht] at hs
  rw [← he,signal,Matrix.smul_mul,trace_smul,norm_smul,Real.norm_of_nonneg ht,mul_left_comm]
  exact hs

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
