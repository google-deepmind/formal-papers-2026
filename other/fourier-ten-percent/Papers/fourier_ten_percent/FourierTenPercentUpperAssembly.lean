/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierTenPercentOldProbability
public import Papers.fourier_ten_percent.FourierScalarScheduledEdge
public import Papers.fourier_ten_percent.FourierTenPercentFlat
import Mathlib.Tactic.Bound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Assemble the growing-degree word event with the finite upper-tail
theorem and the common logarithmic reveal schedule. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierTenPercentUpperAssembly

open Filter Finset Matrix RandomDenseCompression FourierBinaryBranch
  FourierScalarBudgetSchedule FourierScalarScheduledEdge FourierScalarObservedFrame
  FourierScalarSparseAssembly FourierScalarFiniteEdge FourierScalarWindowProbability
  FourierRevelationRates FourierFreeModel FourierTenPercentStageLaw FourierTenPercentWordTail
  FourierTenPercentOldProbability FourierTenPercentLocalTests FourierTenPercentFlat
  FourierTenPercentUpper FourierScalarRevealGrid FourierRevealGridProbability
  FourierMatrixConcentrationHistory FourierSimultaneousTailRates
open scoped Topology Matrix Matrix.Norms.L2Operator

/-- The whole upper-bound argument after instantiating the deterministic
entry tests. The observed law, growing degree, drift, capture, paving,
and fully exposed permanent selector are identified in this theorem. -/
theorem upper_from_entries {A C lo s K g D : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hg : 0 < g) (hgK : g < K)
    (hK : 2 + max |lo| |s| ≤ K) (hlo : 1 + edge (1 / 10) < lo) (interval : lo < s)
    (coeff : ∀ t ∈ Set.Icc lo s, ∀ a, |coefficient (1 / 10) t a| ≤ C)
    (m : ℕ → ℕ)
    (degree : ∀ᶠ n in atTop, (m n : ℝ) ≤ D * Real.log (L n) ∧
      (1 - g ^ 2 / K ^ 2) ^ (m n) / g ≤ invLog 2 n)
    (entries : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (hn : Valid n),
      let q := budget n hn C hC
      let J := batchCount A n
      ∀ (j : Fin J) (t : ℝ), t ∈ Set.Icc lo s →
        ∀ τ : ZMod n → Fin (J+1) × Bool,
          StageWordGood (stageMass q.hTheta q.hTheta' j.val false) (fourierMatrix n)
            τ j.val (m n) ((n:ℝ)^(-(1:ℝ)/4)) →
          EntryTests q (fourierMatrix n) τ j.val (1/10) t K g (invLog 2 n) (m n)) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      prob (tenthLaw n) (fun σ => s-1 < principalNorm (fourierMatrix n) (selected σ)) ≤
        (n:ℝ)^(-A) := by
  have kcap : ∀ᶠ n : ℕ in atTop, ((2*m n:ℕ):ℝ) ≤ (2*D)*Real.log (Real.log n) := by
    filter_upwards [degree] with n h
    push_cast
    simpa only [L,mul_assoc] using mul_le_mul_of_nonneg_left h.1 (by norm_num : (0:ℝ)≤2)
  obtain ⟨r,rate⟩ := fourier_simultaneous_rate (fun n => 2*m n) (A+2) (2*D) (by positivity) kcap
  have upper := scheduled_upper (C₀:=1) hA zero_le_one hC hD hg hgK hK hlo interval coeff m degree
  filter_upwards [upper,rate,entries,valid_eventually] with n hu hr he hv
  intro hn0
  apply hu hv
  intro j t ht
  let q := budget n hv C hC
  have entry_nonneg : 0 ≤ q.entry := by change 0 ≤ invLog 20 n; unfold invLog; positivity
  have goal := old_bad_le_words q (fourierMatrix n) j.val (m n) ((n:ℝ)^(-(1:ℝ)/4))
    (1/10) t K g (invLog 2 n)
    (fun τ words => localTests_of_entries q _ τ _ _ _ _ _ _ _ entry_nonneg (he hv j t ht τ words))
  have inst : ZMod.decidableEq n = (fun i j : ZMod n => Classical.propDecidable (i=j)) :=
    Subsingleton.elim _ _
  rw [inst]
  refine goal.trans ?_
  let : DecidableEq (ZMod n) := fun i j => Classical.propDecidable (i = j)
  obtain ⟨unit,flat⟩ := stage_fourier_data n inferInstance inferInstance
  have bound := old_tail (fourierMatrix n) unit flat q.hTheta q.hTheta' j.isLt.le
      (2*m n) r (η := (n:ℝ)^(-(1:ℝ)/4))
    (Real.rpow_pos_of_pos (show (0:ℝ) < (n:ℝ) by exact_mod_cast (NeZero.pos n)) _)
  rw [ZMod.card] at bound
  exact bound.trans (by norm_num at hr ⊢; exact hr)

end FourierTenPercentUpperAssembly

end

end Papers.fourier_ten_percent
