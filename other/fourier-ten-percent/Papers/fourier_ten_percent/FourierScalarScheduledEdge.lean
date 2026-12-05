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

public import Papers.fourier_ten_percent.FourierScalarFiniteEdge
public import Papers.fourier_ten_percent.FourierScalarCalibrationScale
public import Papers.fourier_ten_percent.FourierScalarBudgetSchedule
public import Papers.fourier_ten_percent.FourierScalarGridScale
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The logarithmic finite upper bound, uniform in all clock stages and
specialized to the actual Fourier matrix at density one tenth. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarScheduledEdge
open Matrix Filter RandomDenseCompression RandomColorVariance FourierScalarObservedFrame
  FourierScalarFiniteEdge FourierScalarSparseAssembly FourierScalarCalibrationScale
  FourierScalarBudgetSchedule FourierScalarGridScale FourierRevelationRates FourierBinaryBranch
  FourierScalarRevealGrid FourierScalarWindowProbability FourierRevealGridProbability
  FourierMatrixConcentrationHistory FourierTenPercentUpper
open scoped Matrix Matrix.Norms.L2Operator

/-- At the chosen degree, uniform polynomial tails for the three finite old
observations imply the desired tail for the permanent Bernoulli Fourier restriction. -/
theorem scheduled_upper {A C₀ C lo s K g D : ℝ} (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hg : 0 < g) (hgK : g < K)
    (hK : 2 + max |lo| |s| ≤ K)
    (hlo : 1 + edge (1 / 10) < lo) (interval : lo < s)
    (coeff : ∀ t ∈ Set.Icc lo s, ∀ a, |coefficient (1 / 10) t a| ≤ C)
    (m : ℕ → ℕ) (degree : ∀ᶠ n in atTop, (m n : ℝ) ≤ D * Real.log (L n) ∧
      (1 - g ^ 2 / K ^ 2) ^ (m n) / g ≤ invLog 2 n) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (hn : Valid n),
      let q := budget n hn C hC
      let J := batchCount A n
      (∀ (j : Fin J) t, t ∈ Set.Icc lo s →
        prob (imageLaw (clockLaw (tenthLaw n) q.hTheta q.hTheta' J) (fun _ => record j.val))
          (fun r => ¬LocalTests q (fourierMatrix n) r (1 / 10) t K g (invLog 2 n) (m n) (m n)) ≤
          C₀ * (n : ℝ) ^ (-(A + 2))) →
      prob (tenthLaw n)
          (fun σ => s - 1 < principalNorm (fourierMatrix n) (selected σ)) ≤ (n : ℝ) ^ (-A) := by
  have gpos : 0<K := hg.trans hgK
  filter_upwards [degree,degree_operator gpos hD,schur_schedule hC hg hgK.le,
    compact_grid hA (displacement_pos C).le interval hg,
        total_rate A C C₀ hA hC hC₀] with n mcap oc sch gridcap rate
  intro hn0 hn
  dsimp only
  intro old
  let q := budget n hn C hC
  let b := displacement C * invLog 18 n
  let J := batchCount A n
  let t (j : Fin J) := grid s b J (j.val+1)
  have qt (j : Fin J) : t j∈Set.Icc lo s := gridcap.2.2.2 j
  have oldK (j : Fin J) : 2+|t j|≤K := by
    have h := qt j
    have absC : |t j|≤max |lo| |s| := (abs_le.mpr ⟨by
      have f := neg_abs_le lo
      linarith [h.1,le_max_left |lo| |s|],by
      linarith [h.2, le_abs_self s,le_max_right |lo| |s|]⟩)
    linarith
  have op := oc (m n) mcap.1
  have numeric := sch q (m n) rfl rfl rfl rfl rfl rfl mcap.2 op
  have bound := finite_upper q (ρ:=1/10) (s:=s) (b:=b) (K:=K) (g:=g) (d:=invLog 2 n)
    (m n) (m n) (fourierMatrix_unitary n) (by norm_num) (by norm_num) gridcap.1
    (hlo.trans gridcap.2.2.1) hg hgK gridcap.2.1 q.hPave.le rfl
    (by change 0 ≤ invLog 20 n; unfold invLog; positivity) oldK
    (fun j => coeff _ (qt j)) op numeric.1 numeric.2 (fun _ => C₀*(n:ℝ)^(-(A+2)))
    (fun j => old j _ (qt j))
  rw [ZMod.card] at bound
  exact bound.trans (rate hn _ fun _ => le_rfl)

end FourierScalarScheduledEdge

end

end Papers.fourier_ten_percent
