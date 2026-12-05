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

public import Papers.fourier_ten_percent.FourierFreeModelCosts
public import Papers.fourier_ten_percent.FourierDilutedDegree
public import Papers.fourier_ten_percent.FourierDilutedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single free window, cutoff scale, and degree schedule works across all
finite dimensions, clock lengths, target shifts, and exposure fractions. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierFreeModel
open Matrix Filter FourierBinaryBranch FourierRevelationRates FourierScalarRevealPencil
open RandomColorSpectralWindow
open scoped Topology

universe u

open Classical in
/-- Uniform entrywise error bounds for the cutoff and inverse tests at one reveal stage. -/
@[expose] def StageEntryAccuracy {I : Type u} [Fintype I] {N : ℕ} (U : Matrix I I ℂ)
    (τ : I → Fin (N + 1) × Bool) (stage : ℕ) (ρ x K a : ℝ) (m : ℕ) (δ : ℝ) : Prop :=
  ∀ s t i j,
    let H := pencil_hermitian U τ (upperEffective ρ) stage x
    let L := entryObservation (stageBases U) s t i j
    let v := V ρ (parameter ρ x) - dilutedValues ρ (parameter ρ x) (stageAtom stage (τ i))
    ‖L ((spectral H (cutoff K a))^m)‖ ≤ δ ∧
    ‖L (spectral H (fun y => inverseTest K y m)) -
      ((if s=t ∧ i=j then v⁻¹ else 0 : ℝ):ℂ)‖ ≤ δ

private theorem absorb_double {e n : ℕ} (hn : 2 ≤ L n) :
    invLog (e + 1) n + invLog (e + 1) n ≤ invLog e n := by
  have hp : 0 < L n ^ e := pow_pos (by linarith) _
  have hpos : 0 < L n := by linarith
  unfold invLog
  rw [pow_succ]
  rw [← add_div,div_le_div_iff₀ (mul_pos hp hpos) hp]
  nlinarith [mul_le_mul_of_nonneg_left hn hp.le]

open Classical in
/-- All matrix dimensions and clock lengths are quantified after the common
degree schedule has been chosen. -/
theorem uniform_stage_accuracy (ρ lo hi : ℝ) (hρ : 0 < ρ) (half : ρ < 1 / 2)
    (hlo : 1 + edge ρ < lo) (e : ℕ) :
    ∃ g K D : ℝ, 0 < g ∧ g ≤ K ∧ 2 + max |lo| |hi| ≤ K ∧ 0 < D ∧ ∃ m : ℕ → ℕ,
      ∀ᶠ n in atTop, 0 < m n ∧ (m n : ℝ) ≤ D * Real.log (L n) ∧
        (1 - (g / 2) ^ 2 / K ^ 2) ^ (m n) / (g / 2) ≤ invLog e n ∧
        ∀ (I : Type u) [Fintype I] (N : ℕ) (U : Matrix I I ℂ) (_ : U ∈ unitary (Matrix I I ℂ))
          (τ : I → Fin (N + 1) × Bool) (stage : ℕ) (x : ℝ) (_ : x ∈ Set.Icc lo hi)
          (α : ℝ) (ha : 0 ≤ α) (ha' : α ≤ 1),
          let p := dilutedMass ρ α hρ.le (by linarith) ha ha'
          (∀ i, 0 < p.val (stageAtom stage (τ i))) →
          StageWordGood p U τ stage (m n) ((n : ℝ) ^ (-(1 : ℝ) / 4)) →
          StageEntryAccuracy U τ stage ρ x K (g / 2) (m n) (invLog e n) := by
  obtain ⟨g,K,D,hg,hgK,hK,hD,m,sched⟩ := calibrated_grid_tests ρ lo hi hρ half hlo (e+1)
  obtain ⟨B,C,hB,hC,caps⟩ := uniform_test_costs ρ lo hi K (g/2) hρ half hlo
  have growth : ∀ᶠ n in atTop, (m n:ℝ)≤D*Real.log (L n) :=
    sched.mono fun _ hs => hs.2.1
  refine ⟨g,K,D,hg,hgK,hK,hD,m,?_⟩
  filter_upwards [sched,exp_cost_power_to_invLog hB hC hD.le m growth (e+1),
      log_grows.eventually_ge_atTop 2]
    with n hs hcost hL
  obtain ⟨hm,hml,_,hinv,tests⟩ := hs
  let δ := invLog (e+1) n
  let η := (n:ℝ)^(-(1:ℝ)/4)
  have hδ : 0≤δ := by dsimp [δ,invLog]; positivity
  have hη : 0≤η := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hδδ := absorb_double (e:=e) hL
  refine ⟨hm,hml,hinv.trans (le_trans (le_add_of_nonneg_right hδ) hδδ),?_⟩
  dsimp only
  intro I inst N U hU τ stage x hx α ha ha' pos good s t i j
  let k := stageAtom stage (τ i)
  obtain ⟨c,iv⟩ := stage_spectral_comparison ρ x α hρ half ha ha' U hU τ stage s t i j
    K (g/2) (m n) hη (pos i) good
  obtain ⟨fc,fi⟩ := tests x hx α ha ha' s k (pos i)
  obtain ⟨cBound,iBound⟩ := caps x hx (m n)
  have cc := c.trans ((mul_le_mul_of_nonneg_right cBound hη).trans hcost)
  have ic := iv.trans ((mul_le_mul_of_nonneg_right iBound hη).trans hcost)
  dsimp only at *
  by_cases he : s=t ∧ i=j
  · simp only [freeObservation,ite_eq_left he,LinearMap.restrictScalars_apply,
        ContinuousLinearMap.coe_coe] at cc ic
    simp only [ite_eq_left he]
    have tri (y z : ℂ) : ‖y‖≤‖y-z‖+‖z‖ := by simpa using norm_sub_le_norm_sub_add_norm_sub y z 0
    exact ⟨(tri _ _).trans ((add_le_add cc fc).trans hδδ),
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add ic fi).trans hδδ)⟩
  · have de : δ ≤ invLog e n := (le_add_of_nonneg_right hδ).trans hδδ
    simpa [freeObservation,he] using And.intro (cc.trans de) (ic.trans de)

end FourierFreeModel

end

end Papers.fourier_ten_percent
