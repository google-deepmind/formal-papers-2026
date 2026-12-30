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

public import Papers.quantum_learning_and_measurement.CombFactorEnergy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounded analytic amplitudes without regularity at infinity

The contour argument for the converse needs no limit of the amplitude
at z = 1. We shrink the argument radially, integrate on each smaller
circle, and then use an integrable dominating function independent of
the radius.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix MeasureTheory Metric Filter
open scoped Topology Matrix

/-- Bounded on the disk and continuous away from the point at infinity. -/
structure BoundedEntry (f : ℂ → ℂ) : Prop where
  /-- `BoundedEntry.cont` has type `ContinuousOn f (disk \ {1})`. -/
  cont : ContinuousOn f (disk \ {1})
  /-- `BoundedEntry.bound` has type `∃ C : ℝ, ∀ z ∈ disk, ‖f z‖ ≤ C`. -/
  bound : ∃ C : ℝ, ∀ z ∈ disk, ‖f z‖ ≤ C

/-- Analyticity is required only in the open disk. -/
structure TransferEntry (f : ℂ → ℂ) : Prop extends BoundedEntry f where
  /-- `TransferEntry.hol` has type `AnalyticOnNhd ℂ f (ball 0 1)`. -/
  hol : AnalyticOnNhd ℂ f (ball 0 1)

variable {f g : ℂ → ℂ} {κ : ℝ}

theorem BoundedEntry.of_analytic (hf : AnalyticOnNhd ℂ f disk) : BoundedEntry f :=
  ⟨hf.continuousOn.mono Set.sdiff_subset,
    (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn⟩

theorem BoundedEntry.mul (hf : BoundedEntry f) (hg : BoundedEntry g) :
    BoundedEntry (fun z => f z * g z) := by
  obtain ⟨C, hc⟩ := hf.bound
  obtain ⟨D, hd⟩ := hg.bound
  refine ⟨hf.cont.mul hg.cont, C * D, fun z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hc _ hz) (hd _ hz) (norm_nonneg _) ((norm_nonneg _).trans (hc _ hz))

theorem BoundedEntry.add (hf : BoundedEntry f) (hg : BoundedEntry g) :
    BoundedEntry (fun z => f z + g z) := by
  obtain ⟨C, hc⟩ := hf.bound
  obtain ⟨D, hd⟩ := hg.bound
  exact ⟨hf.cont.add hg.cont, C + D, fun z hz =>
    (norm_add_le _ _).trans (add_le_add (hc _ hz) (hd _ hz))⟩

theorem BoundedEntry.conj (hf : BoundedEntry f) : BoundedEntry (fun z => star (f z)) := by
  obtain ⟨C, hc⟩ := hf.bound
  exact ⟨hf.cont.star, C, fun z hz => by rw [norm_star]; exact hc z hz⟩

theorem bounded_sum {α : Type} [Fintype α] {u : α → ℂ → ℂ}
    (h : ∀ i, BoundedEntry (u i)) : BoundedEntry (fun z => ∑ i, u i z) := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction u BoundedEntry (fun _ _ hx hy => hx.add hy)
    (BoundedEntry.of_analytic (fun _ _ => analyticAt_const)) (fun i _ => h i)

theorem BoundedEntry.integrable (hf : BoundedEntry f) (hk : 0 < κ) :
    Integrable (weighted κ f) := by
  obtain ⟨C, hc⟩ := hf.bound
  have hcont : Continuous (weighted κ f) :=
    (((cayley_continuous hk).sub continuous_const).pow 2).mul
      (hf.cont.comp_continuous (cayley_continuous hk)
        (fun x => ⟨cayley_disk hk x, cayley_ne_one hk x⟩))
  apply ((chord_integrable hk).mul_const C).mono' hcont.aestronglyMeasurable
  filter_upwards with x
  rw [weighted, norm_mul, norm_pow, chord]
  exact mul_le_mul_of_nonneg_left (hc _ (cayley_disk hk x)) (sq_nonneg _)

theorem TransferEntry.integral_zero (hf : TransferEntry f) (hk : 0 < κ) :
    (∫ x, weighted κ f x) = 0 := by
  let r := fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)
  let g := fun n z => f ((r n : ℂ) * z)
  have hr : ∀ (n : ℕ) (z : ℂ), z ∈ disk → (r n : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro n z hz
    have hr0 : 0 ≤ r n := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg n)))
    have hr1 : r n < 1 := sub_lt_self _ (by positivity)
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact (mul_le_of_le_one_right hr0 (mem_disk.mp hz)).trans_lt hr1
  have hg : ∀ n, AnalyticOnNhd ℂ (g n) disk := by
    intro n z hz
    exact (hf.hol _ (hr n z hz)).comp (analyticAt_const.mul analyticAt_id)
  obtain ⟨C, hc⟩ := hf.bound
  have ht : Tendsto r atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : Tendsto (fun n => ∫ x, weighted κ (g n) x) atTop (𝓝 (∫ x, weighted κ f x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => chord κ x * C)
    · exact fun n => (weighted_integrable hk (hg n).continuousOn).aestronglyMeasurable
    · exact (chord_integrable hk).mul_const _
    · intro n
      filter_upwards with x
      rw [weighted, norm_mul, norm_pow, chord]
      exact mul_le_mul_of_nonneg_left (hc _ (ball_subset_closedBall (hr n _ (cayley_disk hk x))))
        (sq_nonneg _)
    · filter_upwards with x
      have hx : Tendsto (fun n => (r n : ℂ) * cayley κ x) atTop
          (𝓝[disk \ {1}] (cayley κ x)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using ht.ofReal.mul_const (cayley κ x), ?_⟩
        filter_upwards with n
        have h := hr n _ (cayley_disk hk x)
        refine ⟨ball_subset_closedBall h, ?_⟩
        intro he
        change (r n : ℂ) * cayley κ x = 1 at he
        rw [he, mem_ball, dist_zero_right, norm_one] at h
        exact lt_irrefl _ h
      exact ((hf.cont _ ⟨cayley_disk hk x, cayley_ne_one hk x⟩).tendsto.comp hx).const_mul _
  exact tendsto_nhds_unique hd (tendsto_const_nhds.congr fun n => (integral_weighted hk (hg
      n)).symm)

variable {I R D : Type}

/-- `BoundedMatrix` is given by `∀ i r, BoundedEntry (fun z => M z i r)`. -/
def BoundedMatrix (M : ℂ → Matrix I R ℂ) : Prop :=
  ∀ i r, BoundedEntry (fun z => M z i r)

/-- `Transfer` is given by `∀ i r, TransferEntry (fun z => M z i r)`. -/
def Transfer (M : ℂ → Matrix I R ℂ) : Prop :=
  ∀ i r, TransferEntry (fun z => M z i r)

theorem AnalyticMatrix.transfer {M : ℂ → Matrix I R ℂ} (hm : AnalyticMatrix M) : Transfer M :=
  fun i r => ⟨BoundedEntry.of_analytic (hm i r), (hm i r).mono ball_subset_closedBall⟩

theorem Transfer.bounded {M : ℂ → Matrix I R ℂ} (hm : Transfer M) : BoundedMatrix M :=
  fun i r => (hm i r).toBoundedEntry

theorem BoundedMatrix.mul [Fintype R] {M : ℂ → Matrix I R ℂ} {N : ℂ → Matrix R D ℂ}
    (hm : BoundedMatrix M) (hn : BoundedMatrix N) :
    BoundedMatrix (fun z => M z * N z) := by
  intro i d
  simp only [Matrix.mul_apply]
  exact bounded_sum (fun r => (hm i r).mul (hn r d))

theorem BoundedMatrix.trace [Fintype I] {M : ℂ → Matrix I I ℂ} (hm : BoundedMatrix M) :
    BoundedEntry (fun z => Matrix.trace (M z)) := by
  simp only [Matrix.trace, diag_apply]
  exact bounded_sum (fun i => hm i i)

theorem BoundedMatrix.adjoint {M : ℂ → Matrix I R ℂ} (hm : BoundedMatrix M) :
    BoundedMatrix (fun z => (M z)ᴴ) := fun i r => (hm r i).conj

theorem Transfer.mul [Fintype R] {M : ℂ → Matrix I R ℂ} {N : ℂ → Matrix R D ℂ}
    (hm : Transfer M) (hn : Transfer N) : Transfer (fun z => M z * N z) := by
  intro i d
  refine ⟨(hm.bounded.mul hn.bounded) i d, ?_⟩
  intro z hz
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ (fun r _ => ((hm i r).hol z hz).mul ((hn r d).hol z hz))

theorem Transfer.trace [Fintype I] {M : ℂ → Matrix I I ℂ} (hm : Transfer M) :
    TransferEntry (fun z => Matrix.trace (M z)) := by
  refine ⟨hm.bounded.trace, ?_⟩
  intro z hz
  simp only [Matrix.trace, diag_apply]
  exact Finset.analyticAt_fun_sum _ (fun i _ => (hm i i).hol z hz)

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
