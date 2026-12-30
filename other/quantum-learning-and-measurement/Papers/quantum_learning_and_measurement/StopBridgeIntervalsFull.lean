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

public import Papers.quantum_learning_and_measurement.StopBridgeCompressRuns

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

namespace Timing

variable {α u v a b : ℝ} {k g s j : ℕ} {ls : List ℕ}

variable {c : Counter p}

/-- `interval` is given by `(c.run (List.replicate j p)).step k`. -/
def interval (c : Counter p) (j k : ℕ) := (c.run (List.replicate j p)).step k

theorem full_step (c : Counter p) (j : ℕ) :
    c.run (List.replicate (j+1) p) = interval c j p := by
  rw [List.replicate_succ',Counter.run_last]
  rfl

theorem uniform_ready (ha : Ready c k) (j : ℕ) :
    Ready (c.run (List.replicate j p)) k := by
  induction j with
  | zero => exact ha
  | succ j ih => rw [full_step]; exact ih.span

theorem interval_flat (ha : Flat c k) (hk : k ≤ p) (j : ℕ) :
    Flat (interval c j k) k := by
  have hr := uniform_ready (ha.ready hk) j
  simpa only [interval,min_eq_right hk] using (hr.down (min_le_right p k)).compress

theorem interval_roots (c : Counter p) (j : ℕ) :
    ∑ i, root (c.run (List.replicate j p)).x i =
      (∑ i, root c.x i) + p * (j:ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [full_step,interval,Counter.keeps_full _ le_rfl]
    simp only [root_boost,sum_add_distrib,sum_const,card_fin,nsmul_eq_mul,ih,Nat.cast_succ]
    ring

theorem full_info (c : Counter p) (j : ℕ) :
    (c.run (List.replicate j p)).info =
      c.info + 2*j*(∑ i, root c.x i) + p*(j:ℝ)^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [full_step,interval,Counter.step_info,gain,interval_roots,ih,Nat.cast_succ]
    ring

theorem interval_info (ha : Flat c k) (hk : k ≤ p) (j : ℕ) :
    (interval c j k).info =
      c.info + 2*(j+1:ℝ)*Real.sqrt ((k:ℝ)*c.info) + p*((j:ℝ)+1)^2 := by
  have h := full_info c (j+1)
  rw [full_step,interval,Counter.step_info,Nat.cast_succ,ha.root_sum hk] at h
  exact h

/-- `ratio` is given by `Real.sqrt ((k:ℝ)/p)`. -/
def ratio (p k : ℕ) : ℝ := Real.sqrt ((k:ℝ)/p)

theorem ratio_nonneg (p k : ℕ) : 0 ≤ ratio p k := Real.sqrt_nonneg _
theorem ratio_pos (hp : 0 < p) (hk : 0 < k) : 0 < ratio p k := by unfold ratio; positivity
theorem ratio_le (hp : 0 < p) (hk : k ≤ p) : ratio p k ≤ 1 :=
  Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hk))

theorem scale (hp : 0 < p) (k : ℕ) (hu : 0 ≤ u) :
    Real.sqrt ((k:ℝ)*(p*u^2)) = p*ratio p k*u := by
  have hr := ratio_nonneg p k
  have hh : ratio p k ^ 2 = (k:ℝ)/p := Real.sq_sqrt (by positivity)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,hh]
  field_simp

theorem interval_scaled (ha : Flat c k) (hk : k ≤ p) (hp : 0 < p)
    (hu : 0 ≤ u) (he : c.info = p * u ^ 2) (j : ℕ) :
    (interval c j k).info = p*(stretch (ratio p k) u (j+1))^2 := by
  rw [interval_info ha hk,he,scale hp _ hu,stretch_sq (ratio_nonneg _ _) hu (by positivity)]
  ring

end Timing
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
