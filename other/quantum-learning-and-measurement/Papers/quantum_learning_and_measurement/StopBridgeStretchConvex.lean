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

public import Papers.quantum_learning_and_measurement.StopBridgeStretch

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

theorem bilinear (hα : 0 ≤ α) (h1 : α ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    u*v + α*(u*b + v*a) + a*b ≤ stretch α u a * stretch α v b := by
  apply le_of_sq_le_sq _ (mul_nonneg (stretch_nonneg _ _ _) (stretch_nonneg _ _ _))
  rw [mul_pow,stretch_sq hα hu ha,stretch_sq hα hv hb]
  have h := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hα h1 (n:=2))) (sq_nonneg (u*b-v*a))
  linarith only [h]

theorem stretch_mix (hα : 0 ≤ α) (h1 : α ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    stretch α (c*u+d*v) (c*a+d*b) ≤ c*stretch α u a + d*stretch α v b := by
  have hx := stretch_nonneg α u a
  have hy := stretch_nonneg α v b
  apply (sq_le_sq₀ (stretch_nonneg _ _ _) (by positivity)).mp
  rw [stretch_sq hα (by positivity) (by positivity),add_sq (c * stretch α u a),mul_pow c,mul_pow d,
    stretch_sq hα hu ha,stretch_sq hα hv hb]
  linarith only [mul_le_mul_of_nonneg_left (bilinear hα h1 hu hv ha hb) (mul_nonneg hc hd)]

/-- `flow` is given by `x.foldl (stretch α) u`. -/
def flow (α u : ℝ) (x : List ℝ) : ℝ := x.foldl (stretch α) u

theorem flow_mix (hα : 0 ≤ α) (h1 : α ≤ 1) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    {x y : List ℝ} (hx : ∀ z ∈ x, 0 ≤ z) (hy : ∀ z ∈ y, 0 ≤ z)
    (hl : x.length = y.length) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {w : ℝ} (hw : 0 ≤ w) (hh : w ≤ c * u + d * v) :
    flow α w (List.zipWith (fun a b => c*a+d*b) x y) ≤ c*flow α u x+d*flow α v y := by
  induction x generalizing y u v w with
  | nil =>
    obtain rfl : y = [] := by simpa using hl.symm
    exact hh
  | cons a x ih =>
    cases y with
    | nil => simp at hl
    | cons b y =>
      have ha := hx a (List.mem_cons_self ..)
      have hb := hy b (List.mem_cons_self ..)
      exact ih (fun z hz => hx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hy z (List.mem_cons_of_mem _ hz)) (by simpa using hl)
        (stretch_nonneg _ _ _) (stretch_nonneg _ _ _) (stretch_nonneg _ _ _)
        ((stretch_mono hα hw (by positivity) hh).trans (stretch_mix hα h1 hu hv ha hb hc hd))

end Timing
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
