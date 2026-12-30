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

public import Papers.quantum_learning_and_measurement.ResetBridgeFault

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A classical decision protocol for the optimum bounded report

Each trial is measured separately.  The decision reads the full classical
record, so it can use any prescribed reset schedule.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

namespace Records

variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

variable {n : Type} [Fintype n] [DecidableEq n]
variable {V : Submodule ℝ (Mat n)} {X Y C : Mat n} {M : ℕ} {H : Ω → Mat n} {f : Ω → ℝ}

/-- `weights` is given by `fun i => rp (H i) X`. -/
def weights (H : Ω → Mat n) (X : Mat n) : Ω → ℝ := fun i => rp (H i) X

/-- `repetitions` is given by `independentLaw (fun _ => weights H X)`. -/
def repetitions (M : ℕ) (H : Ω → Mat n) (X : Mat n) : (Fin M → Ω) → ℝ :=
  independentLaw (fun _ => weights H X)

lemma weights_law (hH : ∀ i, (H i).PosSemidef) (hT : tester V (∑ i, H i)) (hx : proc V X) :
    Law (weights H X) := by
  refine ⟨fun i => rp_nonneg (hH i) hx.1,?_⟩
  have h := hT.rp_eq hx
  rw [rp_sum] at h
  simp only [weights,rp_comm _ X]
  exact h

omit [DecidableEq n] in
lemma weights_moment (H : Ω → Mat n) (X : Mat n) (f : Ω → ℝ) :
    avg (weights H X) f = rp X (moment H f) := by
  rw [moment,rp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weights,rp_smul,rp_comm X,mul_comm]

omit [DecidableEq n] in
lemma moment_difference (H : Ω → Mat n) (X Y : Mat n) (f : Ω → ℝ) :
    avg (weights H Y) f - avg (weights H X) f = rp (Y-X) (moment H f) := by
  rw [weights_moment,weights_moment,rp_comm (Y-X),rp_sub,rp_comm Y,rp_comm X]

lemma legal_square (hc : C.PosSemidef) (h : legal V C M H f) : legal V C M H (square f) := by
  have hs (i : Ω) : (f i)^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg (f i)) (h.2.2.1 i) 2
  refine ⟨h.1,h.2.1,fun i => by rw [square,abs_of_nonneg (sq_nonneg _)];exact hs i,?_⟩
  apply le_trans _ h.2.2.2
  rw [second,second,← weights_moment,← weights_moment]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    (show ((f i)^2)^2 ≤ (f i)^2 by nlinarith only [sq_nonneg (f i),hs i]) (rp_nonneg (h.1 i) hc)

lemma legal_midpoint (hm : 1 ≤ M) (h : legal V (mid X Y) M H f) :
    M * ((avg (weights H X) (square f) + avg (weights H Y) (square f))/2) ≤ 1 := by
  have hc := h.2.2.2
  rw [second,rp_comm,mid,rp_smul,rp_add,le_div_iff₀ (Nat.cast_pos.mpr hm)] at hc
  rw [weights_moment,weights_moment,rp_comm X,rp_comm Y]
  unfold square
  linarith only [hc]

theorem report_decision [Nonempty n] (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hm : 1 ≤ M) :
    ∃ (H : n → Mat n) (f : n → ℝ) (d : (Fin M → n) → ℝ),
      legal V (mid X Y) M H f ∧ Decision d ∧
      |rp (Y-X) (moment H f)| = reportCap V (mid X Y) (Y-X) M ∧
      4/15 * min (reportValue V (mid X Y) (Y-X) M) (1/8) ≤
        avg (repetitions M H Y) d - avg (repetitions M H X) d := by
  have hc := (hx.mid hy).1
  obtain ⟨⟨H,f⟩,h,hmax⟩ := (cap_greatest hv hc (Y-X) M).1
  change legal V (mid X Y) M H f at h
  change |rp (Y-X) (moment H f)| = _ at hmax
  have hp := weights_law h.1 h.2.1 hx
  have hq := weights_law h.1 h.2.1 hy
  have he : M * |avg (weights H Y) f - avg (weights H X) f| =
      reportValue V (mid X Y) (Y-X) M := by rw [moment_difference,hmax,reportValue]
  have hb : M * |avg (weights H Y) (square f) - avg (weights H X) (square f)| ≤
      reportValue V (mid X Y) (Y-X) M := by
    rw [moment_difference,reportValue]
    exact mul_le_mul_of_nonneg_left (cap_bound hv hc _ (legal_square hc h)) (Nat.cast_nonneg _)
  obtain ⟨d,hd,hh⟩ := fault_decision hp hq hm h.2.2.1 (legal_midpoint hm h) he hb
  exact ⟨H,f,d,h,hd,hmax,hh⟩

end Records
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
