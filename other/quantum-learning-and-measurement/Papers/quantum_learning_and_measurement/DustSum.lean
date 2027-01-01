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

public import Papers.quantum_learning_and_measurement.DustQuadrature

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From the interpolated tide to a pair of exact integers
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory

/-- `addPanel` is given by `⟨(2*(n:ℤ)+2)*p.a.x+4*(2*(n:ℤ)+1)*p.b.x+2*(n:ℤ)*p.c.x+q.x,
(2*(n:ℤ)+2)*p.a.y+4*(2*(n:ℤ)+1)*p.b.y+2*(n:ℤ)*p.c.y+q.y⟩`. -/
def addPanel (n : ℕ) (p : Panel) (q : Point) : Point :=
  ⟨(2*(n:ℤ)+2)*p.a.x+4*(2*(n:ℤ)+1)*p.b.x+2*(n:ℤ)*p.c.x+q.x,
   (2*(n:ℤ)+2)*p.a.y+4*(2*(n:ℤ)+1)*p.b.y+2*(n:ℤ)*p.c.y+q.y⟩

/-- `weighted` in from the interpolated tide to a pair of exact integers. -/
def weighted : List Panel → Point
  | [] => ⟨0,0⟩
  | p::ps => addPanel ps.length p (weighted ps)

/-- `moment` is given by `∫ t in (0:ℝ)..(ps.length:ℝ), ((ps.length:ℝ)-t) • wave ps t`. -/
def moment (ps : List Panel) : ℂ :=
  ∫ t in (0:ℝ)..(ps.length:ℝ), ((ps.length:ℝ)-t) • wave ps t

theorem add_area (n : ℕ) (p : Panel) (q : Point) :
    (∫ t in (0:ℝ)..1, ((n:ℝ)+1-t) • arc p t) + ((1:ℝ)/12) • pair q =
      ((1:ℝ)/12) • pair (addPanel n p q) := by
  rw [weighted_panel]
  simp only [addPanel,pair,Complex.real_smul]
  push_cast
  ring

theorem separate_area {p : Panel} {ps : List Panel} (h : Joined (p::ps)) :
    moment (p::ps) = (∫ t in (0:ℝ)..1, ((ps.length:ℝ)+1-t) • arc p t) + moment ps := by
  let f := fun t : ℝ => ((ps.length:ℝ)+1-t) • wave (p::ps) t
  have hc : Continuous f := (continuous_const.sub continuous_id).smul (continuous_wave h)
  have h1 : (∫ t in (0:ℝ)..1, f t) =
      (∫ t in (0:ℝ)..1, ((ps.length:ℝ)+1-t) • arc p t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only [f]
    rw [wave,ite_eq_left ht.2]
  have h2 : (∫ t in (1:ℝ)..((ps.length:ℝ)+1), f t) = moment ps := by
    by_cases hn : ps = []
    · simp [hn,moment]
    rw [add_comm (ps.length:ℝ) 1]
    have ht := intervalIntegral.integral_comp_add_left (a := 0) (b := (ps.length:ℝ)) f 1
    rw [add_zero] at ht
    rw [← ht,moment]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (Nat.cast_nonneg _)]
    intro t hx
    simp only [f,wave_tail h hn hx.1]
    rw [show (ps.length:ℝ)+1-(1+t) = ps.length-t by ring]
  have hc' := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 ((ps.length:ℝ)+1))
  rw [h1,h2] at hc'
  rw [moment,List.length_cons,Nat.cast_add_one]
  exact hc'.symm

theorem exact_moment {ps : List Panel} (h : Joined ps) :
    moment ps = ((1:ℝ)/12) • pair (weighted ps) := by
  induction ps with
  | nil => simp [moment,weighted,pair]
  | cons p ps ih =>
    rw [separate_area h,ih (List.IsChain.tail h),weighted]
    exact add_area _ _ _

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
