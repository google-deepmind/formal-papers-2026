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

public import Papers.quantum_learning_and_measurement.BlockActive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Expected cost of a stopped block

This strengthens the cap-based estimate. One must retain the indicator of
a charged pivot i but **not** insert indicators for j and l, since a future
stopping decision could depend on their outputs. Summation on the correct
recorded event gives 12 √r times the expected number of charged specimens.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

variable {d D I A : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [CStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]
  {Ω : Type*} [Fintype I] [Fintype Ω]

namespace Active

open Tester

variable [DecidableEq I]
  {m : Model D d} {w : Wires I D A} {t : Tester Ω I A} {live : Ω → Finset I}

/-- The event at a charged pivot, with the two later slots varying. -/
def CutZero (t : Tester Ω I A) (m : Model D d) (w : Wires I D A)
    (live : Ω → Finset I) : Prop :=
  ∀ ⦃i j l⦄, i ≠ j → i ≠ l → j ≠ l → ∀ M B C,
    t.event ((t.first i j l).filter fun y => i ∈ live y)
      (w.triple m.X i j l M (m.signed B) (m.signed C)) = 0

private theorem pair_zero (h : CutZero t m w live)
    {i j l : I} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (B C G H : Mat d) :
    t.event ((t.first i j l).filter fun y => i ∈ live y)
      (w.power m.S * (w.put i (m.tangent B) * w.put j (m.tangent C) *
        (w.put i (m.tangent G) * w.put l (m.tangent H))) * w.power m.S) = 0 := by
  rw [(w.disjoint hij.symm _ _).mul_mul_mul_comm, ← map_mul, ← mul_assoc (w.put i _),
    w.sandwich_triple m.S hij hil hjl, m.sandwich_tangent, m.sandwich_tangent]
  exact h hij hil hjl _ C H

/-- `mass` is given by `if i ∈ live y then p y else 0`. -/
def mass (p : Ω → ℝ) (live : Ω → Finset I) (i : I) (y : Ω) : ℝ :=
  if i ∈ live y then p y else 0

theorem mixed (hn : t.Normalized m w) (h : CutZero t m w live)
    {i j l : I} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∑ y ∈ t.first i j l,
      mass (t.p m w) live i y * (post hn y).R (swap m w i j * swap m w i l) = 0 := by
  have he : t.event ((t.first i j l).filter fun y => i ∈ live y)
      (w.power m.S * (swap m w i j * swap m w i l) * w.power m.S) = 0 := by
    simp only [swap, Finset.sum_mul, Finset.mul_sum, map_sum]
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => pair_zero h hij hil hjl _ _ _ _
  have he' := congrArg Complex.re he
  simp only [event_apply, Complex.re_sum, ← weighted_re hn, Complex.zero_re] at he'
  simpa only [sum_filter, mass, ite_mul, zero_mul] using he'

theorem crosscancel (hn : t.Normalized m w) (h : CutZero t m w live) (i : I) :
    (∑ y, mass (t.p m w) live i y *
      (post hn y).R (V m w (t.order y) i * V m w (t.order y) i)) ≤
      16 * (Fintype.card I : ℝ) * ∑ y, mass (t.p m w) live i y := by
  let p := mass (t.p m w) live i
  have hp (y : Ω) : 0 ≤ p y := by
    unfold p mass
    split
    · exact t.p_nonneg m w _
    · exact le_rfl
  have hdiag {j : I} (hij : i ≠ j) :
      (∑ y ∈ t.first i j j, p y * (post hn y).R (swap m w i j * swap m w i j)) ≤
        16 * ∑ y, p y := by
    calc
      _ ≤ ∑ y ∈ t.first i j j, 16 * p y := by
        refine sum_le_sum fun y _ => ?_
        rw [mul_comm 16]
        refine mul_le_mul_of_nonneg_left ?_ (hp y)
        have h₀ := (post hn y).square_bound (swap m w i j)
        rw [star_swap m w hij] at h₀
        exact h₀.trans ((pow_le_pow_left₀ (norm_nonneg _) (norm_swap m w hij) 2).trans (by
            norm_num))
      _ ≤ 16 * ∑ y, p y := by
        rw [Finset.mul_sum]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
          mul_nonneg (by norm_num) (hp y)
  simp only [V, Finset.sum_mul]
  conv_lhs => simp only [Finset.mul_sum, map_sum]
  rw [sum_events t i]
  calc
    _ ≤ ∑ _j ∈ univ.erase i, 16 * ∑ y, p y := by
      refine sum_le_sum fun j hj => ?_
      have hij := (mem_erase.mp hj).1.symm
      rw [sum_eq_single_of_mem j hj]
      · exact hdiag hij
      · intro l hl hlj
        exact mixed hn h hij (mem_erase.mp hl).1.symm hlj.symm
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hcard : ((univ.erase i).card : ℝ) ≤ Fintype.card I := by
        exact_mod_cast card_le_univ (univ.erase i)
      rw [mul_left_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num))
        (sum_nonneg fun y _ => hp y)

/-- `cost` is given by `∑ y, p y * (live y).card`. -/
def cost (p : Ω → ℝ) (live : Ω → Finset I) : ℝ :=
  ∑ y, p y * (live y).card

omit [Fintype I] [DecidableEq I] in
theorem cost_nonneg (p : Ω → ℝ) (hp : ∀ y, 0 ≤ p y) (live : Ω → Finset I) :
    0 ≤ cost p live := sum_nonneg fun y _ => mul_nonneg (hp y) (Nat.cast_nonneg _)

theorem regroup (p : Ω → ℝ) (live : Ω → Finset I) (f : Ω → I → ℝ) :
    ∑ y, p y * ∑ i ∈ live y, f y i = ∑ i, ∑ y, mass p live i y * f y i := by
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [mass, ite_mul, zero_mul, ← sum_filter, Finset.mul_sum]
  simp

theorem sum_mass (p : Ω → ℝ) (live : Ω → Finset I) :
    ∑ i, ∑ y, mass p live i y = cost p live := by
  simpa [cost] using (regroup p live (fun _ _ => 1)).symm

theorem energy_le (hn : t.Normalized m w) (hi : Ignores t m w live) (hc : CutZero t m w live)
    {r : ℝ} (hr : r = Fintype.card I) :
    ∑ y, t.p m w y * energy hn y ≤ 24 * Real.sqrt r * cost (t.p m w) live := by
  let p := t.p m w
  let g (y : Ω) (i : I) := (post hn y).R (V m w (t.order y) i * V m w (t.order y) i)
  have hcross : (∑ y, p y * ∑ i ∈ live y, g y i) ≤ 16 * r * cost p live := by
    rw [regroup, ← sum_mass, Finset.mul_sum, hr]
    exact sum_le_sum fun i _ => crosscancel hn hc i
  have hy (y : Ω) : 2 * Real.sqrt r * (p y * energy hn y) ≤
      32 * r * (p y * (live y).card) + p y * ∑ i ∈ live y, g y i := by
    by_cases hz : p y = 0
    · simp [hz]
    have h := (silent_of_ignores hn hi hz).scaled (t.order y) r hr
    refine le_trans (b := p y * (32 * (live y).card * r + ∑ i ∈ live y, g y i)) ?_ ?_
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h (t.p_nonneg m w y)
    · exact le_of_eq (by ring)
  have hb := sum_le_sum (s := univ) fun y _ => hy y
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum] at hb
  change 2 * Real.sqrt r * (∑ y, p y * energy hn y) ≤
    32 * r * cost p live + ∑ y, p y * ∑ i ∈ live y, g y i at hb
  cases isEmpty_or_nonempty I with
  | inl he =>
    simp [energy, score, moment_apply, hr, Matrix.trace, Matrix.mul_apply]
  | inr he =>
    have hrp : 0 < r := hr.symm ▸ (by positivity : 0 < (Fintype.card I : ℝ))
    apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.sqrt r by positivity)
    change 2 * Real.sqrt r * (∑ y, p y * energy hn y) ≤ 2 * Real.sqrt r *
      (24 * Real.sqrt r * cost p live)
    linarith only [hb, hcross, congrArg (fun x => x * cost p live) (Real.sq_sqrt hrp.le)]

/-- Expected-cost form of the information bound. -/
theorem fisher_le {κ : Type*} [Fintype κ] [DecidableEq κ] (q : Coordinates d κ)
    (hn : t.Normalized m w) (hi : Ignores t m w live) (hc : CutZero t m w live) :
    t.fisher q m w ≤ 12 * Real.sqrt (Fintype.card I) * cost (t.p m w) live := by
  rw [Tester.fisher_eq q hn]
  linarith only [energy_le hn hi hc rfl]

end Active


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
