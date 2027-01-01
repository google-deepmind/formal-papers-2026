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

public import Papers.quantum_learning_and_measurement.StopBridgeDecrease

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}


variable {a : Counter p} {k j l : ℕ} {ks : List ℕ}
namespace Four

/-- `first` is given by `![4,0,0,0]`. -/
def first : Profile 4 := ![4,0,0,0]
/-- `second` is given by `![9,1,1,1]`. -/
def second : Profile 4 := ![9,1,1,1]
/-- `stored` is given by `![9,3,0,0]`. -/
def stored : Profile 4 := ![9,3,0,0]
/-- `impossible` is given by `![6,6,0,0]`. -/
def impossible : Profile 4 := ![6,6,0,0]

theorem one : (counter 4 [1]).x = first := by
  funext i
  have he := full_after_fixed 4 1 0 i
  change (counter 4 [1]).x i = _ at he
  rw [he]
  fin_cases i <;> norm_num [first]

theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]

theorem sqrt_nine : Real.sqrt 9 = 3 := by
  rw [show (9:ℝ) = 3^2 by norm_num,Real.sqrt_sq (by norm_num)]

theorem rise : boost first = second := by
  funext i
  fin_cases i <;> norm_num [first,second,boost,root,sqrt_four]

theorem second_total : ∑ i, second i = 12 := by norm_num [second,Fin.sum_univ_succ]
theorem outside : tail second 1 = 3 := by
  have hh := tail_cons second (show 0 < 4 by decide)
  rw [tail_zero,second_total] at hh
  norm_num [second] at hh
  unfold second
  linarith only [hh]

theorem obstruction : ¬TailLE impossible second := by
  intro ht
  have hh := ht 1
  rw [outside] at hh
  have he := tail_cons impossible (show 0 < 4 by decide)
  rw [tail_zero] at he
  norm_num [impossible,Fin.sum_univ_succ] at he hh
  linarith only [he,hh]

theorem pooled (c : Cutoff second 2) : c.pool = stored := by
  have hi := c.inside
  have hz : c.index = 1 := by
    have hs := c.small
    by_contra hn
    have he : c.index = 0 := by omega
    have hp : (⟨c.index,c.inside.trans_le c.capacity⟩ : Fin 4) = 0 := Fin.ext he
    rw [hp,he,mean,tail_zero,second_total] at hs
    norm_num [second] at hs
  have hl : c.level = 3 := by rw [Cutoff.level,hz,mean,outside]; norm_num
  funext i
  fin_cases i <;> norm_num [Cutoff.pool,hz,hl,second,stored]

theorem two : (counter 4 [1,2]).x = stored := by
  let a := counter 4 [1]
  change a.next 2 = _
  rw [Counter.next,dite_eq_left (by decide : 0 < min 4 2)]
  have hh : ∀ c : Cutoff (boost a.x) (min 4 2), c.pool = stored := by
    unfold a
    rw [one,rise]
    exact pooled
  apply hh

theorem first_total : precision 4 [1] = 12 := by
  rw [precision,counter_last,Counter.step_info,one]
  have hh : (counter 4 [1]).info = 4 := by
    rw [show [1] = [] ++ [1] from rfl,final_info,precision_nil,Nat.cast_ofNat]
  rw [hh]
  norm_num [gain,root,first,sqrt_four,Fin.sum_univ_succ]

theorem forward : precision 4 [1,2] = 22+2*Real.sqrt 3 := by
  rw [precision,counter_last,Counter.step_info,two]
  have hh : (counter 4 [1,2]).info = 12 :=
    (final_info 4 [1] 2).trans first_total
  rw [hh]
  norm_num [gain,root,stored,sqrt_nine,Fin.sum_univ_succ]
  ring

theorem backward : precision 4 [2,1] =
    12+4*Real.sqrt 2+2*Real.sqrt (8+4*Real.sqrt 2) := by
  have h₁ : ([2,1] : List ℕ).Pairwise (· ≥ ·) := by decide
  have h₂ : ([2] : List ℕ).Pairwise (· ≥ ·) := by decide
  have he := precision_decreasing 4 (ks:=[2]) (k:=1) h₁
  have hf := precision_decreasing 4 (ks:=[]) (k:=2) h₂
  have hu : Real.sqrt 8 = 2*Real.sqrt 2 := by
    rw [show (8:ℝ) = 4*2 by norm_num, Real.sqrt_mul (by norm_num),sqrt_four]
  norm_num [advanceBound,hu] at he hf
  rw [he,hf]
  ring

end Four
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
