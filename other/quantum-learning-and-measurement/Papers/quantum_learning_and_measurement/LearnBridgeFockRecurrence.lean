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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockLatest

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Latest-position recurrence for the normalized multichannel cube
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
namespace Dyson

open Wick
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Series (bound bound_sum)
open Lines.Expansion (subset_unit slice face face_bound fluxAt flux_int heisenberg Ahead)
variable {ι Y : Type} [Fintype ι] [MeasurableSpace Y] {q t s a b B C : ℝ}
  {f g : List (Stamp ι) → ℂ} {k r n : ℕ} {l : List (Stamp ι)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M G : ℝ} (R : Receiver ι H G)

theorem act_integral (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι))
    (hg : ∀ v, g v = (k + 1 : ℂ) * ∫ t in Set.Ico 0 q, endAct R f k t v) (u : ℝ) :
    act R u g l = (k+1:ℂ) *
      ∫ t in Set.Ico 0 q, act R u (endAct R f k t) l := by
  rw [act]
  change _ = (k+1:ℂ) * ∫ t in Set.Ico 0 q, ∑ v : Slot ι,
    (R.strength v.2 : ℂ) * endAct R f k t (atTime v u::l)
  rw [integral_finsetSum _ (fun v _ => (end_int R h hq k (atTime v u::l)).const_mul _),mul_sum]
  exact sum_congr rfl fun v _ => by rw [hg,integral_const_mul,mul_left_comm]

theorem latest (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι)) :
    layer R q f (k+1) l = (k+1:ℂ) * ∫ t in Set.Ico 0 q, endAct R f k t l := by
  induction k generalizing l q with
  | zero => simp [layer,endAct,push]
  | succ k ih =>
    rw [layer,push]
    simp_rw [act_integral R h hq k l (ih hq)]
    rw [integral_const_mul,slice _ (end_pair R h hq k l),mul_add,← integral_const_mul]
    have h₁ : (∫ s in Set.Ico 0 q, (k+1:ℂ) *
        ∫ t in Set.Ico 0 s, act R s (endAct R f k t) l) =
        ∫ s in Set.Ico 0 q, endAct R f (k+1) s l := by
      refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
      exact (act_integral R h (hs.2.le.trans hq) k l (ih (hs.2.le.trans hq)) s).symm
    have h₂ : (∫ t in Set.Ico 0 q, ∫ u in Set.Ico 0 t,
        act R u (endAct R f k t) l) = ∫ t in Set.Ico 0 q, endAct R f (k+1) t l :=
      setIntegral_congr_fun measurableSet_Ico fun t ht => after_one R h (subset_unit hq ht) k l
    rw [h₁,h₂]
    push_cast
    ring

/-- `coefficient` is given by `layer R q f k l / (k.factorial:ℂ)`. -/
def coefficient (q : ℝ) (f : List (Stamp ι) → ℂ)
    (k : ℕ) (l : List (Stamp ι)) := layer R q f k l / (k.factorial:ℂ)

theorem coefficient_zero (q : ℝ) (f : List (Stamp ι) → ℂ)
    (l : List (Stamp ι)) : coefficient R q f 0 l = f l := by
  simp [coefficient,layer]

theorem coefficient_next (h : Tested f B)
    (hq : q ≤ 1) (k : ℕ) (l : List (Stamp ι)) :
    coefficient R q f (k+1) l = ∫ t in Set.Ico 0 q,
      act R t (coefficient R t f k) l := by
  have he (t : ℝ) : act R t (coefficient R t f k) l =
      endAct R f k t l / (k.factorial:ℂ) := by
    simp only [act,endAct,coefficient,mul_div_assoc',sum_div]
  simp_rw [he]
  rw [integral_div,coefficient,latest R h hq,Nat.factorial_succ]
  push_cast
  have hh : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  exact mul_div_mul_left _ _ hh



end Dyson
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
