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

public import Papers.quantum_learning_and_measurement.ReceiverBatch

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A weighted sum of signs with its exact mean derivative and variance
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `concatenated` is given by `(bs.map Batch.entries).flatten`. -/
def concatenated (bs : List Batch) := (bs.map Batch.entries).flatten
/-- `totalVariance` is given by `(bs.map fun u => u.coeff v ^ 2).sum`. -/
def totalVariance (v : ℝ) (bs : List Batch) := (bs.map fun u => u.coeff v ^ 2).sum
/-- `expenses` is given by `(bs.map Batch.cost).sum`. -/
def expenses (bs : List Batch) := (bs.map Batch.cost).sum

variable {D : ℕ} {bs : List Batch}

theorem expenses_bound (hg : bs.all (Batch.good D) = true) (hd : 0 < D) :
    totalVariance (D/100) bs ≤ (expenses bs:ℝ) := by
  induction bs with
  | nil => simp [totalVariance,expenses]
  | cons u bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hg
    rw [totalVariance,expenses,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add]
    exact add_le_add (Batch.cost_bound hg.1 hd) (ih hg.2)

theorem weighted_sign {v : ℝ} (hg : bs.all (Batch.good D) = true) (hv : 0 < v) (a c : ℝ) :
    ∃ f, Timed v (bs.map Batch.panels) f (a^2*totalVariance v bs + c^2) ∧
      ∀ d, f d 0 = c ∧ HasDerivAt (f d) (a*whole (concatenated bs) d) 0 := by
  induction bs generalizing c with
  | nil =>
    refine ⟨fun _ _ => c,?_,fun d => ⟨rfl,?_⟩⟩
    · simp only [totalVariance, List.map_nil, List.sum_nil, mul_zero, zero_add]
      exact Timed.done _
    · simp only [concatenated,List.map_nil,List.flatten_nil,whole,List.sum_nil,
        Int.cast_zero,zero_mul,add_zero,mul_zero]
      exact hasDerivAt_const _ _
  | cons u bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hg
    obtain ⟨hn,_,hs⟩ := Batch.choose hg.1
    obtain ⟨f,hf,hdf⟩ := ih hg.2 (c+a*u.coeff v)
    obtain ⟨g,hg',hdg⟩ := ih hg.2 (c-a*u.coeff v)
    have hr := Timed.read hn hs hf hg'
    have he : (a^2*totalVariance v bs+(c+a*u.coeff v)^2 +
        (a^2*totalVariance v bs+(c-a*u.coeff v)^2))/2 =
        a^2*totalVariance v (u::bs)+c^2 := by
      simp only [totalVariance,List.map_cons,List.sum_cons]
      ring
    rw [he] at hr
    refine ⟨_,hr,fun d => ⟨?_,?_⟩⟩
    · simp only [signMean,mul_zero,Real.sin_zero,(hdf d).1,(hdg d).1]
      ring
    · have hd := sign_response (v := v^u.panels.length)
        (y := whole u.entries d / Real.sqrt u.power) (hdf d).2 (hdg d).2
      have ha : (c+a*u.coeff v-(c-a*u.coeff v))/2 = a*u.coeff v := by ring
      rw [(hdf d).1,(hdg d).1,ha,mul_assoc a (u.coeff v),Batch.cancel hg.1 hv] at hd
      have hm : concatenated (u::bs) = u.entries ++ concatenated bs := rfl
      rw [hm,whole_append]
      convert hd using 1
      ring

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
