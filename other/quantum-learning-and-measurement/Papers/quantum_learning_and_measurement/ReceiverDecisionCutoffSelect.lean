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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionDriftEarth
public import Papers.quantum_learning_and_measurement.ReceiverDecisionFamilyMinimax

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A few samples give a lower bound for every uniform approximation
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `selectRows` in A few samples give a lower bound for every uniform approximation. -/
def selectRows (xs : List Sample) (ids : List (ℕ × ℕ)) : List Sample :=
  ids.filterMap fun h => xs[h.1]?.map fun a => {a with w := h.2}

/-- `total` is given by `(xs.map Sample.w).sum`. -/
def total (xs : List Sample) : ℕ := (xs.map Sample.w).sum

/-- `Fits` is given by `∀ a ∈ xs, ‖residual m a z‖ ≤ M`. -/
def Fits (m : Mask) (xs : List Sample) (z : Four ℂ) (M : ℝ) : Prop :=
  ∀ a ∈ xs, ‖residual m a z‖ ≤ M

variable {xs : List Sample} {m : Mask} {z : Four ℂ} {M : ℝ}

theorem restricted (h : Fits m xs z M) (ids : List (ℕ × ℕ)) :
    Fits m (selectRows xs ids) z M := by
  intro a ha
  obtain ⟨⟨i,w⟩,_,hi⟩ := List.mem_filterMap.mp ha
  simp only [Option.map_eq_some_iff] at hi
  obtain ⟨b,hb,rfl⟩ := hi
  exact h b (List.mem_of_getElem? hb)

theorem cap_sum (h : Fits m xs z M) :
    cost m xs z ≤ (total xs:ℝ)*M := by
  induction xs with
  | nil => simp [cost,total]
  | cons a xs ih =>
    have hh : Fits m xs z M := fun b hb => h b (List.mem_cons_of_mem a hb)
    have hv := h a (List.mem_cons_self ..)
    simp only [cost,total,List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)) (ih hh)

/-- `err` is given by `minus (scale p.d a.e) (calcI (basis p.m a) p.b)`. -/
def err (p : FitData) (a : Sample) :=
  minus (scale p.d a.e) (calcI (basis p.m a) p.b)

/-- `attest` is given by `run p xs (xs.map fun a => ⟨err p a,p.u⟩)`. -/
def attest (p : FitData) (xs : List Sample) := run p xs (xs.map fun a => ⟨err p a,p.u⟩)

/-- `fitsAll` is given by `xs.all fun a => decide ((err p a).power ≤ p.u^2)`. -/
def fitsAll (p : FitData) (xs : List Sample) :=
  xs.all fun a => decide ((err p a).power ≤ p.u^2)

theorem fits_upper {p : FitData} (hd : 0 < p.d) (h : fitsAll p xs = true) :
    Fits p.m xs (trial p.b p.d) ((p.u:ℝ)/p.d) := by
  intro a ha
  have ht := shorter (err p a) p.u (of_decide_eq_true ((List.all_eq_true.mp h) _ ha))
  rw [err,coord_minus,coord_scale,eval_trial _ _ _ hd,← mul_sub,norm_mul,Complex.norm_natCast] at ht
  rw [le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < p.d),mul_comm]
  exact ht

end QuantumLearning.Receiver.Decision.Drift.Cutoff


end

end Papers.quantum_learning_and_measurement
