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

public import Papers.quantum_learning_and_measurement.StopBridgeDyadArchive

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Dyadic
open WordFamily StopTail

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
  {n m k l i j N : ℕ}

open QuantumLearning.Reset.Precision
variable [DecidableEq A] [Nonempty A] {V : Submodule ℝ (Mat A)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}

open Declared
variable [DecidableEq B] {X : E → Mat B} {P : Ω → E → ℝ}
    {F : Set (List ℕ)} {l₀ : List ℕ} {z : ℝ}


theorem Stopped.estimate (h : Stopped V f Ω F X P) (s : Surface V f D)
    (hx : Regular (line v X)) (hm : ∀ l ∈ F, ∀ i ∈ l, i ≤ m)
    (hs : ∀ l ∈ F, Declared.cost (allInfo V f D v) l ≤ z) :
    Assessment v X P (factor m * z) := by
  induction h generalizing z with
  | measure _ hl hh =>
    have ht := Estimate.terminal hh hx
    have hz : 0 ≤ z := by simpa [Declared.cost] using hs [] hl
    refine ⟨ht.smooth,ht.total,ht.bound.trans ?_⟩
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_nonneg (factor_nonneg _) hz) (hx.mass_nonneg 0)) _
  | @process α ι _ _ _ β _ _ C F X P hc _ ih =>
    have hn := fun i => ih i ((C i).regular hx) hm hs
    have hr := fun i => (hn i).smooth
    refine ⟨merge_smooth hr,fun t => ?_,(merge_information hr).trans ?_⟩
    · change ∑ y, ∑ i, observe v (P i) y t = _
      rw [sum_comm]
      exact (sum_congr rfl fun i _ => (hn i).total t).trans (hc.mass_preserved (line v X) t)
    · refine (sum_le_sum fun i _ => (hn i).bound).trans ?_
      rw [sum_add_distrib,← Finset.sum_mul]
      exact add_le_add (hc.processing hx)
        (le_of_eq (congrArg (· * (factor m * z)) (hc.mass_preserved (line v X) 0)))
  | @step α ι _ _ _ β _ _ depth C F X P hc hl _ ih =>
    refine hc.advance s hx (fun i => ?_) fun i => ih i (hx.product
      (output_regular s v i (C := C))) ?_ ?_
    · obtain ⟨l,h⟩ := hl i
      exact hm (depth i :: l) h _ List.mem_cons_self
    · intro l h a ha
      exact hm (depth i :: l) h a (List.mem_cons_of_mem _ ha)
    · intro l h
      have hh := hs (depth i :: l) h
      simp only [Declared.cost,List.map_cons,List.sum_cons] at hh
      exact le_sub_iff_add_le'.mpr hh

theorem Feasible.upper (h : Feasible V f F P) (s : Surface V f D)
    (hs : Reset.Schedules m F) (v : E) :
    Smooth (observe v P) ∧ (∀ t, ∑ y, observe v P y t = 1) ∧
      earned P v ≤ factor m * optimum V f F v := by
  obtain ⟨_,_,_,X,hx,ht,hr⟩ := h
  rw [s.info_eq hs v]
  have he := hr.estimate (v := v) s ⟨fun _ => hx,differentiableAt_const _⟩
    (fun _ hl _ hi => hs.le hl hi) (fun _ hl => cost_upper hs hl (allInfo V f D v))
  refine ⟨he.smooth,fun t => ?_,?_⟩
  · simpa only [mass,line,ht,Complex.one_re] using he.total t
  · have hb := he.bound
    change earned P v ≤ qfi (fun _ => X) + X.trace.re * _ at hb
    simpa only [qfi_constant,ht,Complex.one_re,one_mul,zero_add] using hb

end QuantumLearning.StopBridge.Dyadic
end

end Papers.quantum_learning_and_measurement
