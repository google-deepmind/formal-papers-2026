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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewCharge

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge
open Precision Dyadic

variable {A Ω : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}
open Declared
variable {B : Type} [Fintype B] [DecidableEq B] {X : E → Mat B}
  {P : Ω → E → ℝ} {L : Set (List ℕ)}

/-- `coefficient` is given by `6 * (allInfo V f D v b / b)`. -/
def coefficient (V : Submodule ℝ (Mat A)) (f : E → Mat A) (D : E →L[ℝ] Mat A)
    (v : E) (b : ℕ) := 6 * (allInfo V f D v b / b)

lemma coefficient_nonneg (s : Surface V f D) (v : E) (b : ℕ) :
    0 ≤ coefficient V f D v b :=
  mul_nonneg (by norm_num) (div_nonneg (J_nonneg s v b) (Nat.cast_nonneg _))

theorem assess (h : Stopped V f Ω L X P) (s : Surface V f D)
    (hx : Regular (line v X)) (hs : Schedules m L) (hb : 0 < b) :
    Assessment v X P (coefficient V f D v b * price m b L) := by
  have hn := coefficient_nonneg s v b
  induction h generalizing m with
  | measure _ _ hh =>
    have ht := Estimate.terminal hh hx
    refine ⟨ht.smooth,ht.total,ht.bound.trans ?_⟩
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_nonneg hn (price_nonneg _ _ _)) (hx.mass_nonneg 0)) _
  | @process α ι _ _ _ β _ _ C L X P hc _ ih =>
    have ha := fun i => ih i ((C i).regular hx) hs
    have hr := fun i => (ha i).smooth
    refine ⟨merge_smooth hr,fun t => ?_,(merge_information hr).trans ?_⟩
    · change ∑ y, ∑ i, observe v (P i) y t = _
      rw [sum_comm]
      exact (sum_congr rfl fun i _ => (ha i).total t).trans (hc.mass_preserved (line v X) t)
    · refine (sum_le_sum fun i _ => (ha i).bound).trans ?_
      rw [sum_add_distrib,← Finset.sum_mul]
      exact add_le_add (hc.processing hx) (le_of_eq (congrArg
        (· * (coefficient V f D v b * price m b L)) (hc.mass_preserved (line v X) 0)))
  | @step α ι _ _ _ β _ _ depth C L X P hc hl _ ih =>
    have hpm := fun i => permitted hs (hl i)
    have hq := quantum hc s v (fun i => (hpm i).1) (fun i => (hpm i).2.1) hb
    have hp := charge hs (masses_nonneg (C := C) s v) (hc.total s v 0) hl b
    refine Dyadic.advance hx (output_regular s v (C := C)) (hc.total s v)
      (fun i => debit m b L (depth i)) (hq.trans (mul_le_mul_of_nonneg_left hp hn)) ?_
    intro i
    rw [debit,sub_sub_cancel]
    exact ih i (hx.product (output_regular s v i (C := C))) (hpm i).2.2

theorem upper (h : Feasible V f L P) (s : Surface V f D)
    (hs : Schedules m L) (v : E) (hb : 0 < b) :
    Smooth (observe v P) ∧ (∀ t, ∑ y, observe v P y t = 1) ∧
      earned P v ≤ coefficient V f D v b * price m b L := by
  obtain ⟨_,_,_,X,hx,ht,hr⟩ := h
  have he := assess hr s (v := v) ⟨fun _ => hx,differentiableAt_const _⟩ hs hb
  refine ⟨he.smooth,fun t => ?_,?_⟩
  · simpa only [mass,StopBridge.line,ht,Complex.one_re] using he.total t
  · have hu := he.bound
    change earned P v ≤ qfi (fun _ => X) + X.trace.re * _ at hu
    simpa only [qfi_constant,ht,Complex.one_re,_root_.one_mul,zero_add] using hu

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
