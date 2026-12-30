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

public import Papers.quantum_learning_and_measurement.StopBridgeDyadPrice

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

variable {depth : Ω → ℕ} {H : ∀ z, Mat (Fin (depth z) → A)}


omit [Fintype Ω] [Nonempty A] in
omit [DecidableEq A] [Fintype A] in
lemma extract [Finite A] (hh : ∀ z, (H z).PosSemidef) :
    ∃ C : ∀ z, Operation (Fin (depth z) → A) Unit, ∀ z, (C z).pull 1 = H z := by
  classical
  let _ := Fintype.ofFinite A
  choose R hr using fun z => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hh z).nonneg
  simp only [star_eq_conjTranspose] at hr
  refine ⟨fun z => Output.extract (fun _ : Unit => R z),fun z => ?_⟩
  have he : Output.pin () = (1 : Mat Unit) := by
    simpa only [Fintype.sum_unique] using (Output.pins (β := Unit)).total
  rw [← he,Output.pull_pin,← hr z]

omit [Nonempty A] in
theorem Readout.realization (h : Readout V depth H) :
    ∃ C : ∀ z, Operation (Fin (depth z) → A) Unit, Valid V depth (β := fun _ => Unit) C ∧
      ∀ Y : ℕ → Mat A, (∀ i, proc V (Y i)) → ∀ z,
        ((C z).push (tape (depth z) Y)).trace = (prob H z Y : ℂ) := by
  obtain ⟨C,he⟩ := extract h.positive
  have ht (Y : ℕ → Mat A) (hy : ∀ i, proc V (Y i)) (z : Ω) :
      ((C z).push (tape (depth z) Y)).trace = (prob H z Y : ℂ) := by
    have hx : (tape (depth z) Y).PosSemidef := tensor_psd _ (fun i => (hy _).1)
    have hr := Complex.nonneg_iff.mp ((C z).push_psd hx).trace_nonneg
    rw [prob,rp,← he z,← Operation.trace_push]
    exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hr.2.symm)).symm
  refine ⟨C,fun Y hy => ?_,ht⟩
  simp only [ht Y hy,← Complex.ofReal_sum,h.normalized Y hy,Complex.ofReal_one]

omit [Nonempty A] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Readout.one_block (h : Readout V depth H) (hf : ∀ x, proc V (f x))
    {F : Set (List ℕ)} (hl : ∀ z, [depth z] ∈ F) :
    Feasible V f F (record H f) := by
  classical
  obtain ⟨C,hc,he⟩ := h.realization
  refine ⟨Unit,inferInstance,inferInstance,1,.one,by simp,?_⟩
  let K (z y : Ω) : Mat (Unit × Unit) := if y = z then 1 else 0
  have hk (z : Ω) : POVM (K z) := by
    refine ⟨fun y => ?_,by simp [K]⟩
    unfold K
    split
    · exact .one
    · exact .zero
  have ha := Stopped.step (V := V) (f := f) (Ω := Ω) (F := F) (X := fun _ => (1:Mat Unit))
    (P := fun z y x => rp (K z y) ((1:Mat Unit) ⊗ₖ output depth C f z x))
    hc (fun z => ⟨[],hl z⟩) (fun z => .measure _ (hl z) (hk z))
  convert ha using 1
  funext y x
  have ht : (output depth C f y x).trace = (record H f y x : ℂ) :=
    he (fun _ => f x) (fun _ => hf x) y
  simp [marginal,rp,K,apply_ite,ite_mul,trace_kronecker,ht]

end QuantumLearning.StopBridge.Dyadic
end

end Papers.quantum_learning_and_measurement
