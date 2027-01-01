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

public import Papers.quantum_learning_and_measurement.ResetBridgePortCanon

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}

namespace Compete

open QuantumLearning.CombFactor
open scoped Kronecker

variable {F : ℝ → Mat n} {H K A B U : Mat n} {u : ℂ}
variable {P : List Port} {a : Port} {s r : ℝ}
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {i j : O}

omit [Nonempty n] in
omit [DecidableEq n] in
theorem canon_step {H : Mat (I × n)} (hh : H.PosSemidef)
    (hc : Canon V (traceOut H)) (ho : Fintype.card O ≠ 0) :
    Canon (stepSpace V O I) (dilute O H) := by
  classical
  refine ⟨dilute_psd O hh,?_,?_⟩
  · rw [← foldTrace,fold_dilute ho,← foldTrace,hc.total]
  · rintro D ⟨Z,hz,hf⟩
    rw [trace_mul_comm,dilute,Matrix.smul_mul,trace_smul,trace_carry_mul,hf,
      trace_mul_comm,trace_carry_mul,hc.kill Z hz,smul_zero]

omit [Nonempty n] in
omit [DecidableEq n] in
theorem Canon.dilute_step (hh : Canon V H)
    (hi : Fintype.card I ≠ 0) (ho : Fintype.card O ≠ 0) :
    Canon (stepSpace V O I) (dilute O (dilute I H)) := by
  classical
  exact canon_step (dilute_psd I hh.positive) (by rw [fold_dilute hi];exact hh) ho

omit [Nonempty n] [Fintype n] [Fintype I] in
theorem full_fold {X : Mat (O × I × n)} (hp : X.PosSemidef)
    (hf : traceOut X = (Fintype.card O : ℂ) • (1 : Mat (I × n))) :
    proc (stepSpace V O I) X := by
  refine ⟨hp,0,V.zero_mem,?_⟩
  rw [foldSub,hf,traceOut_one,sub_self,carry_zero]

omit [Nonempty n] in
omit [Fintype n] in
theorem carry_step [Finite n] (hx : proc V X) (I O : Type) [Finite I] [Fintype O]
    [DecidableEq I] [DecidableEq O] :
    proc (stepSpace V O I) (carry O (carry I X)) := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite n
  refine ⟨liftPSD (liftPSD hx.1), (Fintype.card O : ℝ) • (X-1), V.smul_mem _ hx.2, ?_⟩
  rw [foldSub,foldCarry,traceOut_one,← Complex.coe_smul,Complex.ofReal_natCast,carry_smul,
    ← smul_sub]
  congr 1
  rw [← carry_one I n]
  ext ⟨a,i⟩ ⟨b,j⟩
  exact (mul_sub ((1 : Mat I) a b) (X i j) ((1 : Mat n) i j)).symm

omit [Nonempty n] in
theorem send_valid {A B U : Mat (I × n)} (h : Tracks A B U) (d : i ≠ j) (t : ℝ) :
    proc (stepSpace V O I) (send i j B U t) :=
  full_fold ((h.pulse_psd i j (turn_unit _)).smul (by positivity)) (send_fold d B U t)

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
