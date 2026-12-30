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

public import Papers.quantum_learning_and_measurement.CombFactorFeasible
public import Papers.quantum_learning_and_measurement.PhaseStrategy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From normalized positive tests to physical tester isometries

We use the same port convention for both constructions. The process matrix
in the affine slice through the identity is the ordinary Choi matrix times
the product of all output dimensions. Tester matrices scale inversely.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {A B : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]

omit [DecidableEq A] [DecidableEq B] in
theorem foldTrace (Y : Matrix (B × A) (B × A) ℂ) :
    trace (traceOut Y) = trace Y := by
  classical
  rw [← Matrix.one_mul (traceOut Y), ← trace_carry_mul, carry_one, Matrix.one_mul]

omit [Fintype A] [DecidableEq A] in
theorem foldCarry (K : Matrix A A ℂ) :
    traceOut (carry B K) = (Fintype.card B : ℂ) • K := by
  ext i j
  simp [traceOut, carry]

omit [DecidableEq A] [DecidableEq B] [Fintype A] in
theorem foldPSD [Finite A] {Y : Matrix (B × A) (B × A) ℂ} (hy : Y.PosSemidef) :
    (traceOut Y).PosSemidef := by
  classical
  let _ := Fintype.ofFinite A
  obtain ⟨D,rfl⟩ := constant_square hy
  rw [← regroup_gram]
  exact posSemidef_self_mul_conjTranspose _

omit [DecidableEq A] [Fintype A] [Fintype B] in
theorem liftPSD [Finite A] [Finite B] {K : Matrix A A ℂ} (hk : K.PosSemidef) :
    (carry B K).PosSemidef := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  obtain ⟨D,rfl⟩ := constant_square hk
  rw [← carry_mul, ← carry_adjoint]
  exact posSemidef_self_mul_conjTranspose _

omit [DecidableEq B] [Fintype A] [DecidableEq A] in
theorem foldSub (Y Z : Matrix (B × A) (B × A) ℂ) :
    traceOut (Y - Z) = traceOut Y - traceOut Z := by
  ext
  simp [traceOut, Finset.sum_sub_distrib]

/-- `stepSpace` in from normalized positive tests to physical tester isometries. -/
def stepSpace (W : Submodule ℝ (Phase.Mat A)) (B I : Type) [Fintype B] [DecidableEq I] :
    Submodule ℝ (Phase.Mat (B × I × A)) where
  carrier := {Y | ∃ Z ∈ W, traceOut Y = carry I Z}
  zero_mem' := by
    refine ⟨0,W.zero_mem,?_⟩
    ext
    simp [traceOut,carry]
  add_mem' := by
    rintro X Y ⟨Z,hz,hx⟩ ⟨U,hu,hy⟩
    refine ⟨Z + U,W.add_mem hz hu,?_⟩
    rw [carry, kronecker_add]
    change traceOut (X + Y) = carry I Z + carry I U
    rw [← hx, ← hy]
    ext
    simp [traceOut, Finset.sum_add_distrib]
  smul_mem' := by
    rintro c X ⟨Y,hy,hx⟩
    refine ⟨c • Y,W.smul_mem c hy,?_⟩
    rw [← Complex.coe_smul, ← Complex.coe_smul, traceOut_smul, carry_smul, hx]

/-- `portSpace` in from normalized positive tests to physical tester isometries. -/
def portSpace : (P : List Port) → Submodule ℝ (Phase.Mat (history P))
  | [] => ⊥
  | p :: P => stepSpace (portSpace P) p.output p.input

theorem portSpace_trace (P : List Port) (X : Sq P ℂ) (hx : X ∈ portSpace P) :
    X.trace = 0 := by
  induction P with
  | nil =>
    rw [portSpace, Submodule.mem_bot] at hx
    rw [hx, trace_zero]
  | cons p P ih =>
    obtain ⟨Y,hy,h⟩ := hx
    change trace (X : Matrix (p.output × p.input × history P) _ ℂ) = 0
    rw [← foldTrace, h, ← foldTrace, foldCarry, trace_smul, ih Y hy, smul_zero]

theorem portSpace_traceless (P : List Port) : Phase.traceless (portSpace P) :=
  fun X hx => by rw [portSpace_trace P X hx, Complex.zero_re]

variable {n : Type} [Fintype n] [DecidableEq n]

theorem tester_annihilates {V : Submodule ℝ (Phase.Mat n)} {F H : Phase.Mat n}
    (hf : Phase.tester V F) (hh : H.IsHermitian) (hv : H ∈ V) :
    trace (H * F) = 0 := by
  let t : ℝ := ‖H‖ + 1
  have ht : 0 < t := by unfold t; positivity
  have h := IsSelfAdjoint.neg_algebraMap_norm_le_self H hh
  rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff, sub_neg_eq_add] at h
  have h' : (H + t • (1 : Phase.Mat n)).PosSemidef := by
    unfold t
    rw [add_smul,one_smul,← add_assoc]
    exact h.add PosSemidef.one
  have hx := h'.smul (inv_pos.mpr ht).le
  rw [smul_add,inv_smul_smul₀ ht.ne', add_comm] at hx
  have hp := hf.2 _ ⟨hx, by rw [add_sub_cancel_left]; exact V.smul_mem _ hv⟩
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, trace_add, trace_smul, hf.trace,
    add_eq_left] at hp
  exact (smul_eq_zero.mp hp).resolve_left (inv_ne_zero ht.ne')


/-- Positivity on the output kernel forces a tester to ignore the last output. -/
theorem portTester_last {p : Port} {P : List Port}
    {F : Matrix (p.output × p.input × history P) (p.output × p.input × history P) ℂ}
    (ho : Fintype.card p.output ≠ 0)
    (hf : Phase.tester (portSpace (p :: P)) F) :
    F = carry p.output ((Fintype.card p.output : ℂ)⁻¹ • traceOut F) := by
  let K := (Fintype.card p.output : ℂ)⁻¹ • traceOut F
  let H := F - carry p.output K
  have hn : (Fintype.card p.output : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ho
  have hk : K.PosSemidef :=
    (foldPSD hf.1).smul (show 0 ≤ (Fintype.card p.output : ℂ)⁻¹ by positivity)
  have hh : H.IsHermitian := hf.1.isHermitian.sub (liftPSD hk).isHermitian
  have he : traceOut H = 0 := by
    unfold H K
    rw [foldSub,foldCarry,smul_inv_smul₀ hn,sub_self]
  have hv : H ∈ portSpace (p :: P) := by
    refine ⟨0,Submodule.zero_mem _,?_⟩
    rw [he]
    ext
    simp [carry]
  have h1 := tester_annihilates hf hh hv
  suffices H = 0 from sub_eq_zero.mp this
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [hh.eq, show H * H = H * F - H * carry p.output K from Matrix.mul_sub _ _ _,
    trace_sub, h1, trace_mul_comm, trace_carry_mul, he, Matrix.mul_zero, trace_zero, sub_zero]

/-- Feed a fresh maximally mixed output to the last tester turn. -/
theorem portTester_prefix {p : Port} {P : List Port}
    {F : Matrix (p.output × p.input × history P) (p.output × p.input × history P) ℂ}
    (hf : Phase.tester (portSpace (p :: P)) F) :
    Phase.tester (portSpace P) (traceOut (traceOut F)) := by
  refine ⟨foldPSD (foldPSD hf.1), fun X hx => ?_⟩
  rw [← trace_carry_mul, ← trace_carry_mul]
  refine hf.2 _ ⟨liftPSD (liftPSD hx.1),?_⟩
  refine ⟨(Fintype.card p.output : ℝ) • (X - 1), (portSpace P).smul_mem _ hx.2, ?_⟩
  rw [foldSub, foldCarry, traceOut_one, ← Complex.coe_smul, Complex.ofReal_natCast, carry_smul,
    ← smul_sub]
  congr 1
  rw [← carry_one p.input (history P)]
  ext ⟨a,i⟩ ⟨b,j⟩
  exact (mul_sub ((1 : Phase.Mat p.input) a b) (X i j) ((1 : Phase.Mat (history P)) i j)).symm


variable {P : List Port}

theorem portTester_feasible {F : Sq P ℂ}
    (ho : outputDim P ≠ 0) (hf : Phase.tester (portSpace P) F) :
    Feasible P ((outputDim P : ℂ) • F) := by
  induction P with
  | nil =>
    have h := hf.trace
    change trace (F : Matrix Unit Unit ℂ) = 1 at h
    simp [trace] at h
    rw [Feasible]
    change _ = (1 : Matrix Unit Unit ℂ)
    ext i j
    cases i
    cases j
    simp [outputDim, h]
  | cons p P ih =>
    change Fintype.card p.output * outputDim P ≠ 0 at ho
    obtain ⟨hb,hp⟩ := mul_ne_zero_iff.mp ho
    let G := (traceOut (F : Matrix (p.output × p.input × history P) _ ℂ))
    have hg : G.PosSemidef := foldPSD hf.1
    refine ⟨(outputDim P : ℂ) • G,hg.smul (by positivity),?_,?_⟩
    · change ((Fintype.card p.output * outputDim P : ℕ) : ℂ) • F = _
      rw [Nat.cast_mul,mul_comm, mul_smul, carry_smul]
      have he : F = carry p.output ((Fintype.card p.output : ℂ)⁻¹ • G) :=
        portTester_last hb hf
      rw [he,carry_smul,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hb)]
    · rw [traceOut_smul]
      exact ih hp (portTester_prefix hf)

theorem portTester_realized {F : Sq P ℂ} (ha : inputDim P ≠ 0)
    (ho : outputDim P ≠ 0) (hf : Phase.tester (portSpace P) F) :
    ∃ t : Tester P (history P), t.F = (outputDim P : ℂ) • F :=
  feasible_tester ha (portTester_feasible ho hf)

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
