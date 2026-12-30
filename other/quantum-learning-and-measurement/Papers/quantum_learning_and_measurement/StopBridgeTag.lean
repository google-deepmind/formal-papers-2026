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

public import Papers.quantum_learning_and_measurement.StopBridgeArchive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Relabeling finite records and scaling entire subtrees

Keeping the full history requires only an injection into a common
record alphabet. Multiplying the incoming unnormalized archive by a
branch weight multiplies all terminal probabilities by the same weight.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω Ψ α β : Type} [Fintype Ω] [Fintype Ψ] [Fintype α] [DecidableEq α]
  {T : Layout E} {P : Ω → E → ℝ} {X : E → Mat α}

/-- `relabel` is given by `∑ i, if f i = j then P i x else 0`. -/
def relabel [DecidableEq Ψ] (f : Ω → Ψ) (P : Ω → E → ℝ) (j : Ψ) (x : E) :=
  ∑ i, if f i = j then P i x else 0

omit [Fintype Ψ] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem relabel_marginal [DecidableEq Ψ] {ι : Type} [Fintype ι] (f : Ω → Ψ)
    (R : ι → Ω → E → ℝ) :
    relabel f (marginal R) = marginal (fun i => relabel f (R i)) := by
  funext j x
  simp only [relabel,marginal]
  rw [sum_comm (f := fun i y => if f y = j then R i y x else 0)]
  exact sum_congr rfl fun y _ => by split <;> simp

variable [DecidableEq Ψ]

omit [Fintype α] in
theorem POVM.relabel {H : Ω → Mat α} (h : POVM H) (f : Ω → Ψ) :
    POVM (fun j => ∑ i, if f i = j then H i else 0) := by
  constructor
  · intro j
    refine posSemidef_sum _ fun i _ => ?_
    split
    · exact h.positive i
    exact PosSemidef.zero
  rw [sum_comm]
  simpa using h.total

theorem Archive.relabel (h : Archive Ω T X P) (f : Ω → Ψ) :
    Archive Ψ T X (relabel f P) := by
  induction h with
  | @measure α _ _ X H hh =>
    have he : StopBridge.relabel f (fun i x => rp (H i) (X x)) =
        fun j x => rp (∑ i, if f i = j then H i else 0) (X x) := by
      funext j x
      rw [StopBridge.relabel,rp_comm,rp_sum]
      exact sum_congr rfl fun i _ => by split <;> simp [rp_comm]
    rw [he]
    exact .measure X (hh.relabel f)
  | process hc _ ih =>
    rw [relabel_marginal]
    exact .process hc ih
  | step hc _ ih =>
    rw [relabel_marginal]
    exact .step hc ih

omit [DecidableEq α] in
theorem Operation.push_scale (C : Operation α β) (r : ℝ) (A : Mat α) :
    C.push (r • A) = r • C.push A := by
  simp only [Operation.push,Matrix.mul_smul,Matrix.smul_mul,smul_sum]

omit [Fintype Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem scale_marginal {ι : Type} [Fintype ι] (r : E → ℝ) (R : ι → Ω → E → ℝ) :
    (fun j x => r x * marginal R j x) = marginal (fun i j x => r x * R i j x) := by
  funext j x
  simp only [marginal,Finset.mul_sum]

theorem Archive.scale (h : Archive Ω T X P) (r : E → ℝ) :
    Archive Ω T (fun x => r x • X x) (fun j x => r x * P j x) := by
  induction h with
  | @measure α _ _ X H hh =>
    have he : (fun i x => r x * rp (H i) (X x)) =
        fun i x => rp (H i) (r x • X x) := by
      funext i x
      rw [rp,rp,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]
    rw [he]
    exact .measure _ hh
  | @process α ι _ _ _ A _ _ C t X P hc _ ih =>
    rw [scale_marginal]
    refine .process hc fun i => ?_
    have he : (C i).push ∘ (fun x => r x • X x) = fun x => r x • (C i).push (X x) :=
      funext fun x => (C i).push_scale _ _
    rw [he]
    exact ih i
  | @step α _ _ b A _ _ C child X P hc _ ih =>
    rw [scale_marginal]
    refine .step hc fun i => ?_
    simp only [smul_kronecker]
    exact ih i

/-- A fresh classical strategy begins with a one-dimensional archive. -/
def Starts (T : Layout E) (P : Ω → E → ℝ) := Archive Ω T (fun _ => (1 : Mat Unit)) P

theorem Starts.physical (h : Starts T P) : Physical T P :=
  ⟨Unit,inferInstance,inferInstance,1,PosSemidef.one,by simp,h⟩

theorem Starts.initial : Starts (.done : Layout E) (fun _ : Unit => fun _ => 1) := by
  have h : POVM (fun _ : Unit => (1 : Mat Unit)) :=
    ⟨fun _ => PosSemidef.one,by simp⟩
  simpa [Starts,rp] using Archive.measure (fun _ : E => (1 : Mat Unit)) h


end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
