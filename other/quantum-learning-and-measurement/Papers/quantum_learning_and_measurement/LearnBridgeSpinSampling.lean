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

public import Papers.quantum_learning_and_measurement.LearnBridgeFiniteInverse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Explicit independent classical draws along a path of spin gates
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Choice} {M : Bath E a} {f : ℝ → ℝ}

/-- `Path.sample` in explicit independent classical draws along a path of spin gates. -/
def Path.sample (M : Bath E a) : {l r : ℝ} → Path l r → (Q E → ℝ) → Q E → ℝ
  | l, r, .pulse _ j hx, f, v => (lottery j hx).average fun g =>
      f (star (gate j g) (evolve (raw M) l r (gate j g v)))
  | _, _, .append p q, f, v => p.sample M (q.sample M f) v

theorem affine {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : Lottery ι) (L : V →L[ℝ] ℝ) (f : ι → ℝ) (D : ι → V) (b : ℝ)
    (h : ∀ i, 2 * f i - b = L (D i)) :
    2 * p.average f - b = L (p.average D) := by
  rw [p.map]
  simp_rw [← h]
  rw [p.sub, p.constant]
  congr 1
  simp only [Lottery.average, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem iso_sq {U : Op E} (h : ContinuousLinearMap.adjoint U * U = 1) (v : E) :
    ‖U v‖^2 = ‖v‖^2 := by
  have he := expect_effect U 1 v
  rw [effect, mul_one, h, expect_one, expect_one] at he
  exact_mod_cast he.symm

/-- `observable` is given by `(report imag).comp ((z • (expect v).comp (ContinuousLinearMap.apply
ℂ (Op E) D)).restrictScalars ℝ)`. -/
def observable (v : E) (D : Op E) (z : ℂ) (imag : Bool) : Action E →L[ℝ] ℝ :=
  (report imag).comp
    ((z • (expect v).comp (ContinuousLinearMap.apply ℂ (Op E) D)).restrictScalars ℝ)

omit [CompleteSpace E] in
theorem observable_apply (v : E) (D : Op E) (z : ℂ) (imag : Bool) (A : Action E) :
    observable v D z imag A = report imag (z * expect v (A D)) := rfl

/-- `Encodes` is given by `∀ v, 2 * f v - ‖v‖^2 = report imag (z * expect v D)`. -/
def Encodes (imag : Bool) (z : ℂ) (D : Op E) (f : E → ℝ) :=
  ∀ v, 2 * f v - ‖v‖^2 = report imag (z * expect v D)

theorem Path.encode (P : Path l r) (M : Bath E a) {imag : Bool} {z : ℂ} {D : Op (Q E)}
    {h : Q E → ℝ} (hh : Encodes imag z D h) :
    Encodes imag z (P.read M D) (P.sample M h) := by
  induction P generalizing h D with
  | append p q hp hq => exact hp (hq hh)
  | @pulse l r hl j x hx =>
    intro v
    refine affine (V := Action (Q E)) (lottery j hx) (observable v D z imag)
      (fun g => h (star (gate j g) (evolve (raw M) l r (gate j g v))))
      (fun g => channel (dressed M j g) l r) (‖v‖^2) ?_
    intro g
    let U := evolve (dressed M j g) l r
    have hi : ContinuousLinearMap.adjoint U * U = 1 :=
      norm_preserving (dressed_generator M j g) (dressed_skew M j g) hl 1 (by simp)
    rw [observable_apply, channel, toEffect_apply, ContinuousLinearMap.star_eq_adjoint]
    change _ = report imag (z * expect v (effect U D))
    rw [expect_effect, ← hh, iso_sq hi]
    unfold U
    rw [dressed_evolve M j g hl]
    rfl


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
