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

public import Papers.quantum_learning_and_measurement.StopBridgeRobust

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.EchoMemory.Probes

variable {n a b ι κ η ω ρ : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ρ] [DecidableEq ρ]
  {s p t u v m : ℕ}
variable {budget : ℕ} {C : Mat n} {H : ι → Mat n} {e : ι ↪ Fin p}
  {K : Paths n a (a × n × n) ω m}

/-- Abbreviation for `Mat (b × a) × (ι → Mat (b × a))`. -/
abbrev Jet (a b ι : Type) := Mat (b × a) × (ι → Mat (b × a))

/-- `jet` is given by `(F 0, fun i => deriv (fun x : ℝ => F (Pi.single (e i) x)) 0)`. -/
def jet (e : ι ↪ Fin p) (F : (Fin p → ℝ) → Mat (b × a)) : Jet a b ι :=
  (F 0, fun i => deriv (fun x : ℝ => F (Pi.single (e i) x)) 0)

omit [DecidableEq a] [DecidableEq b] in
theorem continuous_evaluation (P Q : Matrix b a ℂ) : Continuous (evaluation P Q) := by
  have h : Continuous (fun X : Mat (b × a) => probe P Q X) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem () ()
  exact Complex.continuous_re.comp (h.div_const _)

omit [DecidableEq a] [DecidableEq b] [DecidableEq ι] in
theorem continuous_statistic (P : Matrix b a ℂ) (W : ι → Matrix b a ℂ) :
    Continuous (statistic P W) := by
  unfold statistic
  exact continuous_finsetSum _ fun i _ => (continuous_evaluation _ _).comp (continuous_apply i)

theorem Suitable.neighborhood [Nonempty ι] (hs : Suitable C H) (e : ι ↪ Fin p)
    (a : Type) [Fintype a] [DecidableEq a] [Nonempty a] (hm : 2 ≤ m) :
    ∃ U : Set (Jet a (a × n × n) ι), IsOpen U ∧ jet e (desired a m C e H) ∈ U ∧
      ∀ (ω : Type) [Fintype ω] (K : Paths n a (a × n × n) ω m) (budget : ℕ),
        Runs n (a × n × n) budget K → jet e (experiment K e H) ∈ U →
          Fintype.card a * (Fintype.card ι + 1) ≤ budget := by
  let P := attach a C
  let W := directions a C H
  let ε := 1 / (2048 * (Fintype.card a : ℝ)^2 * Fintype.card ι)
  let δ := (m : ℝ) / (32 * (Fintype.card a : ℝ))
  let V := {X : Jet a (a × n × n) ι | 1 - evaluation P P X.1 < ε}
  let Z := {X : Jet a (a × n × n) ι |
    (m : ℝ) * Fintype.card ι - δ < statistic P W X.2}
  have hv : IsOpen V := isOpen_lt
    (continuous_const.sub ((continuous_evaluation P P).comp continuous_fst)) continuous_const
  have hz : IsOpen Z := isOpen_lt continuous_const
    ((continuous_statistic P W).comp continuous_snd)
  obtain ⟨hp,hw⟩ := hs.target_test e m a
  refine ⟨V ∩ Z,hv.inter hz,⟨?_,?_⟩,?_⟩
  · change 1 - evaluation (attach a C) (attach a C) (desired a m C e H 0) < ε
    rw [hp,sub_self]
    unfold ε
    positivity
  · change (m : ℝ) * Fintype.card ι - δ <
      localScore (attach a C) (directions a C H) e (desired a m C e H)
    rw [hw]
    have hm' : 0 < m := by omega
    exact sub_lt_self _ (by unfold δ; positivity)
  intro ω _ K budget hk h
  exact hs.threshold e hk hm (le_of_lt h.1) h.2

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
