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

public import Papers.quantum_learning_and_measurement.StopBridgeNominalMargin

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

theorem Suitable.stability (hs : Suitable C H) (e : ι ↪ Fin p)
    (a : Type) [Fintype a] [DecidableEq a] [Nonempty a] (hm : 2 ≤ m) :
    ∃ U : Set (Jet a (a × n × n) ι), IsOpen U ∧ jet e (desired a m C e H) ∈ U ∧
      ∀ (ω : Type) [Fintype ω] (K : Paths n a (a × n × n) ω m) (budget : ℕ),
        Runs n (a × n × n) budget K → jet e (experiment K e H) ∈ U →
          Fintype.card a * (Fintype.card ι + 1) ≤ budget := by
  cases isEmpty_or_nonempty ι with
  | inr h => exact hs.neighborhood e a hm
  | inl h =>
    let P := attach a C
    let U := {X : Jet a (a × n × n) ι | 1 - evaluation P P X.1 < 1 / (4 * Fintype.card a : ℝ)}
    have hu : IsOpen U := isOpen_lt
      (continuous_const.sub ((continuous_evaluation P P).comp continuous_fst)) continuous_const
    refine ⟨U,hu,?_,?_⟩
    · change 1 - evaluation (attach a C) (attach a C) (desired a m C e H 0) <
        1 / (4 * Fintype.card a : ℝ)
      rw [(hs.target_test e m a).1,sub_self]
      positivity
    intro ω _ K budget hk hK
    rw [show Fintype.card ι = 0 from Fintype.card_eq_zero,zero_add,mul_one]
    apply nominal_threshold hk hm (P:=P) (attach_isometry hs.state)
    simpa only [U,Set.mem_ofPred_eq,jet,experiment,sensor_zero] using hK

/-- A realized quantum output surrounded by an open set of local data
whose entire preimage requires the full worst-case level count. -/
theorem stable_witness (a n : Type) [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype n] [DecidableEq n] [Nonempty n] (p : ℕ) (hm : 2 ≤ m) :
    ∃ (C : Mat n) (H : Fin (active n p) → Mat n)
      (U : Set (Jet a (a × n × n) (Fin (active n p)))),
      Suitable C H ∧ IsOpen U ∧ jet (indices n p) (desired a m C (indices n p) H) ∈ U ∧
      (∃ (ω : Type) (_ : Fintype ω) (K : Paths n a (a × n × n) ω m),
        Runs n (a × n × n) (Fintype.card (a × n × n)) K ∧
        ∀ θ, experiment K (indices n p) H θ = desired a m C (indices n p) H θ) ∧
      ∀ (ω : Type) [Fintype ω] (K : Paths n a (a × n × n) ω m) (budget : ℕ),
        Runs n (a × n × n) budget K → jet (indices n p) (experiment K (indices n p) H) ∈ U →
          levels a n p ≤ budget := by
  obtain ⟨C,H,hs,_,hr,_⟩ := witness a n p hm
  obtain ⟨U,hu,hx,hb⟩ := hs.stability (indices n p) a hm
  refine ⟨C,H,U,hs,hu,hx,hr,?_⟩
  have hl : Fintype.card (Fin (active n p)) + 1 = min (p+1) (Fintype.card n ^ 2) := by
    have hp : 0 < Fintype.card n ^ 2 := pow_pos Fintype.card_pos _
    rw [Fintype.card_fin,active]
    omega
  rw [hl] at hb
  exact hb

end Phase.EchoMemory.Probes
end

end Papers.quantum_learning_and_measurement
