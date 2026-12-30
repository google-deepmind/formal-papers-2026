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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseFactor
public import Papers.quantum_learning_and_measurement.GuardedPhaseProtected
public import Papers.quantum_learning_and_measurement.GuardedPhaseLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
For S5 use three equal calls at visibility 1/2 and compare with the two
endpoints. For S6 all three exposure times and visibilities differ.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.Noise
open GuardedPhase

theorem equal_calls :
    Visibility.J 3 0 = 0 ∧ Visibility.J 3 1 = 9 ∧
    0 < Visibility.formula 3 (1/2) ∧
    IsGreatest (protectedValues (fun _ : Fin 3 => 1/2) (fun _ => 1)) (Visibility.formula 3 (1/2)) ∧
    Visibility.formula 3 (1/2) ≤ Visibility.J 3 (1/2) ∧
    Visibility.J 3 (1/2) ≤ 9/10 ∧ 9/10 ≤ Real.exp 1 * Visibility.formula 3 (1/2) := by
  obtain ⟨hg,hl,hu,hb⟩ := Visibility.visibility (m := 3) (v := 1/2)
    (by norm_num [Valid]) (by decide)
  norm_num at hu hb
  refine ⟨Visibility.zero_limit _,by norm_num [Visibility.perfect],?_,hg,hl,hu,hb⟩
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hb) (Real.exp_pos _).le

/-- `v` is given by `![1/3,1/2,3/4]`. -/
def v : Fin 3 → ℝ := ![1/3,1/2,3/4]
/-- `d` is given by `![1,2,3]`. -/
def d : Fin 3 → ℝ := ![1,2,3]
/-- Abbreviation for `lossRatios v`. -/
abbrev C := lossRatios v

theorem valid (i : Fin 3) : Valid (v i) := by fin_cases i <;> norm_num [Valid,v]
theorem positive (i : Fin 3) : 0 < d i := by fin_cases i <;> norm_num [d]
theorem noisy (i : Fin 3) : 0 < C i := noise_pos (valid i)

theorem unequal_calls :
    IsLeast (certificate d C '' simplex (Fin 3)) (coherentValue d C) ∧
    IsGreatest (protectedValues v d) ((coherentValue d C)^2) ∧
    (coherentValue d C)^2 ≤ unrestricted v d ∧
    unrestricted v d ≤ relaxedValue d C ∧
    relaxedValue d C ≤ finiteFactor 3 * (coherentValue d C)^2 ∧
    finiteFactor 3 ≤ Real.exp 1 := by
  simpa only [Fintype.card_fin] using guarded_phase valid positive

theorem stationary :
    ∃ b ∈ cube (Fin 3), Stationary d C b ∧
      response d C b = coherentValue d C ∧ 0 < coherentValue d C ∧
      ∀ y ∈ cube (Fin 3), response d C y = coherentValue d C → y = b := by
  obtain ⟨p,hp,_,hb,_,he,hg,_⟩ := max_min positive noisy
  have he' : coherentValue d C = certificate d C p := hg.csSup_eq
  have hs := (stationary_iff_max positive noisy hb).mpr
    (fun x hx => (hg.2 ⟨x,hx,rfl⟩).trans_eq he.symm)
  refine ⟨_,hb,hs,he.trans he'.symm,?_,?_⟩
  · rw [he',← he]
    exact div_pos (signal_pos_of_stationary positive hs) (normalizer_pos noisy _)
  intro y hy h
  exact ((equality_iff_unique hp positive noisy hy (by decide)).mp (h.trans he')).1

theorem attained :
    0 < (coherentValue d C)^2 ∧
    ∃ (Z : Fin 3 → Mat Wire) (E : Bool → Mat Q),
      (∀ i, cross channelSpace (Z i)) ∧ (∀ y, (E y).PosSemidef) ∧ ∑ y, E y = 1 ∧
      (∀ y, rp (E y) (state (coherence v Z)) = 1/2) ∧
      (∑ y, if 0 < finalLaw v d Z (E y) 0 then
        deriv (finalLaw v d Z (E y)) 0 ^ 2 / finalLaw v d Z (E y) 0 else 0) =
          (coherentValue d C)^2 := by
  obtain ⟨b,hb,_,he,hp,_⟩ := stationary
  obtain ⟨Z,E,hZ,hE,h1,hm,ha⟩ := protected_realize valid hb d
  exact ⟨sq_pos_of_pos hp,Z,E,hZ,hE,h1,hm,
    (protected_law valid hZ hE d).trans (ha.trans (congrArg (· ^ 2) he))⟩


end QuantumLearning.PaperWitness.Noise
end

end Papers.quantum_learning_and_measurement
