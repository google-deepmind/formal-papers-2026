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

public import Papers.quantum_learning_and_measurement.ReceiverSkyCatalogDecision
public import Papers.quantum_learning_and_measurement.ReceiverSkySharesStatic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A point-source projection, standard distance scaling and observational degeneracy
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- An adopted numerical length unit. One astronomical unit is exact in metres. -/
def metreAU : ℝ := 149597870700
/-- `metrePC` is given by `648000 * metreAU / π`. -/
def metrePC : ℝ := 648000 * metreAU / π
/-- `metreMpc` is given by `10^6 * metrePC`. -/
def metreMpc : ℝ := 10^6 * metrePC
/-- `gmSun` is given by `132712440041279419000`. -/
def gmSun : ℝ := 132712440041279419000

/-- `strength` is given by `gmSun * m / d^3`. -/
def strength (m d : ℝ) := gmSun * m / d^3
/-- `source` is given by `tideOf (strength m d) z`. -/
def source (m d : ℝ) (z : ℂ) := tideOf (strength m d) z
/-- `favorable` is given by `(3/2) * strength m d`. -/
def favorable (m d : ℝ) := (3/2) * strength m d

theorem source_norm {m d : ℝ} (hm : 0 ≤ m) (hd : 0 < d) (z : ℂ) :
    ‖source m d z‖ = favorable m d * ‖z‖^2 := by
  have h : 0 ≤ 3*strength m d/2 := by unfold strength gmSun; positivity
  rw [source,tideOf,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
  unfold favorable
  ring

theorem distance_scaling (m d k : ℝ) (hk : 0 < k) (z : ℂ) :
    source (k^3 * m) (k*d) z = source m d z ∧
    source m (2*d) z = (8:ℂ)⁻¹ * source m d z ∧
    source m (10*d) z = (1000:ℂ)⁻¹ * source m d z := by
  have ha : strength (k^3*m) (k*d) = strength m d := by
    rw [strength,strength,mul_pow,mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero 3 hk.ne')]
  rw [source,ha]
  refine ⟨rfl,?_,?_⟩ <;> unfold source tideOf strength <;> push_cast <;> ring

theorem twin_sources (m d : ℝ) (z : ℂ) :
    source m d (-z) = source m d z ∧
    source m d z + source m d (Complex.I*z) = 0 ∧
    source m d z + source m d (-z) = 2 * source m d z := by
  exact ⟨by simp [source,tideOf],(rotated_pair _ _).2⟩

/-- The two directions are at right angles to each other within the plane.
The catalog has positive mass and the same two distances in each case. -/
theorem same_inventory {m d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    let A := source m d 1 + source m d Complex.I
    let B := source m d 1 + source m d (-1)
    A = 0 ∧ ‖B‖ = 2*favorable m d ∧
    (∃ p, 1/2 < p ∧ achievable A B ⊥ p) ∧
    ∀ p, achievable A B constantSky p ↔ p ≤ 1/2 := by
  intro A B
  have ha : A = 0 := by simpa only [mul_one] using (twin_sources m d 1).2.1
  have hb : ‖B‖ = 2*favorable m d := by
    unfold B
    rw [(twin_sources m d 1).2.2,norm_mul,source_norm hm.le hd]
    norm_num
  have hu : 0 < favorable m d := by unfold favorable strength gmSun; positivity
  have hh : A ≠ B := by
    intro he
    rw [← he,ha,norm_zero] at hb
    linarith
  exact ⟨ha,hb,(distinguishable A B).mpr hh,fun p => (catalog_odds A B p).2⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
