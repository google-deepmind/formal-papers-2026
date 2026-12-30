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

public import Papers.quantum_learning_and_measurement.LearnBridgeQuadrature
public import Papers.quantum_learning_and_measurement.LearnBridgeBlockMoment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite measurement and Hermitian statistic, fixed before sampling

For any finite list of directions and transform parameters there is
one finite positive measurement satisfying all scalar moment bounds
on every density matrix. Its statistic estimates t times the true state.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {D : Type*} [Fintype D] [DecidableEq D] {t i : ℕ}
  {Ω : Type} [Fintype Ω] {Q ρ : Mat D} {s : ℝ}

/-- Fields of `Readout` for A finite measurement and Hermitian statistic, fixed before sampling:
`effect`, `report`, `positive`, `total`, `hermitian`. -/
structure Readout (D : Type*) [Fintype D] [DecidableEq D] (t : ℕ)
    (Ω : Type) [Fintype Ω] where
  /-- `Readout.effect` has type `Ω → Mat (Fin t → D)`. -/
  effect : Ω → Mat (Fin t → D)
  /-- `Readout.report` has type `Ω → Mat D`. -/
  report : Ω → Mat D
  /-- `Readout.positive` has type `∀ y, 0 ≤ effect y`. -/
  positive : ∀ y, 0 ≤ effect y
  /-- `Readout.total` has type `∑ y, effect y = 1`. -/
  total : ∑ y, effect y = 1
  /-- `Readout.hermitian` has type `∀ y, IsSelfAdjoint (report y)`. -/
  hermitian : ∀ y, IsSelfAdjoint (report y)

namespace Readout

variable (R : Readout D t Ω)

/-- `prob` is given by `mass (R.effect y) (copies t ρ)`. -/
def prob (ρ : Mat D) (y : Ω) := mass (R.effect y) (copies t ρ)

theorem prob_nonneg (hρ : Mixed ρ) (y : Ω) : 0 ≤ R.prob ρ y :=
  mass_nonneg (R.positive y) (copies_mixed hρ _).1

theorem prob_total (hρ : Mixed ρ) : ∑ y, R.prob ρ y = 1 := by
  unfold prob
  rw [← mass_sum, R.total, mass_one (copies_mixed hρ _)]

/-- `centered` is given by `mass Q (R.report y) - t * mass Q ρ`. -/
def centered (Q ρ : Mat D) (y : Ω) := mass Q (R.report y) - t * mass Q ρ

/-- `MGF` is given by `∑ y, Real.exp (s * R.centered Q ρ y) * R.prob ρ y`. -/
def MGF (Q ρ : Mat D) (s : ℝ) :=
  ∑ y, Real.exp (s * R.centered Q ρ y) * R.prob ρ y

/-- `Controlled` is given by `∀ ρ, Mixed ρ → R.MGF Q ρ s ≤ Real.exp (16 * s ^ 2 * (Real.sqrt t + t
* mass Q ρ))`. -/
def Controlled (Q : Mat D) (s : ℝ) : Prop :=
  ∀ ρ, Mixed ρ → R.MGF Q ρ s ≤ Real.exp (16 * s ^ 2 * (Real.sqrt t + t * mass Q ρ))

end Readout

/-- `corrected` is given by `G - ((i + 1 : ℕ) : ℝ) • (1 : Mat D)`. -/
def corrected (i : ℕ) (G : Mat D) := G - ((i + 1 : ℕ) : ℝ) • (1 : Mat D)

omit [Fintype D] in
theorem corrected_self [Finite D] (i : ℕ) {G : Mat D} (hg : 0 ≤ G) : IsSelfAdjoint (corrected i G)
    := by
  let _ := Fintype.ofFinite D
  exact hg.isSelfAdjoint.sub (IsSelfAdjoint.smul (IsSelfAdjoint.all _) (IsSelfAdjoint.one _))

theorem corrected_mass (i : ℕ) (G : Mat D) (ht : Matrix.trace Q = 1) :
    mass Q (corrected i G) = mass Q G - ((i + 1 : ℕ) : ℝ) := by
  rw [mass_comm, corrected, mass_sub, mass_smul, mass_comm G, mass, mass, one_mul, ht,
    Complex.one_re, mul_one]

theorem scalar_shell {G : Ω → Mat D} {E : Ω → Mat (Fin t → D)}
    (ht : Matrix.trace Q = 1)
    (h : ∑ y, Real.exp (s * mass Q (G y)) • E y =
        ((1 - s)⁻¹ ^ (i + 1)) • (shell D t i * copies t (turn Q (Complex.ofReal ((1 - s)⁻¹))))) :
    ∑ y, Real.exp (s * (mass Q (corrected i (G y)) - t * mass Q ρ)) *
      mass (E y) (copies t ρ) = shellMoment Q ρ t i s := by
  let c := Real.exp (-s * ((i+1 : ℕ) : ℝ)) * Real.exp (-s * t * mass Q ρ)
  calc
    _ = c * mass (∑ y, Real.exp (s * mass Q (G y)) • E y) (copies t ρ) := by
      rw [mass_sum, Finset.mul_sum]
      apply sum_congr rfl
      intro y _
      rw [corrected_mass i _ ht, mass_smul]
      have he : s * (mass Q (G y) - ((i+1 : ℕ) : ℝ) - t * mass Q ρ) =
          -s * ((i+1 : ℕ) : ℝ) + -s * t * mass Q ρ + s * mass Q (G y) := by ring
      rw [he, Real.exp_add, Real.exp_add, mul_assoc]
    _ = _ := by
      rw [h, mass_smul, shellMoment, offset]
      unfold c
      ring

/-- Fields of `Portion` for A finite measurement and Hermitian statistic, fixed before sampling:
`n`, `G`, `E`, `hg`, `he`, `hc`. -/
structure Portion (D : Type*) [Fintype D] [DecidableEq D] (t i : ℕ) where
  /-- `Portion.n` has type `ℕ`. -/
  n : ℕ
  /-- `Portion.G` has type `Fin n → Mat D`. -/
  G : Fin n → Mat D
  /-- `Portion.E` has type `Fin n → Mat (Fin t → D)`. -/
  E : Fin n → Mat (Fin t → D)
  /-- `Portion.hg` has type `∀ y, 0 ≤ G y`. -/
  hg : ∀ y, 0 ≤ G y
  /-- `Portion.he` has type `∀ y, 0 ≤ E y`. -/
  he : ∀ y, 0 ≤ E y
  /-- `Portion.hc` has type `∑ y, E y = shell D t i`. -/
  hc : ∑ y, E y = shell D t i

/-- `Portion.correct` is given by `∀ X, ∑ y, Real.exp (s * (mass Q (corrected i (R.G y)) - t *
mass Q X)) * mass (R.E y) (copies t X) = shellMoment Q X t i s`. -/
def Portion.correct (R : Portion D t i) (Q : Mat D) (s : ℝ) : Prop :=
  ∀ X, ∑ y, Real.exp (s * (mass Q (corrected i (R.G y)) - t * mass Q X)) *
    mass (R.E y) (copies t X) = shellMoment Q X t i s

theorem finite_portion {ι : Type*} [Finite ι] (t i : ℕ) (v : ι → Vec D) (z : ι → ℝ)
    (hv : ∀ j, ‖v j‖ = 1) (hs : ∀ j, |z j| ≤ 1 / 4) :
    ∃ R : Portion D t i, ∀ j, R.correct (ray (v j)) (z j) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨n, G, E, hg, he, hc, hm⟩ :=
    finite_shell t i v z hv (fun j => (abs_le.mp (hs j)).2)
  refine ⟨⟨n, G, E, hg, he, hc⟩, ?_⟩
  intro j X
  have h : Matrix.trace (ray (v j)) = 1 := by rw [ray_trace, hv, Complex.ofReal_one, one_pow]
  exact scalar_shell (G := G) h (hm j)

theorem finite_readout {ι : Type*} [Finite ι] (ht : 0 < t) (v : ι → Vec D) (z : ι → ℝ)
    (hv : ∀ j, ‖v j‖ = 1) (hs : ∀ j, |z j| ≤ 1 / 4) :
    ∃ (Ω : Type) (_ : Fintype Ω) (R : Readout D t Ω),
      ∀ j, R.Controlled (ray (v j)) (z j) := by
  let _ := Fintype.ofFinite ι
  choose A hA using fun i => finite_portion t i v z hv hs
  let Y := Σ i : Fin t, Fin (A i.val).n
  let R : Readout D t Y :=
    { effect := fun y => (A y.1.val).E y.2
      report := fun y => corrected y.1.val ((A y.1.val).G y.2)
      positive := fun y => (A y.1.val).he y.2
      total := by
        rw [Fintype.sum_sigma]
        simp_rw [Portion.hc]
        rw [Fin.sum_univ_eq_sum_range (shell D t), shell_sum D ht]
      hermitian := fun y => corrected_self _ ((A y.1.val).hg y.2) }
  refine ⟨Y, inferInstance, R, ?_⟩
  intro j X hx
  apply le_trans _ (combined_moment ht hx (ray_projection (hv j)) (hs j))
  rw [Readout.MGF, Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range (fun i => shellMoment (ray (v j)) X t i (z j))]
  exact le_of_eq (sum_congr rfl fun i _ => hA i.val j X)


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
