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

public import Papers.quantum_learning_and_measurement.LearnBridgeBarrierInverse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite batch lower bound for identifying a physical Gaussian line
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open Info ProductTest
variable {N k batches : ℕ} {p q δ ε : ℝ} {O : Type}

variable {d : Option BinaryDevice} {B : BinaryDevice}
  {f : I → O → ℝ} {K : Line → I → ℝ}

theorem full_support (G : ℝ) (hb : 0 < B.b) :
    Positive (Physical G (some B)) := by
  intro X hX P hp
  cases hp with
  | read D A => exact positive_bit D A B hb

/-- `infoScale` is given by `B.κ*a * Real.log (1+a/B.ρ)`. -/
def infoScale (a : ℝ) (B : BinaryDevice) := B.κ*a * Real.log (1+a/B.ρ)

theorem info_nonneg (ha : 0 ≤ a) (B : BinaryDevice) : 0 ≤ infoScale a B :=
  mul_nonneg (mul_nonneg B.contrast.le ha)
    (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg ha B.rho_nonneg)))

theorem info_price (G : ℝ) (hu : Located u) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : 0 < B.b) :
    Forward (Physical G (some B)) quiet (fun i => (u i,a))
      (forwardFactor G * infoScale a B) := by
  intro X hX P hp
  cases hp with
  | read D A => exact (forward D A B hu ha hb).trans_eq (by unfold infoScale; ring)

theorem identify [Nonempty I] (P : Policy (Physical G (some B)) f (batches + 1) N K)
    (hu : Located u) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : 0 < B.b)
    (hf : Decoding f) (success : ∀ i, 1 / 2 ≤ K (u i, a) i) :
    depth (batches+1) (Fintype.card I) * Fintype.card I ≤
      137 * (Fintype.card I + N*(forwardFactor G * infoScale a B)) := by
  have hj : 0 < (Fintype.card I : ℝ) := by positivity
  have hc := mul_nonneg (forwardFactor_pos G).le (info_nonneg ha.1 B)
  have ht := P.batch_lower hf (full_support G hb) (info_price G hu ha hb) hc
    (div_nonneg (mul_nonneg (Nat.cast_nonneg N) hc) hj.le)
    (le_of_eq (div_mul_cancel₀ _ hj.ne').symm) success
  refine (mul_le_mul_of_nonneg_right ht hj.le).trans_eq ?_
  rw [mul_assoc (137:ℝ),add_mul,div_mul_cancel₀ _ hj.ne',one_mul]

/-- `baseFactor` is given by `8*movement G + 16*penalty G`. -/
def baseFactor (G : ℝ) := 8*movement G + 16*penalty G

theorem absorb (P : Policy (Physical G (some B)) f batches N K)
    (hu : Located u) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : 0 < B.b)
    (hf : ∀ i o, f i o ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (gap : ∀ i, δ ≤ K quiet i - K (u i, a) i) :
    Fintype.card I * δ^2 ≤ baseFactor G * N * infoScale a B := by
  have hm := movement_nonneg G
  have hp := penalty_nonneg G
  have hi := info_nonneg ha.1 B
  have hr := B.rho_pos hb
  have hk := B.contrast
  have ha' := ha.1
  rcases le_total a B.ρ with h | h
  · have hh := dark_search P hu ha hb hf hδ gap
    have h₁ := mul_le_mul_of_nonneg_left (Info.log_lower_small ha.1 hr h)
      (by positivity : 0 ≤ N*B.κ*(8*penalty G)*a)
    have h₂ : Fintype.card I * δ^2 ≤ N*B.κ*(8*penalty G)*a*(a/B.ρ) := by
      rw [mul_div_assoc',le_div_iff₀ hr]
      linarith only [hh]
    refine (h₂.trans h₁).trans (le_trans
      (le_of_eq (by unfold infoScale; ring : N*B.κ*(8*penalty G)*a*(2*Real.log (1+a/B.ρ)) =
         (16*penalty G)*N*infoScale a B)) ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg _)) hi
  have hh := search P hu ha hf hδ gap
  change Fintype.card I * δ^2 / 4 ≤ N*B.κ * (movement G*a) at hh
  have h₁ := mul_le_mul_of_nonneg_left (Info.log_lower_large hr h)
    (show 0 ≤ 4*N*B.κ*movement G*a by positivity)
  have h₂ := mul_nonneg (show 0 ≤ 16*penalty G*N by positivity) hi
  unfold baseFactor infoScale
  unfold infoScale at h₂
  linarith only [hh,h₁,h₂]


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
