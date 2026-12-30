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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineMenus

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Necessary trial budgets for line discrimination under adaptive or fixed settings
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

theorem growth_nonneg (A G : ℝ) : 0 ≤ growth A G := by unfold growth; positivity

theorem search (P : Policy (Physical G d) f batches N K)
    (hu : Located u) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i o, f i o ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (gap : ∀ i, δ ≤ K quiet i - K (u i, a) i) :
    Fintype.card I * δ^2 / 4 ≤ N*access d * (movement G*a) := by
  rw [mul_assoc]
  exact P.adaptive hf (mul_nonneg (access_pos d).le (mul_nonneg (movement_nonneg _) ha.1))
    (weak_price d G hu ha) hδ gap

theorem dark_search (P : Policy (Physical G (some B)) f batches N K)
    (hu : Located u) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : 0 < B.b)
    (hf : ∀ i o, f i o ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (gap : ∀ i, δ ≤ K quiet i - K (u i, a) i) :
    Fintype.card I * δ^2 / 4 * B.ρ ≤ N*B.κ * (2*penalty G*a^2) := by
  have hh := penalty_nonneg G
  have hk := B.contrast
  have hr := B.rho_pos hb
  rw [← le_div_iff₀ hr]
  exact (P.adaptive hf (by positivity) (noisy_price G hu ha hb) hδ gap).trans_eq (by ring)

theorem single_pair {f : Unit → O → ℝ} {K : Line → Unit → ℝ}
    (P : Policy (Physical G d) f batches N K)
    (hn : 0 < n) (ha : 0 < a) (hb : a ≤ b) (hm : b ≤ M)
    (hf : ∀ i o, f i o ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (gap : δ ≤ K (n, a) () - K (n, b) ()) :
    a * δ^2 ≤ N*access d * ((b-a)^2 * growth (√M) G) := by
  have h₁ := access_pos d
  have h₂ := growth_nonneg (√M) G
  have hh := P.adaptive hf (by positivity) (known_price d G hn ha hb hm) hδ
    (fun _ => gap)
  rw [Fintype.card_unit,Nat.cast_one,mul_div_assoc' (N:ℝ)] at hh
  rw [le_div_iff₀ ha] at hh
  linarith

theorem multiple_pair (P : Policy (Physical G d) f batches N K) (hr : batches ≤ 1)
    (hu : Located u) (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ b i)
    (hm : ∀ i, b i ≤ M) (hd : ∀ i, b i - a i ≤ ε)
    (hf : ∀ i o, f i o ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (gap : ∀ i, δ ≤ K (u i, a i) i - K (u i, b i) i) :
    (∑ i, a i)*δ^2 ≤ N*access d * (ε^2 * growth (√M) G) := by
  have h₁ := access_pos d
  have h₂ := growth_nonneg (√M) G
  have hh := P.fixed hr hf ha (by positivity) (fixed_price d G hu a b ha hb hm hd) hδ gap
  linarith


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
