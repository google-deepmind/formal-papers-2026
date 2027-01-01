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

public import Papers.quantum_learning_and_measurement.StopBridgeCoinLottery

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}

variable {P R : Mat (D × D) → ℝ}

open Phase.Certification.Finite
variable {A : Type} [Fintype A] [DecidableEq A] {r₀ : Ket D} {V₀ : Matrix D A ℂ}
  {K : I → Mat D} {o : Aux D → Lab A} {ρ : Mat (Lab A)}

variable {A' : Mat (D × D) → Prop} {M : Set ℝ} {v₀ u₀ : ℝ}

variable {perfect : Bool}

namespace Coin
variable {R₀ : Run D X} {T₀ : X → ℝ}


/-- `size` is given by `⌈1/ε⌉₊`. -/
def size (ε : ℝ) := ⌈1/ε⌉₊

theorem ceil_bounds (he : 0 < ε) (he' : ε ≤ 1) :
    0 < size ε ∧ 1 ≤ size ε * ε ∧ ε * size ε ≤ 2 := by
  have hp : 0 < 1/ε := by positivity
  have hc := (div_le_iff₀ he).mp (Nat.le_ceil (1/ε))
  have hu := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hp.le).le he.le
  rw [add_mul,div_mul_cancel₀ _ he.ne',one_mul] at hu
  exact ⟨Nat.ceil_pos.mpr hp,hc,by unfold size;linarith⟩

/-- `gain` is given by `min ((n:ℝ)*ε/d) ((n:ℝ)^2*ε^2/d) / 1752193`. -/
def gain (n : ℕ) (d ε : ℝ) := min ((n:ℝ)*ε/d) ((n:ℝ)^2*ε^2/d) / 1752193

theorem gain_lower (hd : 0 < d) (hn : 1 ≤ n * ε) :
    1 / (1752193 * d) ≤ gain n d ε := by
  rw [gain,mul_comm (1752193:ℝ) d,← div_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact le_min (div_le_div_of_nonneg_right hn hd.le)
    (div_le_div_of_nonneg_right (by rw [← mul_pow];nlinarith) hd.le)

theorem reject_exp (hx : 0 ≤ d) (hx' : d ≤ 1) :
    d / 2 ≤ 1 - exp (-d) := by
  have he : 0 < d + 1 := by linarith
  have hh := one_div_le_one_div_of_le he (add_one_le_exp d)
  rw [exp_neg,← one_div]
  have hu : 1/(d+1) ≤ 1-d/2 := by rw [div_le_iff₀ he];nlinarith
  linarith

theorem gain_reject (hd : 1 ≤ d) (hn : 1 ≤ n * ε) (hp : p ≤ exp (-gain n d ε)) :
    1 / (3504386*d) ≤ 1 - p := by
  have hd₀ : 0 < d := by linarith
  have hx : 1 / (1752193*d) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hr := reject_exp (by positivity) hx
  have hh := (hp.trans (exp_le_exp.mpr (neg_le_neg (gain_lower hd₀ hn))))
  rw [div_div,show 1752193*d*2 = 3504386*d by ring] at hr
  exact hr.trans (sub_le_sub_left hh _)

theorem gain_mix (hd : 1 ≤ d) (he : 0 < ε) (he' : ε ≤ 1)
    (hp : p ≤ exp (-gain (size ε) d ε)) :
    ε / (3504386*d) ≤ 1 - ((1-ε)+ε*p) := by
  have h := mul_le_mul_of_nonneg_left (gain_reject hd (ceil_bounds he he').2.1 hp) he.le
  rw [← mul_div_assoc,mul_one] at h
  linarith

end Coin
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
