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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownLottery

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
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}




namespace Sequential
variable {f : ℕ → Ledger} {H : Type} {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Loop
variable {M : Loop D H} {root h : H} {x : (M.choice h).X}
  {y : (M.record h x).X} {P : M.State h} {cuts : List ℕ} {b k L : ℕ} {Q : ℝ}

open Phase.Certification.Finite
variable {T₁ V₁ : Mat D} {T₂ : Mat B} {K₁ : Fin n → Mat (D × D)}

namespace Known
variable {T V W : Mat D} {A B : Mat (D × D) → Prop} {l : Limit} {perfect : Bool}

open Build
variable {w₀ : Option ℕ}

variable {M : Set ℝ}

variable {U : Test T H} {R₀ : ℝ≥0∞}

open Build.Coin


/-- `Violates` in the companion construction. -/
def Violates (T : Mat D) (ε c : ℝ) :=
  ∃ (H : Type) (U : Test T H) (η : ℝ), U.By (size ε) ∧ U.Correct (noise T ε) 1 η ∧
    U.expected ≠ ∞ ∧ 1 ≤ U.expected.toReal ∧ U.expected.toReal ≤ 2 ∧
    0 < η ∧ η < 1 ∧ ε / (3504386 * dim D) ≤ 1 - η ∧
    c * (U.expected.toReal ^ 2 * ε^2 / dim D) < -log η

theorem counter (ht : Tᴴ * T = 1) (hd : 2 ≤ Fintype.card D)
    (he : 0 < ε) (he' : ε ≤ 1) (hc : 0 ≤ c) (hx : ε * c < 1 / 14017544) :
    Violates T ε c := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have hd₀ : 1 ≤ dim D := by unfold dim;exact_mod_cast (show 1 ≤ Fintype.card D by omega)
  have hd' : 0 < dim D := dim_pos
  obtain ⟨P,H,U,_,⟨hn,hf,hm,_⟩,hl,hu⟩ := lottery ht hd he he'
  have hη : 0 < 1 - ε / (3504386 * dim D) :=
    sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  refine ⟨H,U,_,hn,hf,?_⟩
  rw [hm,ENNReal.toReal_ofReal (zero_le_one.trans hl)]
  exact ⟨ENNReal.ofReal_ne_top,hl,hu,hη,sub_lt_self _ (by positivity),by linarith,
    (strict_gap hd' he he' hc hx).trans_le (by linarith only [log_le_sub_one_of_pos hη])⟩

theorem coin (hc : 0 ≤ c) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (D : Type) [Fintype D] [DecidableEq D] (T : Mat D),
      Tᴴ * T = 1 → 2 ≤ Fintype.card D → Violates T ε c := by
  have hu : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * c < 1 / 14017544 :=
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const c).eventually_lt_const
      (by norm_num : (0:ℝ) * c < 1 / 14017544)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
    hu] with ε he he' h D _ _ T ht hd
  exact counter ht hd he he'.le hc h

end Known
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
