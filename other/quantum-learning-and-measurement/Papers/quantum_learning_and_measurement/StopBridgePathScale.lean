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

public import Papers.quantum_learning_and_measurement.StopBridgePathUnrestricted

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

namespace Experiment
open Build
variable {U : Experiment D H} {perfect : Bool} {R₀ : ℝ≥0∞}

variable {l : Limit} {M : Set ℝ}

open Phase.Certification.Finite
open Engine.Machine

namespace Path

variable {P : Family D}


theorem sandwich {E₀ : Set ℝ} (he : exp (-c) ∈ M) (h : M ⊆ E₀)
    (hp : 0 < sInf E₀) (hh : -log (sInf E₀) ≤ p) :
    0 < sInf M ∧ c ≤ -log (sInf M) ∧ -log (sInf M) ≤ p := by
  have hb : BddBelow E₀ := by
    by_contra hn
    exact hp.ne' (Real.sInf_of_not_bddBelow hn)
  have hu : sInf E₀ ≤ sInf M := le_csInf ⟨_,he⟩ (fun _ hx => csInf_le hb (h hx))
  exact ⟨hp.trans_le hu,Build.Product.lower_log he (hp.trans_le hu),
    (neg_le_neg (log_le_log hp hu)).trans hh⟩

theorem broad_scale [Nonempty D] {E₀ : Set ℝ} (ha : ∀ J, A' J → ChannelFault D ε J)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (h₁ : errors A' n (registers D (Fintype.card D + 1)) ⊆ M)
    (h₂ : M ⊆ E₀)
    (h₃ : Build.Product.range (Short.scale (Fintype.card D) n ε) (sInf E₀)) :
    Build.Product.range (Short.scale (Fintype.card D) n ε) (sInf M) :=
  sandwich (h₁ (unrestricted ha hn he he')) h₂ h₃.1 h₃.2.2

/-- `Each` in the companion construction. -/
def Each (A : Mat (D × D) → Prop) (E₀ : Set ℝ) (n : ℕ) (ε : ℝ) :=
  let x := Short.scale (Fintype.card D) n ε
  Build.Product.range x (sInf (errors A n (registers D (Fintype.card D + 1)))) ∧
  Build.Product.range x (sInf (errors A n (all D))) ∧
  Build.Product.range x (sInf E₀)

theorem each [Nonempty D] {E₀ : Set ℝ} (ha : ∀ J, A' J → ChannelFault D ε J)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (h : errors A' n (all D) ⊆ E₀)
    (hh : Build.Product.range (Short.scale (Fintype.card D) n ε) (sInf E₀)) :
    Each A' E₀ n ε :=
  ⟨broad_scale ha hn he he' (Set.Subset.refl _) (errors_all.trans h) hh,
    broad_scale ha hn he he' errors_all h hh,hh⟩

theorem channel_scale (hd : 2 ≤ Fintype.card D) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    Each (ChannelFault D ε) (Noise.misses D n ε) n ε := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  exact each (fun _ h => h) hn he he' ((all_risk physical_channels).trans
    Build.Product.channel_subset) (Build.Product.every_channel hd hn he he')

theorem unitary_scale (ho : ordinary D ε) (hn : 0 < n) :
    Each (UnitFault D ε) (Short.misses D n ε) n ε := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by have := ho.1;omega)
  exact each Build.unit_fault hn ho.2.1 ho.2.2.1 ((all_risk physical_gates).trans
    Build.Product.unitary_subset) (Build.Product.every_unitary ho hn)

end Path
end Experiment
end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
