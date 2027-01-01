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

public import Papers.quantum_learning_and_measurement.StopBridgeRouteCredit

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


namespace Cover
variable (c₀ : M.Cover k h s)
include c₀

theorem nonneg : 0 ≤ s := (c₀ [] (.nil h)).1

theorem permits (hx : (M.choice h).good x) (hg : M.go h x = true) :
    M.fee h ≤ k ∧ 0 ≤ s - M.fee h := by
  have hh := c₀ _ (.last hx hg)
  exact ⟨by simpa only [level_fee] using hh.2 _ List.mem_cons_self,
    by simpa only [spend_cons,spend_nil,add_zero,charge_width,sub_nonneg] using hh.1⟩

theorem next (hx : (M.choice h).good x) (hg : M.go h x = true)
    (hy : (M.record h x).good y) (hc : M.fresh (M.step h x y) = false) :
    M.Cover k (M.step h x y) (s-M.fee h) := by
  intro p hp
  obtain ⟨ht,hh⟩ := c₀ _ (.next hx hg hy hc hp)
  rw [spend_cons,charge_width] at ht
  exact ⟨le_sub_iff_add_le'.mpr ht,fun j hj => hh j (List.mem_cons_of_mem _ hj)⟩

end Cover

/-- Fields of `Stage` for the companion construction: `live`, `credit`, `cover`. -/
structure Stage (M : Loop D H) (root : H) (k : ℕ) (S : ℝ) (h : H) (s : ℝ) : Prop where
  /-- `Stage.live` has type `M.Live root h`. -/
  live : M.Live root h
  /-- `Stage.credit` has type `s ≤ S`. -/
  credit : s ≤ S
  /-- `Stage.cover` has type `M.Cover k h s`. -/
  cover : M.Cover k h s

theorem Cap.initial (ha : M.Cap root k S) (hf : M.fresh root = true) :
    M.Stage root k S root S := ⟨.start,le_rfl,ha root .start hf⟩

theorem Stage.next (hs : M.Stage root k S h s) (ha : M.Cap root k S)
    (hx : (M.choice h).good x) (hg : M.go h x = true) (hy : (M.record h x).good y) :
    M.Stage root k S (M.step h x y) (if M.fresh (M.step h x y) then S else s - M.fee h) := by
  have hl := hs.live.step hx hg hy
  split <;> rename_i hf
  · exact ⟨hl,le_rfl,ha _ hl hf⟩
  exact ⟨hl,(sub_le_self _ (Nat.cast_nonneg _)).trans hs.credit,
    hs.cover.next hx hg hy (Bool.eq_false_iff.mpr hf)⟩

end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
