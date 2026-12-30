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

public import Papers.quantum_learning_and_measurement.StopBridgeFlagStep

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


/-- `keep` is given by `X.trace.re - rp (minusEffect (Sum.inl ()) (Sum.inr i)) X`. -/
def keep (i : A) (X : Mat (Lab A)) :=
  X.trace.re - rp (minusEffect (Sum.inl ()) (Sum.inr i)) X

/-- `sequence` is given by `keep i ((advance r V i J)^[n] X)`. -/
def sequence (r : Ket D) (V : Matrix D A ℂ) (i : A) (n : ℕ) (J : Mat (D × D))
    (X : Mat (Lab A)) := keep i ((advance r V i J)^[n] X)

theorem prepend [Nonempty D] (hr : ‖r₀‖ = 1) (hv : V₀ᴴ * V₀ = 1) (i : A)
    (hc : fresh = true ∨ 2 ≤ Fintype.card (Lab A))
    (hb : fresh = true ∨ Fintype.card (Lab A) ≤ b)
    (hk : edge (Lab A) D fresh ≤ k)
    (hs : 0 ≤ S - edge (Lab A) D fresh) (hq : 0 ≤ Q - fee (Lab A) fresh)
    (h : Single b k false (S - edge (Lab A) D fresh) (Q - fee (Lab A) fresh)
      n (sequence r₀ V₀ i n)) : Single b k fresh S Q (n+1) (sequence r₀ V₀ i (n+1)) := by
  have hu := Single.through hs hq (readout_complete hr hv (resets D i)) h
  refine (Single.call inferInstance hc hb hk (prepare_iso hr hv) hu).congr ?_
  intro J _ X
  simp only [sequence,Function.iterate_succ_apply]
  rfl

theorem coherent_tail [Nonempty D] (hr : ‖r₀‖ = 1) (hv : V₀ᴴ * V₀ = 1)
    (hk : Fintype.card A = k) (i : A) (n : ℕ) :
    Single (k+1) k false (runPrice k n) (runPrice (bits (k+1)) n) n (sequence r₀ V₀ i n) := by
  have ha : Nonempty A := ⟨i⟩
  induction n with
  | zero =>
    obtain ⟨hl,hu⟩ := sign_effect (by simp : (Sum.inl () : Lab A) ≠ Sum.inr i)
    exact Single.inverse (by simp [runPrice]) (by simp [runPrice]) hl hu
  | succ n ih =>
    obtain ⟨hc,he,hq⟩ := lab_cut (D := D) hk
    obtain ⟨hs,hs'⟩ := runPrice_pay (Nat.cast_nonneg k) n (Nat.cast_le.mpr he)
    obtain ⟨hu,hu'⟩ := runPrice_pay (bits_nonneg (k+1)) n hq.le
    exact prepend hr hv i (.inr hc) (.inr (by rw [lab_levels,hk])) he hs hu
      (ih.raise le_rfl hs' hu' le_rfl)

theorem coherent_start [Nonempty D] (hr : ‖r₀‖ = 1) (hv : V₀ᴴ * V₀ = 1)
    (hk : Fintype.card A = k) (i : A) (n : ℕ) :
    Single (k+1) k true (runPrice k n) (runPrice (bits (k+1)) n) (n+1)
      (sequence r₀ V₀ i (n+1)) := by
  refine prepend hr hv i (.inl rfl) (.inl rfl) (by simp [edge]) ?_ ?_ ?_
  · simpa only [edge,ite_true,Nat.cast_zero,sub_zero] using runPrice_nonneg (Nat.cast_nonneg k) n
  · simpa only [fee,ite_true,sub_zero] using runPrice_nonneg (bits_nonneg (k+1)) n
  · simpa only [edge,fee,ite_true,Nat.cast_zero,sub_zero] using coherent_tail hr hv hk i n

end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
