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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineChoices

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact reduction of adaptive, arbitrary classical detector records on any finite menu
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

open Bands Spectrum Wick


variable {i : ι} {z z' : Line}

namespace Archive
open QuantumLearning.Control.Feedback (Instrument)
open QuantumLearning.Control.Readout (state effect state_one state_effect)
variable {J U : Type} [Fintype U]

open scoped Classical in
/-- Tree in exact reduction of adaptive, arbitrary classical detector records on any finite menu.
-/
inductive Tree (G : ℝ) (f : J → O → ℝ) : ℕ → (Line → J → ℝ) → Prop where
  | stop (o : O) : Tree G f 0 (fun _ j => f j o)
  | lottery {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      {N : ℕ} (K : Y → Line → J → ℝ)
      (hi : ∀ z j, Integrable (fun y => K y z j) ν) (tail : ∀ y, Tree G f N (K y)) :
      Tree G f N (fun z j => ∫ y, K y z j ∂ν)
  | trial {Y H F : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (A : Instrument ν H F) (D : Setting H G) {N : ℕ} (K : Y → Line → J → ℝ)
      (hi : ∀ z j, Integrable (fun y => weight A D z y * K y z j) ν)
      (tail : ∀ y, Tree G f N (K y)) :
      Tree G f (N+1) (fun z j => ∫ y, weight A D z y * K y z j ∂ν)
  | limit {N N' : ℕ} {K : Line → J → ℝ} (hn : N ≤ N') (prior : Tree G f N K) :
      Tree G f N' K

open scoped Classical in
omit [Fintype I] [Fintype U] in
theorem Tree.finite [Finite I] [Finite U] {f : J → O → ℝ} {K : Line → J → ℝ}
    (h : Tree G f N K) (z : U → Line) (e : I → J) :
    ∃ Q, Policy (Physical G none) (fun i => f (e i)) N N Q ∧
      ∀ l i, Q (z l) i = K (z l) (e i) := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite U
  induction h with
  | stop o => exact ⟨_,.finish o,fun _ _ => rfl⟩
  | limit hn _ ih =>
    obtain ⟨_,P,he⟩ := ih
    exact ⟨_,.cap hn hn P,he⟩
  | @lottery Y _ ν _ N K hi _ ih =>
    let q (y : Y) (j : U × I) := K y (z j.1) (e j.2)
    obtain ⟨m,b,w,hw,hs,he⟩ := Block.Cubature.simultaneous
      (integrable_const (μ := ν) (1:ℝ)) (q := q) (fun j => hi _ _)
    have ht : ∑ i, w i = 1 := by simpa [smul_eq_mul] using hs
    let P : Law (Fin m) := ⟨w,hw,ht⟩
    choose Q hQ hg using ih
    refine ⟨_,Policy.random P (Q := fun y => Q (b y)) (fun y => hQ _),fun l i => ?_⟩
    exact (sum_congr rfl (fun j _ => congrArg (w j * ·) (hg (b j) l i))).trans (he (l,i))
  | @trial Y H F _ ν _ _ _ _ _ _ _ _ A D N K hi _ ih =>
    let q (y : Y) (j : U × I) := weight A D (z j.1) y * K y (z j.1) (e j.2)
    obtain ⟨m,b,w,hw,hs,he⟩ := A.quadrature (q := q) (fun j => hi _ _)
    choose Q hQ hg using ih
    refine ⟨_,Policy.single (Physical.ideal D (sampled A b w hw hs))
      (Q := fun y => Q (b y)) (fun y => hQ _),fun l i => ?_⟩
    refine Eq.trans ?_ (he (l,i))
    unfold Law.avg
    exact sum_congr rfl (fun j _ => by simp only [mass_sampled,hg,mul_assoc,q])


end Archive
end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
