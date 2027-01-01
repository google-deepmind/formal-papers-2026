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

public import Papers.quantum_learning_and_measurement.StopBridgeFeedOuter

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
namespace Secant
variable {A B C Z : Mat α} {D R : Mat β} {r s t u k l δ κ ε : ℝ}
variable {F : Time → Mat α} {G : Time → Mat β}

open Declared
variable {I J : Type} [DecidableEq α] {S : Set (List I)} {B₀ : Blocks I E}
  {ρ : J → E} {X : E → Mat α} {P : Ω → E → ℝ}
variable {C₀ : Blocks I Time} {P₀ : Ω → Time → ℝ} {c : I → ℝ}
open Filter Topology
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
namespace Menu
open WordFamily Exclusive
variable [FiniteDimensional ℝ E] {m : Menu E} {s₀ : Segment E} {σ : I → Segment E}
variable {i : I}
namespace Ordered
open Phase.MemorySchedule.Capacity
variable {γ : Type} [Fintype γ] [DecidableEq γ] [DecidableEq β] {a : Gate E} {k₀ : ℕ}
namespace Feed
open QuantumLearning.StopBridge.MeasurablePolicy.Packet (view on off decode instrument)
variable [Fintype J] {U : J → Mat α} {V : J → Mat β} {L : Ω → J → ℝ}
omit [Fintype J] in
theorem Run.reduce [Finite J] {m : Stage E} (h : Run σ Ω S X m P) (ρ : J → E)
    (hs : S.Finite) (hx : ∀ x, (X x).PosSemidef) (hm : m.positive) :
    matchesOn σ ρ S X P m := by
  let _ := Fintype.ofFinite J
  induction h with
  | measure _ hl hh => exact Protocol.measure _ hl hh
  | @outside α H _ _ _ μ _ good A _ _ C S X G hn hg hme _ ih =>
    exact Feed.outside (σ:=σ) (ρ:=ρ) (S:=S) (U:=X ∘ ρ) (Q:=fun i y => G i y ∘ ρ)
      (fun j => hx (ρ j)) hn hg (fun y j => hme y (ρ j))
      (fun i hi => ih i hi hs (fun x => (C i).push_psd (hx x)) trivial)
  | step i hy _ ih =>
    exact Protocol.step i (covered σ i hy J ρ)
      (ih (Schedules.finite_after hs i) (fun x => (hx x).kronecker (positive hy x)) trivial)
  | @report α β _ _ _ _ S X Y M G i hy ha hg _ ih =>
    exact supply (ρ:=ρ) (U:=X ∘ ρ) hs (fun j => hx (ρ j)) hy ha hg fun k hk =>
      ih k hk (Schedules.finite_after hs i)
        (fun x => (hx x).kronecker ((M.map k).push_psd (hy x))) trivial
  | start i hz ht _ ih =>
    exact Inside.startBlock hz ht (ih (Schedules.finite_after hs i) hx (fun _ => hz))
  | @finish α β _ _ _ _ S X Y P s t _ ih =>
    change ∀ x, (Y x).PosSemidef at hm
    exact Inside.endBlock (σ:=σ) (ρ:=ρ) (S:=S) (s₀:=s) (k₀:=t) (U:=X ∘ ρ) (V:=Y ∘ ρ)
      (ih hs (fun x => (hx x).kronecker (hm x)) trivial)
  | @call α β γ _ _ _ _ _ _ S X Y P s r t a C hr ht hme hc _ ih =>
    change ∀ x, (Y x).PosSemidef at hm
    exact Inside.step (σ:=σ) (ρ:=ρ) (S:=S) (U:=X ∘ ρ) (V:=Y ∘ ρ) hr ht hme hc
      (ih hs hx fun x => C.push_psd
        ((StopHull.Unitary.physical (a.unitary x)).1.kronecker (hm x)))
  | @inside α β H _ _ _ _ _ μ _ good A _ _ C S X Y G s t hn hg hme _ ih =>
    change ∀ x, (Y x).PosSemidef at hm
    exact Inside.process (σ:=σ) (ρ:=ρ) (S:=S) (s₀:=s) (k₀:=t) (U:=X ∘ ρ)
      (V:=Y ∘ ρ) (Q:=fun i y => G i y ∘ ρ)
      (fun j => hx (ρ j)) (fun j => hm (ρ j))
      hn hg (fun y j => hme y (ρ j))
      (fun i hi => ih i hi hs hx (fun x => (C i).push_psd (hm x)))

end Feed
end Ordered
end Menu
end Secant
end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
