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

public import Papers.quantum_learning_and_measurement.CombFactorDisk

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Synthesis with any finite sequence of port dimensions

Input data are the prefix Choi functions, their deterministic trace
constraints and a supplied outer matrix polynomial for each prefix. The
construction is uniform in the frequency. Each gate receives just the
latest input and the device memory. Its output supplies the latest
output and the next memory. Tester data do not enter the construction.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Polynomial Filter
open scoped Matrix Topology

/-- A finite coordinate basis, with equality available for identity matrices. -/
structure Register where
  /-- `Register.basis` has type `Type`. -/
  basis : Type
  [finiteBasis : Fintype basis]
  [decidableBasis : DecidableEq basis]

attribute [instance] Register.finiteBasis Register.decidableBasis
instance : CoeSort Register Type := ⟨Register.basis⟩

/-- Abbreviation for `⟨Unit⟩`. -/
abbrev trivialReg : Register := ⟨Unit⟩
/-- Abbreviation for `⟨A × B⟩`. -/
abbrev pairReg (A B : Register) : Register := ⟨A × B⟩

/-- Fields of `Port` for synthesis with any finite sequence of port dimensions: `input`, `output`.
-/
structure Port where
  /-- `Port.input` has type `Register`. -/
  input : Register
  /-- `Port.output` has type `Register`. -/
  output : Register

/-- The newest turn is at the head of the list. -/
abbrev history : List Port → Register :=
  List.rec trivialReg (fun p _ h => pairReg p.output (pairReg p.input h))

/-- Abbreviation for `Matrix (history P) (history P) K`. -/
abbrev Sq (P : List Port) (K : Type) := Matrix (history P) (history P) K

/-- A response records a Choi function for each nonempty prefix. The
functions are read on the unit circle. The empty response has Choi 1. -/
inductive Response : List Port → Type 1 where
  | start : Response []
  | add {P : List Port} (p : Port) (pre : Response P)
      (J : ℂ → Sq (p :: P) ℂ) : Response (p :: P)

variable {P : List Port}

/-- `Response.top` in synthesis with any finite sequence of port dimensions. -/
def Response.top : Response P → ℂ → Sq P ℂ
  | .start => fun _ => 1
  | .add _ _ J => J

/-- Deterministic trace constraints, without requiring positivity. -/
def Response.Causal : {P : List Port} → Response P → Prop
  | _, .start => True
  | _, .add p pre J => pre.Causal ∧ ∀ z : ℂ, ‖z‖ = 1 →
      traceOut (J z) = carry p.input (pre.top z)

/-- Input from spectral factorization. Each prefix supplies its own
polynomial factor and its nonvanishing determinant on the closed disk. -/
inductive Factors : {P : List Port} → Response P → Type 1 where
  | start : Factors Response.start
  | add {P : List Port} {p : Port} {pre : Response P} {J : ℂ → Sq (p :: P) ℂ}
      (old : Factors pre) (Q : Sq (p :: P) ℂ[X]) (outer : Outer Q)
      (gram : ∀ z : ℂ, ‖z‖ = 1 → value Q z * (value Q z)ᴴ = J z) :
      Factors (.add p pre J)

variable {J : Response P}

/-- `Factors.top` in synthesis with any finite sequence of port dimensions. -/
def Factors.top : Factors J → Sq P ℂ[X]
  | .start => 1
  | .add _ Q _ _ => Q

theorem Factors.outer (f : Factors J) : Outer f.top := by
  cases f with
  | start => simp [Factors.top, Outer]
  | add _ _ ho _ => exact ho

theorem Factors.gram (f : Factors J) {z : ℂ} (hz : ‖z‖ = 1) :
    value f.top z * (value f.top z)ᴴ = J.top z := by
  cases f with
  | start => simp [Factors.top, Response.top, value_one]
  | add _ _ _ hg => exact hg z hz

/-- Gate type. The device uses the dimension of the prefix history for
its internal memory. No previously emitted physical wire is passed back. -/
abbrev Gate (p : Port) (P : List Port) :=
  ℂ → Matrix (p.output × history (p :: P)) (p.input × history P) ℂ

/-- Circuit in synthesis with any finite sequence of port dimensions. -/
inductive Circuit : List Port → Type 1 where
  | start : Circuit []
  | add {P : List Port} (p : Port) (pre : Circuit P) (U : Gate p P) :
      Circuit (p :: P)

/-- Serial contraction of gates, leaving all ports and final memory open. -/
def Circuit.amplitude : {P : List Port} → Circuit P → ℂ → Sq P ℂ
  | _, .start => fun _ => 1
  | _, .add _ pre U => fun z => assemble (pre.amplitude z) (U z)

/-- Transfer-function conditions for applying isometric pulse factorization. -/
def Circuit.Inner : {P : List Port} → Circuit P → Prop
  | _, .start => True
  | _, .add _ pre U => pre.Inner ∧
      (∀ i j, DiskRational (fun z => U z i j)) ∧
      (∀ z : ℂ, ‖z‖ = 1 → Isometric (U z))

/-- Synthesize each gate from just two consecutive prefix factors. -/
def Factors.synthesize : {P : List Port} → {J : Response P} → Factors J → Circuit P
  | _, _, .start => .start
  | _, _, .add old Q _ _ => .add _ old.synthesize
      (fun z => turn (value old.top z) (value Q z))

theorem Factors.inner (f : Factors J) (h : J.Causal) : f.synthesize.Inner := by
  induction f with
  | start => trivial
  | @add P p pre R old Q _ hg ih =>
    rw [Response.Causal] at h
    obtain ⟨hold, htrace⟩ := h
    refine ⟨ih hold, turn_rational old.top Q old.outer, ?_⟩
    intro z hz
    apply turn_isometric _ _ (old.outer.unit hz.le)
    rw [hg z hz, old.gram hz, htrace z hz]

/-- Agreement holds on a neighborhood of every point of the closed disk.
In particular derivatives at the reference point 1 agree. -/
theorem Factors.amplitude_near (f : Factors J) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    f.synthesize.amplitude =ᶠ[𝓝 z] value f.top := by
  induction f with
  | start =>
    filter_upwards with w
    exact (value_one (H := Unit) w).symm
  | add old Q _ _ ih =>
    filter_upwards [ih, old.outer.near hz] with w hw hu
    change assemble (old.synthesize.amplitude w)
      (turn (value old.top w) (value Q w)) = value Q w
    rw [hw, assemble_turn _ _ hu]

theorem Factors.amplitude_eq (f : Factors J) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    f.synthesize.amplitude z = value f.top z :=
  (f.amplitude_near hz).eq_of_nhds

/-- A single circuit works on the entire circle. No tester is fixed. -/
theorem Factors.realize (f : Factors J) (h : J.Causal) :
    f.synthesize.Inner ∧ ∀ z : ℂ, ‖z‖ = 1 →
      f.synthesize.amplitude z * (f.synthesize.amplitude z)ᴴ = J.top z := by
  refine ⟨f.inner h, fun z hz => ?_⟩
  rw [f.amplitude_eq hz.le, f.gram hz]

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
