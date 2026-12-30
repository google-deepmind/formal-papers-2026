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

public import Papers.quantum_learning_and_measurement.VectorLift
public import Papers.quantum_learning_and_measurement.VectorRows

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Quantum circuit for the finite-memory lower bound
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.VectorMemory


variable {p : ℕ} [NeZero p] {S : Finset (Fin p)} {j : ℕ}
variable {H : Type} [Fintype H] {l : H → Fin p} {u : H → ℝ}

/-- Abbreviation for `EuclideanSpace ℂ (Option S)`. -/
abbrev Register (S : Finset (Fin p)) := EuclideanSpace ℂ (Option S)

/-- `injectReg` is given by `liftIso (expand S s) (expand_isometry S s)`. -/
def injectReg (S : Finset (Fin p)) (s : Fin p) : Register S →ₗᵢ[ℂ] Probe p ℂ :=
  liftIso (expand S s) (expand_isometry S s)

/-- `reduceReg` is given by `liftInstrument (compress S j s) (kraus_complete hs j s)`. -/
def reduceReg (hs : 0 < S.card) (j : ℕ) (s : Fin p) :
    Instrument (Probe p ℂ) (Register S) (Fin p) :=
  liftInstrument (compress S j s) (kraus_complete hs j s)

theorem quant_zero (hs : 0 < S.card) (j : ℕ) (s r : Fin p) (a : ℝ) :
    (reduceReg hs j s).op r (injectReg S s (liftKet (a • basis none))) =
      liftKet ((a * Real.sqrt (draw S.card j s r)) • basis none) := by
  unfold reduceReg injectReg
  rw [liftIso_apply,liftInstrument_apply,mulVec_smul,expand_zero,mulVec_smul,
    compress_zero,mul_smul]

theorem quant_tangent (hs : 0 < S.card) (j : ℕ) (s r i : Fin p) (a : ℝ) :
    (reduceReg hs j s).op r
      (callTangent (injectReg S s) (liftKet (a • basis none))
      (fun t => liftKet (a • tangent S j s t)) i) =
      liftKet ((a * Real.sqrt (draw S.card j s r)) • tangent S (j+1) r i) := by
  unfold reduceReg injectReg callTangent
  rw [liftIso_apply,liftIso_apply,kick_liftKet,← liftKet_add,liftInstrument_apply,
    mulVec_smul,mulVec_smul,mulVec_smul,add_comm,← smul_add,mulVec_smul,step_rule hs,mul_smul]

/-- Fields of `Tracks` for quantum circuit for the finite-memory lower bound: `circuit`,
`weights`, `state`, `diff`. -/
structure Tracks (S : Finset (Fin p)) (j : ℕ) (l : H → Fin p) (u : H → ℝ)
    (X : H → Params p → Register S) : Prop where
  /-- `Tracks.circuit` has type `Adaptive p (Register S) j X`. -/
  circuit : Adaptive p (Register S) j X
  /-- `Tracks.weights` has type `Balanced l u`. -/
  weights : Balanced l u
  /-- `Tracks.state` has type `∀ h, X h 0 = liftKet (u h • basis none)`. -/
  state : ∀ h, X h 0 = liftKet (u h • basis none)
  /-- `Tracks.diff` has type `∀ h i, HasDerivAt (fun t : ℝ => X h (Pi.single i t))`. -/
  diff : ∀ h i, HasDerivAt (fun t : ℝ => X h (Pi.single i t))
                  (liftKet (u h • tangent S j (l h) i)) 0


theorem tracks_start (S : Finset (Fin p)) :
    Tracks S 0 id (startWeight (Fin p))
      (fun s _ => liftKet (startWeight (Fin p) s • basis none)) := by
  have hp : 0 < Fintype.card (Fin p) := Fintype.card_pos
  refine ⟨Adaptive.start _ ?_,balanced_start hp,fun _ => rfl,?_⟩
  · refine Eq.trans ?_ ((balanced_start hp).mass hp)
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [liftKet_smul,norm_smul,norm_liftKet_basis,mul_one,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
  intro s i
  have hz : tangent S 0 s i = 0 := by
    ext a
    simp [tangent,level]
  rw [id_eq,hz,smul_zero,liftKet_zero]
  exact hasDerivAt_const _ _

theorem Tracks.next {X : H → Params p → Register S} (ht : Tracks S j l u X)
    (hs : 0 < S.card) :
    Tracks S (j+1) (fun h : Σ _ : H, Fin p => h.2) (nextWeight l u S.card j)
      (advance (B := fun _ => Fin p) (W := fun _ => ℂ) X
       (fun h => injectReg S (l h)) (fun h => reduceReg hs j (l h))) := by
  refine ⟨Adaptive.call (W := fun _ => ℂ) ht.circuit _ _,ht.weights.succ _ _,?_,?_⟩
  · intro h
    simp only [advance,pulse_zero,ContinuousLinearMap.one_def,ContinuousLinearMap.id_apply,
      ht.state,quant_zero,nextWeight]
  intro h i
  have H' := fixed_map_derivative ((reduceReg hs j (l h.1)).op h.2)
    (call_derivative (injectReg S (l h.1)) (X := X h.1)
      (y := fun t => liftKet (u h.1 • tangent S j (l h.1) t)) i (ht.diff h.1 i))
  rw [ht.state,quant_tangent] at H'
  exact H'

/-- The protocol uses the exact exponential unitary and no persistent
quantum system besides the displayed register. -/
theorem tracks_exist (hs : 0 < S.card) (j : ℕ) :
    ∃ (H : Type) (_inst : Fintype H) (l : H → Fin p) (u : H → ℝ)
      (X : H → Params p → Register S), Tracks S j l u X := by
  induction j with
  | zero => exact ⟨Fin p,inferInstance,_,_,_,tracks_start S⟩
  | succ j ih =>
    obtain ⟨H,hH,l,u,X,ht⟩ := ih
    exact ⟨Σ _ : H, Fin p,inferInstance,_,_,_,ht.next hs⟩

end Phase.VectorMemory




end

end Papers.quantum_learning_and_measurement
