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
public import Papers.quantum_learning_and_measurement.VectorTrace
public import Papers.quantum_learning_and_measurement.VectorRows

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent one-call experiments without a coherent register
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.VectorMemory


variable {p j : ℕ} {H : Type} [Fintype H]

/-- Abbreviation for `EuclideanSpace ℂ Unit`. -/
abbrev TrivialMem := EuclideanSpace ℂ Unit

/-- `blank` is given by `liftKet (fun _ => a)`. -/
def blank (a : ℝ) : TrivialMem := liftKet (fun _ => a)

/-- `ready` is given by `Matrix.of fun t _ => basis none t`. -/
def ready (p : ℕ) : Matrix (Option (Fin p)) Unit ℝ :=
  Matrix.of fun t _ => basis none t

theorem ready_ok (p : ℕ) : (ready p)ᵀ * ready p = 1 := by
  ext i j
  simp [Matrix.mul_apply,ready,basis]

/-- `prepare` is given by `liftIso (ready p) (ready_ok p)`. -/
def prepare (p : ℕ) : TrivialMem →ₗᵢ[ℂ] Probe p ℂ :=
  liftIso (ready p) (ready_ok p)

/-- `snapshot` is given by `liftInstrument readRow (rows_complete (Fin p))`. -/
def snapshot (p : ℕ) :
    Instrument (Probe p ℂ) TrivialMem (Option (Fin p)) :=
  liftInstrument readRow (rows_complete (Fin p))

/-- `col` is given by `(readBasis (Fin p) *ᵥ basis s) y`. -/
def col (s y : Option (Fin p)) : ℝ := (readBasis (Fin p) *ᵥ basis s) y

theorem col_dot (s r : Option (Fin p)) :
    (∑ y, col s y * col r y) = if s = r then 1 else 0 := by
  change (readBasis (Fin p) *ᵥ basis s) ⬝ᵥ (readBasis (Fin p) *ᵥ basis r) = _
  rw [read_inner]
  simp [dotProduct,basis,eq_comm (a:=r) (b:=s)]

theorem prepare_blank (p : ℕ) (a : ℝ) :
    prepare p (blank a) = liftKet (a • basis none) := by
  unfold prepare blank
  rw [liftIso_apply]
  congr 1
  ext x
  simp [Matrix.mulVec,dotProduct,ready,mul_comm]

theorem snap_blank (a : ℝ) (y : Option (Fin p)) :
    (snapshot p).op y (prepare p (blank a)) = blank (a * col none y) := by
  rw [prepare_blank]
  unfold snapshot
  rw [liftInstrument_apply,mulVec_smul,row_action]
  rfl

theorem snap_tangent (a : ℝ) (b : Fin p → ℝ) (y : Option (Fin p)) (i : Fin p) :
    (snapshot p).op y (callTangent (prepare p) (blank a) (fun t => blank (b t)) i) =
     blank (b i * col none y + a * col (some i) y) := by
  unfold callTangent snapshot
  rw [prepare_blank,prepare_blank,kick_liftKet,mulVec_smul,generator_vacuum,← liftKet_add,
    liftInstrument_apply,mulVec_add,mulVec_smul,mulVec_smul,row_action,row_action]
  rfl


theorem snap_gram (a : ℝ) (b : Fin p → ℝ) (i t : Fin p) :
    ∑ y, (b i * col none y + a * col (some i) y) *
         (b t * col none y + a * col (some t) y) =
      b i * b t + a^2 * (if i = t then 1 else 0) := by
  calc
    _ = ∑ y, ((b i*b t)*(col none y*col (p:=p) none y) +
              (b i*a)*(col none y*col (some t) y) +
              (a*b t)*(col (some i) y*col none y) +
              a^2*(col (some i) y*col (some t) y)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,col_dot]
      simp

/-- Fields of `Fresh` for independent one-call experiments without a coherent register: `circuit`,
`nonzero`, `mass`, `gram`, `state`, `diff`. -/
structure Fresh (j : ℕ) (a : H → ℝ) (b : H → Fin p → ℝ)
    (X : H → Params p → TrivialMem) : Prop where
  /-- `Fresh.circuit` has type `Adaptive p TrivialMem j X`. -/
  circuit : Adaptive p TrivialMem j X
  /-- `Fresh.nonzero` has type `∀ h, a h ≠ 0`. -/
  nonzero : ∀ h, a h ≠ 0
  /-- `Fresh.mass` has type `∑ h, a h ^ 2 = 1`. -/
  mass : ∑ h, a h ^ 2 = 1
  /-- `Fresh.gram` has type `∀ i t, (∑ h, b h i * b h t) = if i = t then (j:ℝ) else 0`. -/
  gram : ∀ i t, (∑ h, b h i * b h t) = if i = t then (j:ℝ) else 0
  /-- `Fresh.state` has type `∀ h, X h 0 = blank (a h)`. -/
  state : ∀ h, X h 0 = blank (a h)
  /-- `Fresh.diff` has type `∀ h i, HasDerivAt (fun v : ℝ => X h (Pi.single i v)) (blank (b h
  i)) 0`. -/
  diff : ∀ h i, HasDerivAt (fun v : ℝ => X h (Pi.single i v)) (blank (b h i)) 0


theorem fresh_zero (p : ℕ) : Fresh 0 (fun _ : Unit => 1)
    (fun _ _ => 0) (fun _ (_ : Params p) => blank 1) := by
  refine ⟨Adaptive.start _ ?_,by simp,by simp,by simp,fun _ => rfl,?_⟩
  · simp [blank,norm_liftKet_sq]
  intro h i
  have hz : blank 0 = 0 := liftKet_zero
  rw [hz]
  exact hasDerivAt_const _ _

variable {a : H → ℝ} {b : H → Fin p → ℝ} {X : H → Params p → TrivialMem}

theorem Fresh.succ (hf : Fresh j a b X) (hp : 0 < p) :
    Fresh (j+1)
      (fun h : Σ _ : H, Option (Fin p) => a h.1 * col none h.2)
      (fun h i => b h.1 i * col none h.2 + a h.1 * col (some i) h.2)
      (advance (W := fun _ => ℂ) (B := fun _ => Option (Fin p)) X
        (fun _ => prepare p) (fun _ => snapshot p)) := by
  refine ⟨Adaptive.call (W := fun _ => ℂ) hf.circuit _ _,?_,?_,?_,?_,?_⟩
  · exact fun h => mul_ne_zero (hf.nonzero h.1)
      (read_nonzero (by simpa using hp : 0 < Fintype.card (Fin p)) h.2)
  · rw [Fintype.sum_sigma]
    refine Eq.trans ?_ hf.mass
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [mul_pow,← Finset.mul_sum]
    have hh := col_dot (p:=p) none none
    simp only [← sq,ite_true] at hh
    rw [hh,mul_one]
  · intro i t
    rw [Fintype.sum_sigma]
    simp_rw [snap_gram]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,hf.gram,hf.mass]
    split <;> simp
  · intro h
    simp only [advance,pulse_zero,ContinuousLinearMap.one_def,ContinuousLinearMap.id_apply,
      hf.state,snap_blank]
  intro h i
  have Hd := fixed_map_derivative ((snapshot p).op h.2)
    (call_derivative (prepare p) (X := X h.1) (y := fun t => blank (b h.1 t)) i (hf.diff h.1 i))
  rw [hf.state,snap_tangent] at Hd
  exact Hd


theorem Fresh.info (hf : Fresh j a b X) :
    infoMatrix (fun h θ => ‖X h θ‖^2) = (4 * (j:ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  ext i t
  rw [infoMatrix,Matrix.of_apply]
  calc
    _ = 4 * ∑ h, b h i * b h t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hn := hf.nonzero h
      rw [partialAtZero_norm (X := X h) (hf.diff h i),
          partialAtZero_norm (X := X h) (hf.diff h t),hf.state]
      simp [blank,slope_liftKet,norm_liftKet_sq]
      field_simp
      ring
    _ = _ := by
      rw [hf.gram,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
      split <;> ring

theorem fresh_exists (hp : 0 < p) (m : ℕ) :
    ∃ (H : Type) (_inst : Fintype H) (a : H → ℝ) (b : H → Fin p → ℝ)
      (X : H → Params p → TrivialMem), Fresh m a b X := by
  induction m with
  | zero => exact ⟨Unit,inferInstance,_,_,_,fresh_zero p⟩
  | succ m ih =>
    obtain ⟨H,hH,a,b,X,hf⟩ := ih
    exact ⟨Σ _ : H, Option (Fin p),inferInstance,_,_,_,hf.succ hp⟩

end Phase.VectorMemory





end

end Papers.quantum_learning_and_measurement
