/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalRestoredPencil
public import Papers.arxiv_2612_50207.SphericalGaussianRows
public import Papers.arxiv_2612_50207.StandardGaussianNullEdge
import Mathlib.Tactic

/-! # Restoration of the signal columns under the original spherical model -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix WithLp MeasureTheory ProbabilityTheory
variable {p q n r : ℕ}
local notation "X" => Fin (p+1)
local notation "Y" => Fin (q+1)
local notation "I" => X ⊕ Y
local notation "K" => Fin p ⊕ Fin q

theorem mixed_cols (W : Matrix (Fin r) I ℝ) (ρ : ℝ) :
    W * mixing p q ρ = fromCols W.toCols₁
      (W.toCols₁ * single (0 : X) (0 : Y) ρ +
        W.toCols₂ * diagonal (fun j : Y ↦ if j=0 then Real.sqrt (1-ρ^2) else 1)) := by
  obtain ⟨C,D,rfl⟩ : ∃ C D, W = fromCols C D := ⟨_,_, (fromCols_toCols W).symm⟩
  simp [mixing, fromCols_mul_fromBlocks]

theorem mixed_design (W : Matrix (Fin r) I ℝ) (n : ℕ) (ρ : ℝ) :
    signals n (W*mixing p q ρ) = (Real.sqrt n)⁻¹ • sphericalSignalDesign r ρ (innovation W) ∧
    bulk n (W*mixing p q ρ) = viewDesign n (bulkRows W) := by
  rw [mixed_cols]
  constructor
  · ext a b
    rcases a with i|i <;> fin_cases b <;>
      simp [signals, order, viewDesign, sphericalSignalDesign, sphericalSignalMap, innovation,
        submatrix, fromBlocks, transpose_fromCols, fromRows_mulVec, fromCols_mulVec,
        Matrix.mul_diagonal, smul_mulVec, mul_comm]
  · ext (i|i) (j|j) <;>
      simp [bulk, order, viewDesign, bulkRows, submatrix, fromBlocks, Matrix.mul_diagonal]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- One signal innovation and one bulk array on the original probability space, shared
by every penalty and threshold. All design blocks use the original covariance divisor. -/
structure RestoredPencil (r : ℕ) (P : Measure Ω) (T : Ω → Matrix (Fin n) I ℝ)
    (U : Matrix I I ℝ) (ρ : ℝ) where
  /-- Gaussian innovations for the two signal columns. -/
  z : Ω → EuclideanSpace ℝ (Fin r ⊕ Fin r)
  /-- Design matrix of the remaining columns. -/
  noise : Ω → Matrix (Fin r) K ℝ
  z_law : HasLaw z (stdGaussian _) P
  noise_law : HasLaw (fun ω (a : Fin r × K) ↦ noise ω a.1 a.2)
    (Measure.pi fun _ ↦ gaussianReal 0 1) P
  independent : IndepFun noise z P
  blocks : ∀ ω x y t,
    let D := (Real.sqrt n)⁻¹ • sphericalSignalDesign r ρ (z ω)
    let Z := viewDesign n (noise ω)
    let E := observationForm r t
    empiricalShiftedBlocks (T ω) x y t U (order p q) =
      fromBlocks (signalPenalty t x y+Dᵀ*E*D) (Dᵀ*E*Z) (Zᵀ*E*D)
        (t • penalty p q x y+Zᵀ*E*Z)

/-- Reading the remaining columns of the rotated observations gives the full standard
Gaussian noise array. The signal innovation is a deterministic linear function of the
rotated observations and is independent of these remaining columns. -/
theorem rotated_column_law {P : Measure Ω} [IsProbabilityMeasure P]
    (R : Fin r → Ω → EuclideanSpace ℝ I) (u : X → ℝ) (v : Y → ℝ) (ρ : ℝ) (hρ : |ρ| < 1)
    (hS : (covariance ρ u v).PosSemidef) (hi : iIndepFun R P)
    (hl : ∀ i, HasLaw (R i) (multivariateGaussian 0 (covariance ρ u v)) P)
    (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (hA : Aᵀ*A=1) (hB : Bᵀ*B=1)
    (hu : Aᵀ *ᵥ u = Pi.single 0 1) (hv : Bᵀ *ᵥ v = Pi.single 0 1) :
    let V := fun ω ↦ rowData R ω * frame A B
    let W := fun ω ↦ V ω * (mixing p q ρ)⁻¹
    let z := fun ω ↦ innovation (W ω)
    HasLaw z (stdGaussian _) P ∧
      HasLaw (fun ω (a : Fin r × K) ↦ bulkRows (V ω) a.1 a.2)
        (Measure.pi fun _ ↦ gaussianReal 0 1) P ∧
      IndepFun (fun ω ↦ bulkRows (V ω)) z P ∧
      ∀ ω, W ω * mixing p q ρ = V ω := by
  intro V W z
  obtain ⟨hW,hdata⟩ := whitened_rows R u v ρ hρ hS hi hl A B hA hB hu hv
  obtain ⟨hz,hb,hind⟩ := standard_signal_bulk W hW
  have hbulk (ω) : bulkRows (V ω) = bulkRows (W ω) := by
    have he : W ω * mixing p q ρ = V ω := hdata ω
    rw [← he, mixed_cols]
    ext k (j|j) <;> simp [bulkRows, submatrix, Matrix.mul_diagonal, toCols₁, toCols₂]
  exact ⟨hz, by simpa only [hbulk] using hb, by simpa only [hbulk] using hind, hdata⟩

theorem restore {P : Measure Ω} [IsProbabilityMeasure P]
    (T : Ω → Matrix (Fin n) I ℝ) (R : Fin r → Ω → EuclideanSpace ℝ I)
    (hscatter : ∀ ω, (T ω)ᵀ*T ω = (rowData R ω)ᵀ*rowData R ω)
    (u : X → ℝ) (v : Y → ℝ) (ρ : ℝ) (hρ : |ρ| < 1) (hS : (covariance ρ u v).PosSemidef)
    (hi : iIndepFun R P) (hl : ∀ i, HasLaw (R i) (multivariateGaussian 0 (covariance ρ u v)) P)
    (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (hA : Aᵀ*A=1) (hB : Bᵀ*B=1)
    (hu : Aᵀ *ᵥ u = Pi.single 0 1) (hv : Bᵀ *ᵥ v = Pi.single 0 1) :
    Nonempty (RestoredPencil r P T (frame A B) ρ) := by
  let U := frame A B
  let W := fun ω ↦ rowData R ω * U * (mixing p q ρ)⁻¹
  obtain ⟨hW,hdata⟩ := whitened_rows R u v ρ hρ hS hi hl A B hA hB hu hv
  obtain ⟨hz,hb,hind⟩ := standard_signal_bulk W hW
  refine ⟨⟨fun ω ↦ innovation (W ω), fun ω ↦ bulkRows (W ω), hz, hb, hind, ?_⟩⟩
  intro ω x y t
  have he := empiricalShiftedBlocks_eq (T ω) (rowData R ω) (hscatter ω) A B hA hB x y t
  have hrestore : W ω * mixing p q ρ = rowData R ω * frame A B := hdata ω
  obtain ⟨hd,hz'⟩ := mixed_design (W ω) n ρ
  simpa only [← hrestore, hd, hz'] using he

theorem covariance_psd (u : X → ℝ) (v : Y → ℝ) (ρ : ℝ) (hρ : |ρ| ≤ 1)
    (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (hA : Aᵀ*A=1) (hB : Bᵀ*B=1)
    (hu : Aᵀ *ᵥ u = Pi.single 0 1) (hv : Bᵀ *ᵥ v = Pi.single 0 1) :
    (covariance ρ u v).PosSemidef := by
  let U := frame A B
  have hU : Uᵀ*U=1 := by simp [U, frame, fromBlocks_transpose, fromBlocks_multiply, hA, hB]
  have huv : U*Uᵀ=1 := mul_eq_one_comm.mp hU
  have hrot : Uᵀ * covariance ρ u v * U = (mixing p q ρ)ᵀ * mixing p q ρ :=
    (covariance_rotated u v ρ A B hA hB hu hv).trans (mixing_gram ρ hρ).symm
  have h : (Uᵀ*covariance ρ u v*U).PosSemidef := by
    rw [hrot, ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _
  have hback := h.conjTranspose_mul_mul_same Uᵀ
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose,
    ← Matrix.mul_assoc, huv, one_mul, Matrix.mul_assoc (covariance ρ u v), mul_one] using hback

/-- Under the spherical one-pair model a single pair of orthogonal frames gives the
empirical restoration for both known means and sample centering. The centered realization
uses m independent contrast rows with divisor m+1. -/
theorem gaussian_empirical_restoration_both {m : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin (m+1) → Ω → EuclideanSpace ℝ I) (μ : EuclideanSpace ℝ I)
    (u : EuclideanSpace ℝ X) (v : EuclideanSpace ℝ Y) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (ρ : ℝ) (hρ : |ρ| < 1) (hi : iIndepFun R P)
    (hl : ∀ i, HasLaw (R i) (multivariateGaussian μ (covariance ρ u v)) P) :
    ∃ (A : Matrix X X ℝ) (B : Matrix Y Y ℝ),
      Aᵀ*A=1 ∧ Bᵀ*B=1 ∧ Aᵀ *ᵥ u = Pi.single 0 1 ∧ Bᵀ *ᵥ v = Pi.single 0 1 ∧
      Nonempty (RestoredPencil (m+1) P (ccaAnalysisRows R μ false) (frame A B) ρ) ∧
      Nonempty (RestoredPencil m P (ccaAnalysisRows R μ true) (frame A B) ρ) := by
  obtain ⟨A,hA,ha⟩ := exists_frame u hu
  obtain ⟨B,hB,hb⟩ := exists_frame v hv
  have hS := covariance_psd _ _ ρ hρ.le A B hA hB ha hb
  refine ⟨A,B,hA,hB,ha,hb,?_,?_⟩
  · let Z := fun i ω ↦ R i ω - μ
    have hZ := hi.comp (fun _ x ↦ x - μ) (fun _ ↦ by fun_prop)
    exact restore _ Z (fun _ ↦ rfl) _ _ ρ hρ hS hZ
      (fun i ↦ (gaussian_shift_to_zero μ _).fun_comp_hasLaw (hl i)) A B hA hB ha hb
  · obtain ⟨O,hO⟩ := exists_centeringContrast m
    obtain ⟨hI,hL⟩ := hO.independent_gaussianContrastRows R μ _ hS hi hl
    let Z := fun (k : Fin m) ω ↦ toLp 2 ((Oᵀ*rowData R ω) k)
    exact restore _ Z (fun ω ↦ hO.scatter_eq (rowData R ω)) _ _ ρ hρ hS hI hL A B hA hB ha hb

/-- Effective observation-space block calculated solely from the noise columns. -/
noncomputable def effectiveBlock (n : ℕ) (x y t : ℝ) (i j : Fin 2)
    (W : Matrix (Fin r) K ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  let E := observationForm r t
  let Z := viewDesign n W
  let B := t • penalty p q x y + Zᵀ*E*Z
  let L := sphericalSignalMap (Fin r) 0
  L i * (E-E*Z*B⁻¹*Zᵀ*E) * (L j)ᵀ

theorem continuous_viewDesign (n : ℕ) :
    Continuous (viewDesign (r := r) (a := p) (b := q) n) := by
  apply continuous_pi
  rintro (i|i) <;> apply continuous_pi <;> rintro (j|j) <;>
    simp [viewDesign, fromBlocks, toCols₁, toCols₂] <;> fun_prop

theorem measurable_mm {a b d : Type*} [Fintype b]
    {F : Ω → Matrix a b ℝ} {G : Ω → Matrix b d ℝ} (hf : Measurable F) (hg : Measurable G) :
    Measurable (fun w ↦ F w * G w) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact Finset.measurable_sum _ fun k _ ↦
    (((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hf)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hg)))

theorem measurable_effectiveBlock (n : ℕ) (x y t : ℝ) (i j : Fin 2) :
    Measurable (effectiveBlock (p := p) (q := q) (r := r) n x y t i j) := by
  let E := observationForm r t
  let Z := viewDesign (r := r) (a := p) (b := q) n
  let B := fun w ↦ t • penalty p q x y + (Z w)ᵀ*E*(Z w)
  have hZ : Continuous Z := continuous_viewDesign n
  have hB : Continuous B := continuous_const.add
    ((hZ.matrix_transpose.matrix_mul continuous_const).matrix_mul hZ)
  have hInv : Measurable (fun M : Matrix K K ℝ ↦ M⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  have hm : Measurable (fun w ↦ E*Z w*(B w)⁻¹*(Z w)ᵀ*E) :=
    measurable_mm (measurable_mm (measurable_mm
      ((continuous_const.matrix_mul hZ).measurable) (hInv.comp hB.measurable))
      hZ.matrix_transpose.measurable) measurable_const
  have hs : Measurable (fun w ↦ E - E*Z w*(B w)⁻¹*(Z w)ᵀ*E) := by
    apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    exact measurable_const.sub ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hm))
  exact measurable_mm (measurable_mm measurable_const hs) measurable_const

/-- Matrix inverse using the specified decision procedure for equality of indices. -/
noncomputable def inverseWith {b : Type*} [Fintype b] (d : DecidableEq b)
    (B : Matrix b b ℝ) : Matrix b b ℝ :=
  letI := d
  B⁻¹

/-- Entry of the empirical Schur complement on the original observations. -/
theorem RestoredPencil.schur_entry {p q n r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Ω → Matrix (Fin n) (Fin (p+1) ⊕ Fin (q+1)) ℝ}
    {U : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ} {ρ : ℝ}
    (H : RestoredPencil r P T U ρ) (ω : Ω)
    (x y t : ℝ) (i j : Fin 2) :
    signalSchurComplement (empiricalShiftedBlocks (T ω) x y t U (order p q)) i j =
      signalPenalty t x y i j + signalEntry n (sphericalSignalMap _ ρ i) (sphericalSignalMap _ ρ j)
        (effectiveBlock n x y t i j (H.noise ω)) (H.z ω) := by
  let E := observationForm r t
  let Z := viewDesign n (H.noise ω)
  let B := t • penalty p q x y + Zᵀ*E*Z
  let J := signalPenalty t x y
  let L := sphericalSignalMap (Fin r) ρ
  let Q := sphericalSignalMap (Fin r) 0
  let f := fun V : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
    J i j + signalEntry n (L i) (L j) (Q i*(E-E*Z*V*Zᵀ*E)*(Q j)ᵀ) (H.z ω)
  have hd : inverseWith (Classical.decEq _) B = inverseWith (inferInstance : DecidableEq _) B :=
    congrArg (fun d ↦ inverseWith d B) (Subsingleton.elim _ _)
  apply (congrArg (fun V ↦ signalSchurComplement V i j) (H.blocks ω x y t)).trans
  apply Eq.trans (b := f (inverseWith (Classical.decEq _) B))
  · exact sphericalSignalSchur_eq (n := n) ρ (H.z ω) E Z J B i j
  · exact congrArg f hd

theorem RestoredPencil.noise_aemeasurable {P : Measure Ω}
    {T : Ω → Matrix (Fin n) (Fin (p+1) ⊕ Fin (q+1)) ℝ}
    {U : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ} {ρ : ℝ}
    (H : RestoredPencil r P T U ρ) :
    AEMeasurable H.noise P := by
  apply AEMeasurable.of_eval
  intro i
  apply AEMeasurable.of_eval
  intro j
  exact (measurable_pi_apply (i,j)).comp_aemeasurable H.noise_law.aemeasurable

open scoped Matrix.Norms.L2Operator
/-- Conditional deviation bound integrated over an arbitrary measurable bulk event. -/
theorem RestoredPencil.schur_tail {p q n r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Matrix (Fin n) (Fin (p+1) ⊕ Fin (q+1)) ℝ}
    {U : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ} {ρ : ℝ}
    (H : RestoredPencil r P T U ρ)
    (hr : r ≤ n) (hρ : |ρ| ≤ 1) (x y t : ℝ) (i j : Fin 2)
    {G : Set (Matrix (Fin r) (Fin p ⊕ Fin q) ℝ)}
    (hG : MeasurableSet G) {C ε : ℝ} (hC : ∀ w ∈ G, ‖effectiveBlock n x y t i j w‖ ≤ C)
    (hε : 0 < ε) :
    let c := if i=j then 1 else ρ
    P {ω | H.noise ω ∈ G ∧ ε ≤ |signalSchurComplement
      (empiricalShiftedBlocks (T ω) x y t U (order p q)) i j -
      (signalPenalty t x y i j + c*(effectiveBlock n x y t i j (H.noise ω)).trace/n)|} ≤
      ENNReal.ofReal (4*C^2/n/ε^2) * P (H.noise ⁻¹' G) :=
  let L := sphericalSignalMap (Fin r) ρ
  let F := effectiveBlock (p := p) (q := q) (r := r) n x y t i j
  calc
    _ = P {ω | H.noise ω ∈ G ∧ ε ≤ |signalEntry n (L i) (L j) (F (H.noise ω)) (H.z ω) -
        (if i=j then 1 else ρ)*(F (H.noise ω)).trace/n|} := by
      simp only [H.schur_entry, add_sub_add_left_eq_sub, L, F]
    _ ≤ _ := sphericalSignalEntry_independent_tail P hr ρ hρ i j H.noise H.z
      H.noise_aemeasurable H.z_law H.independent F (measurable_effectiveBlock n x y t i j)
      hG hC hε

end Papers.arxiv_2612_50207.SphericalDesign
