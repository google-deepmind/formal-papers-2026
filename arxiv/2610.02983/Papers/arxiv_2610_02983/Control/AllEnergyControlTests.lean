module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Control.FiniteWeakControlIdentity
public import Papers.arxiv_2610_02983.Control.FiniteTensorProductIdentity
public import Papers.arxiv_2610_02983.Control.DirichletTestDensity

/-! The original control weak equation extends to every Dirichlet energy test. -/
public noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology BigOperators NNReal
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

attribute [local irreducible] timeTensor bochnerL2ProductIsometry

private theorem singleTestMultiplier {T : ℝ} (hTpos : 0 < T) {S : Set (SpatialCoordinates d)}
    [IsFiniteMeasure (volume.restrict S)] (η f : ℝ → ℝ)
    (hη : ContinuousOn η (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hd : ∀ t, t ∈ Icc 0 T → HasDerivWithinAt η (f t) (Icc 0 T) t) (ψ : SpatialTest S) :
    bochnerL2ProductIsometry (timeTensor T (ψ.toLp (volume.restrict S))
      ((continuous_time_memLp T η hη).toLp η)) =
      (finiteTensorTestMultiplier T (fun _ : Fin 1 => η) (fun _ => ψ) (fun _ => hη)).toL2 := by
  have eqn := finiteTensorTestMultiplier_eq_product T hTpos (L := Fin 1)
    (fun _ => η) (fun _ => f) (fun _ => ψ) (fun _ => hη) (fun _ => hf) (fun _ => hd)
  simpa only [Fin.sum_univ_one] using eqn

theorem FiniteDirichletControlIdentity.spatial_test
    {T : ℝ} (hTpos : 0 < T) {S : Set (SpatialCoordinates d)}
    [IsFiniteMeasure (volume.restrict S)]
    {b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict S))}
    {y0 : Lp ℝ 2 (volume.restrict S)}
    {Y : Lp (DirichletEnergyState S) 2 (volume.restrict (Ioc 0 T))}
    {U : Lp (Lp ℝ 2 (volume.restrict S)) 2 (volume.restrict (Ioc 0 T))}
    (hid : FiniteDirichletControlIdentity T S b y0 Y U)
    (η f : ℝ → ℝ) (hη : ContinuousOn η (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hd : ∀ t, t ∈ Icc 0 T → HasDerivWithinAt η (f t) (Icc 0 T) t)
    (ψ : SpatialTest S) :
    let Yv := (dirichletStateValue S).compLpL 2 (volume.restrict (Ioc 0 T)) Y;
    let Yg := (dirichletStateGradient S).compLpL 2 (volume.restrict (Ioc 0 T)) Y;
    let ηLp := (continuous_time_memLp T η hη).toLp η;
    let fLp := (continuous_time_memLp T f hf).toLp f;
    -inner ℝ Yv (timeTensor T (dirichletStateValue S ψ.dirichletState) fLp)+
      inner ℝ Yg (timeTensor T (dirichletStateGradient S ψ.dirichletState) ηLp)+
      inner ℝ (b.map (bochnerL2ProductIsometry Yv))
        (bochnerL2ProductIsometry (timeTensor T (dirichletStateValue S ψ.dirichletState) ηLp))=
      inner ℝ y0 (η 0 • dirichletStateValue S ψ.dirichletState)+inner ℝ U (timeTensor T
          (dirichletStateValue S ψ.dirichletState) ηLp) := by
  intro Yv Yg ηLp fLp
  let weakEquation (v : Lp ℝ 2 (volume.restrict S))
      (P : Lp ℝ 2 ((volume.restrict (Ioc 0 T)).prod (volume.restrict S))) : Prop :=
    -inner ℝ Yv (timeTensor T v fLp)+
      inner ℝ Yg (timeTensor T (dirichletStateGradient S ψ.dirichletState) ηLp)+
      inner ℝ (b.map (bochnerL2ProductIsometry Yv)) P =
        inner ℝ y0 (η 0 • v)+inner ℝ U (timeTensor T v ηLp)
  let identity (v : Lp ℝ 2 (volume.restrict S)) :=
    weakEquation v (bochnerL2ProductIsometry (timeTensor T v ηLp))
  have raw := hid 1 (fun _ => η) (fun _ => f) (fun _ => ψ) (fun _ => hη) (fun _ => hf)
    (fun _ => hd)
  dsimp only at raw
  have one : identity (ψ.toLp (volume.restrict S)) :=
    (congrArg (weakEquation (ψ.toLp (volume.restrict S)))
      (singleTestMultiplier hTpos η f hη hf hd ψ)).mpr (by simpa only [Fin.sum_univ_one] using raw)
  exact (congrArg identity ψ.dirichletState_value).mpr one

theorem FiniteDirichletControlIdentity.all_energy_tests
    {T : ℝ} (hTpos : 0 < T) {S : Set (SpatialCoordinates d)} (hS : IsOpen S)
    [IsFiniteMeasure (volume.restrict S)]
    {b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod (volume.restrict S))}
    {y0 : Lp ℝ 2 (volume.restrict S)}
    {Y : Lp (DirichletEnergyState S) 2 (volume.restrict (Ioc 0 T))}
    {U : Lp (Lp ℝ 2 (volume.restrict S)) 2 (volume.restrict (Ioc 0 T))}
    (hid : FiniteDirichletControlIdentity T S b y0 Y U)
    (η f : ℝ → ℝ) (hη : ContinuousOn η (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hd : ∀ t, t ∈ Icc 0 T → HasDerivWithinAt η (f t) (Icc 0 T) t)
    (w : DirichletEnergyState S) :
    let Yv := (dirichletStateValue S).compLpL 2 (volume.restrict (Ioc 0 T)) Y;
    let Yg := (dirichletStateGradient S).compLpL 2 (volume.restrict (Ioc 0 T)) Y;
    let ηLp := (continuous_time_memLp T η hη).toLp η;
    let fLp := (continuous_time_memLp T f hf).toLp f;
    -inner ℝ Yv (timeTensor T (dirichletStateValue S w) fLp)+
      inner ℝ Yg (timeTensor T (dirichletStateGradient S w) ηLp)+
      inner ℝ (b.map (bochnerL2ProductIsometry Yv))
        (bochnerL2ProductIsometry (timeTensor T (dirichletStateValue S w) ηLp))=
      inner ℝ y0 (η 0 • dirichletStateValue S w)+inner ℝ U (timeTensor T
          (dirichletStateValue S w) ηLp) := by
  intro Yv Yg ηLp fLp
  have htest := fun ψ : SpatialTest S => hid.spatial_test hTpos η f hη hf hd ψ
  have hdense := exists_dirichlet_test_sequence (d := d) (S := S) hS w
  obtain ⟨ψ,hψ⟩ := hdense
  have hvη : Continuous (fun w : DirichletEnergyState S => timeTensor T
      (dirichletStateValue S w) ηLp) :=
    ((timeTensor (H :=
      Lp ℝ 2 (volume.restrict S)) T).flip ηLp).continuous.comp (dirichletStateValue S).continuous
  have hvf : Continuous (fun w : DirichletEnergyState S => timeTensor T
      (dirichletStateValue S w) fLp) :=
    ((timeTensor (H :=
      Lp ℝ 2 (volume.restrict S)) T).flip fLp).continuous.comp (dirichletStateValue S).continuous
  have hgη : Continuous (fun w : DirichletEnergyState S => timeTensor T
      (dirichletStateGradient S w) ηLp) :=
    ((timeTensor (H :=
      Lp (DerivativeFiber d 1) 2 (volume.restrict S)) T).flip ηLp).continuous.comp
          (dirichletStateGradient S).continuous
  have hp := bochnerL2ProductIsometry.continuous.comp hvη
  have hl := (((continuous_const (y := Yv)).inner (𝕜 := ℝ) hvf).neg.add
    ((continuous_const (y := Yg)).inner (𝕜 := ℝ) hgη)).add
    ((continuous_const (y := b.map (bochnerL2ProductIsometry Yv))).inner (𝕜 := ℝ) hp)
  have hr := ((continuous_const (y := y0)).inner (𝕜 :=
    ℝ) ((dirichletStateValue S).continuous.const_smul (η 0))).add
    ((continuous_const (y := U)).inner (𝕜 := ℝ) hvη)
  exact (isClosed_eq hl hr).mem_of_tendsto hψ (Eventually.of_forall (fun n => htest (ψ n)))

end Papers.arxiv_2610_02983
