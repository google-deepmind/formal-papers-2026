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

public import Papers.arxiv_2610_02983.Spatial.HigherCoefficientForm
public import Papers.arxiv_2610_02983.Spatial.HigherDirichletProduct
public import Papers.arxiv_2610_02983.Spatial.CoefficientConjugationError
public import Papers.arxiv_2610_02983.Weights.IntrinsicConjugation
/-! Original coercivity implies the uniform lower bound for the actual
allowed exponential weights on the full H₀ᵐ space. -/
public noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
namespace Papers.arxiv_2610_02983
variable {d m : ℕ} {S : Set (SpatialCoordinates d)}

theorem higherDirichlet_smoothProduct_exists (hS : IsOpen S)
    (w : BoundedMultiplier (volume.restrict S)) (hw : BoundedSmoothOn w.value S)
    (u : HigherDirichletEnergy S m) :
    ∃ z : HigherDirichletEnergy S m,
      WeakSobolevJet.value (higherDirichletToJet S m z)=w.map (WeakSobolevJet.value
          (higherDirichletToJet S m u)) := by
  have hm := boundedSmooth_map_mem_higherDirichlet hS w hw
    (WeakSobolevJet.value (higherDirichletToJet S m u)) u.property
  have he := (conformingEmbed_range (m := m) (S := S) (higherDirichletSubspace S m)
    (higherDirichletSubspace_sobolev S m)).ge hm
  exact he

variable {ν : Measure (SpatialCoordinates d)} [IsFiniteMeasureOnCompacts ν]
  [IsLocallyFiniteMeasure ν]

omit [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν] in
theorem allowedWeight_inverse_relative_uniform (hS : IsOpen S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    {ρ : SpatialCoordinates d → ℝ} (hρ : BoundedSmoothOn ρ S) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q → ∀ τ eta : ℝ, |eta|=1 →
      ∀ w : BoundedMultiplier ν, w.value=(fun x => q^τ*Real.exp (q*(eta*ρ x))) →
      BoundedSmoothOn w.value S ∧ ∃ ξ : BoundedMultiplier ν, BoundedSmoothOn ξ.value S ∧
        (∀ᵐ x ∂ν, w.value x*ξ.value x=1) ∧
        (∀ l : List (Fin d), l.length ≤ m → ∀ᵐ x ∂ν,
          |ξ.value x*wordDerivative l w.value x| ≤ C*q^l.length) ∧
        (∀ l : List (Fin d), l.length ≤ m → ∀ᵐ x ∂ν,
          |w.value x*wordDerivative l ξ.value x| ≤ C*q^l.length) := by
  have hUniformBound := hρ.allowedWeight_word_uniform hS m
  let C := hUniformBound.choose
  have hUniformBoundSpec := hUniformBound.choose_spec
  have hC := hUniformBoundSpec.1
  have hbound := hUniformBoundSpec.2
  refine ⟨C,hC,?_⟩
  intro q hq τ eta heta w hw
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hi := hρ.allowedWeight hS hq (-τ) (-eta) (by simpa using heta)
  let ξ := intrinsicWordMultiplier hS hν hi []
  have hξ : ξ.value=(fun x => q^(-τ)*Real.exp (q*((-eta)*ρ x))) := by
    exact wordDerivative_nil _
  have hinv (x : SpatialCoordinates d) : w.value x*ξ.value x=1 := by
    rw [hw,hξ,Real.rpow_neg hq0.le]
    dsimp only
    have he : q*(-eta*ρ x)=-(q*(eta*ρ x)) := by ring
    rw [he,Real.exp_neg]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hq0 τ)]
  have hwS : BoundedSmoothOn w.value S := by rw [hw]; exact hρ.allowedWeight hS hq τ eta heta
  have hξS : BoundedSmoothOn ξ.value S := by rw [hξ]; exact hi
  refine ⟨hwS,ξ,hξS,Filter.Eventually.of_forall hinv,?_,?_⟩
  · intro l hl
    filter_upwards [hν] with x hx
    have hb := hbound q hq τ eta heta l hl x hx
    have hpos : 0 < ξ.value x := by rw [hξ]; positivity
    rw [abs_mul,abs_of_pos hpos,hw]
    calc
      _ ≤ ξ.value x*(C*q^l.length*(q^τ*Real.exp (q*(eta*ρ x)))) :=
        mul_le_mul_of_nonneg_left hb hpos.le
      _ = C*q^l.length := by
        rw [←congrFun hw x]
        calc
          _ = (C*q^l.length)*(w.value x*ξ.value x) := by ring
          _ = _ := by rw [hinv,mul_one]
  · intro l hl
    filter_upwards [hν] with x hx
    have hb := hbound q hq (-τ) (-eta) (by simpa using heta) l hl x hx
    have hpos : 0 < w.value x := by rw [hw]; positivity
    rw [abs_mul,abs_of_pos hpos,hξ]
    calc
      _ ≤ w.value x*(C*q^l.length*(q^(-τ)*Real.exp (q*((-eta)*ρ x)))) :=
        mul_le_mul_of_nonneg_left hb hpos.le
      _ = C*q^l.length := by rw [←congrFun hξ x,mul_left_comm,hinv,mul_one]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem absorb_conjugation_error {L R H M B δ E c₀ x y : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hB : 0 ≤ B) (hδeq : (1 + B) * δ = c₀ / 2)
    (hprod : L * R ≤ δ * H ^ 2 + E * M ^ 2) (herr : |x - y| ≤ B * L * R) (hcoer : c₀ * H * H ≤ y) :
    c₀/2*H^2-((1+B)*E)*M^2 ≤ x := by
  have hsmall : B*L*R ≤ c₀/2*H^2+((1+B)*E)*M^2 := by
    calc
      B*L*R ≤ (1+B)*(L*R) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hL hR)
      _ ≤ (1+B)*(δ*H^2+E*M^2) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by rw [mul_add, ← mul_assoc, hδeq]; ring
  have hdiff := (abs_le.mp (herr.trans hsmall)).1
  linarith only [hcoer, hdiff]

private theorem scaledNorm_lower_of_energy {N H M D I G c₀ C x : ℝ}
    (hN : 0 ≤ N) (hH : 0 ≤ H) (hM : 0 ≤ M) (hD : 0 ≤ D) (hI : 0 ≤ I)
    (hG : G = 2 * (D * I) ^ 2) (hcG : 0 < c₀ / (2 * G)) (hGeq : (c₀ / (2 * G)) * G = c₀ / 2)
    (hNH : N ≤ (D * I) * (H + M)) (hform : c₀ / 2 * H ^ 2 - C * M ^ 2 ≤ x) :
    (c₀/(2*G))*N^2-(C+c₀/2)*M^2 ≤ x := by
  have hN2 : N^2 ≤ G*(H^2+M^2) := by
    have hh := (sq_le_sq₀ hN (mul_nonneg (mul_nonneg hD hI) (add_nonneg hH hM))).mpr hNH
    rw [mul_pow] at hh
    have hs : (H+M)^2 ≤ 2*(H^2+M^2) := by nlinarith only [sq_nonneg (H-M)]
    exact hh.trans (calc
      _ ≤ (D*I)^2*(2*(H^2+M^2)) := mul_le_mul_of_nonneg_left hs (sq_nonneg (D*I))
      _ = _ := by rw [hG]; ring)
  have hscaled := mul_le_mul_of_nonneg_left hN2 hcG.le
  rw [← mul_assoc, hGeq, mul_add] at hscaled
  linarith only [hform, hscaled]

theorem higherCoefficientForm_allowedWeight_lower
    (hΩ : IsBoundedLipschitzDomain S F) {ρ : SpatialCoordinates d → ℝ}
    (hρ : BoundedSmoothOn ρ S)
    (a : MultiDerivativeIndex d m → MultiDerivativeIndex d m →
      BoundedMultiplier (volume.restrict S))
    (hcoer : ∃ c > (0 : ℝ), ∀ u : HigherDirichletEnergy S m, c * ‖u‖ * ‖u‖ ≤
      higherCoefficientForm S m a u u) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ q : ℝ, 1 ≤ q → ∀ τ eta : ℝ, |eta|=1 →
      ∀ w : BoundedMultiplier (volume.restrict S),
        w.value=(fun x => q^τ*Real.exp (q*(eta*ρ x))) →
      ∀ v z : HigherDirichletEnergy S m,
        WeakSobolevJet.value (higherDirichletToJet S m z)=
          w.map (w.map (WeakSobolevJet.value (higherDirichletToJet S m v))) →
        c*(WeakSobolevJet.weightedNorm q w (higherDirichletToJet S m v))^2-
          C*(q^m*w.seminorm (WeakSobolevJet.value (higherDirichletToJet S m v)))^2 ≤
          higherCoefficientForm S m a v z := by
  have hS := hΩ.isOpen
  have hν : ∀ᵐ x ∂volume.restrict S, x ∈ S := ae_restrict_mem hS.measurableSet
  let c₀ := hcoer.choose
  have hc₀ := hcoer.choose_spec.1
  have hcoercive := hcoer.choose_spec.2
  have hrelative := allowedWeight_inverse_relative_uniform hS hν hρ m
  let J := hrelative.choose
  have hJ := hrelative.choose_spec.1
  have hweights := hrelative.choose_spec.2
  have huniform := intrinsic_allowedWeight_parameterNorm_uniform (n := m) hS hν hρ
  let D := huniform.choose
  have hD := huniform.choose_spec.1
  have hconjugate := huniform.choose_spec.2
  have hinterpolation := WeakSobolevJet.boundedLipschitz_parameter_interpolation hΩ m
  let I := hinterpolation.choose
  have hI := hinterpolation.choose_spec.1
  have hinterpolate := hinterpolation.choose_spec.2
  let A := ∑ α, ∑ β, (a α β).bound
  have hA : 0 ≤ A := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => (a α β).bound_nonneg
  let K := (2:ℝ)^m*J
  have hK : 0 ≤ K := mul_nonneg (by positivity) hJ.le
  let B := A*K*(K+2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let B₁ := 1+B
  have hB₁ : 0 < B₁ := by dsimp [B₁]; positivity
  let δ := c₀/(2*B₁)
  have hδ : 0 < δ := div_pos hc₀ (mul_pos (by norm_num) hB₁)
  have hδeq : B₁*δ=c₀/2 := by dsimp [δ]; field_simp
  have habsorption := WeakSobolevJet.boundedLipschitz_lowerParameter_product_small hΩ m hδ
  let E := habsorption.choose
  have hE := habsorption.choose_spec.1
  have hlower := habsorption.choose_spec.2
  let G := 2*(D*I)^2
  have hG : 0 < G := by dsimp [G]; positivity
  have hcG : 0 < c₀/(2*G) := div_pos hc₀ (mul_pos (by norm_num) hG)
  have hGeq : (c₀/(2*G))*G=c₀/2 := by field_simp
  refine ⟨c₀/(2*G),hcG,B₁*E+c₀/2,by positivity,?_⟩
  intro q hq τ eta heta w hw v z hz
  have hwitness := hweights q hq τ eta heta w hw
  have hwS := hwitness.1
  let ξ := hwitness.2.choose
  have hξspec := hwitness.2.choose_spec
  have hξS := hξspec.1
  have hinv := hξspec.2.1
  have hbw := hξspec.2.2.1
  have hbξ := hξspec.2.2.2
  have hproduct := higherDirichlet_smoothProduct_exists hS w hwS v
  let u := hproduct.choose
  have hu := hproduct.choose_spec
  let ju := higherDirichletToJet S m u
  let jv := higherDirichletToJet S m v
  let jz := higherDirichletToJet S m z
  let L := WeakSobolevJet.lowerParameterNorm q ju
  let R := WeakSobolevJet.parameterNorm q BoundedMultiplier.one ju
  let H := ‖u‖
  let M := q^m*‖WeakSobolevJet.value ju‖
  let N := WeakSobolevJet.weightedNorm q w jv
  have hq0 := zero_le_one.trans hq
  have hL : 0 ≤ L := WeakSobolevJet.lowerParameterNorm_nonneg hq0 ju
  have hR : 0 ≤ R := WeakSobolevJet.parameterNorm_nonneg hq0 _ ju
  have hH : 0 ≤ H := norm_nonneg _
  have hM : 0 ≤ M := mul_nonneg (pow_nonneg hq0 _) (norm_nonneg _)
  have hN : 0 ≤ N := WeakSobolevJet.weightedNorm_nonneg q w jv
  have hn : ‖ju‖ ≤ H := SobolevHilbert.toJet_norm_le u.val
  have hi : ∀ᵐ x ∂volume.restrict S, ξ.value x*w.value x=1 :=
    hinv.mono fun x hx => by rw [mul_comm]; exact hx
  have hv : WeakSobolevJet.value jv=ξ.map (WeakSobolevJet.value ju) := by
    rw [hu]
    exact (ξ.map_inverse w hi _).symm
  have hz' : WeakSobolevJet.value jz=w.map (WeakSobolevJet.value ju) := by rw [hu]; exact hz
  have herr := coefficientJetForm_smooth_conjugation_error hS hν a w ξ hwS hξS hinv hq hJ.le
    hbw hbξ ju jv jz hv hz'
  have hprod : L*R ≤ δ*H^2+E*M^2 :=
    (hlower q hq ju).trans (add_le_add (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) hH).mpr hn) hδ.le) le_rfl)
  have hform : c₀/2*H^2-((1+B)*E)*M^2 ≤ higherCoefficientForm S m a v z :=
    absorb_conjugation_error hL hR hB hδeq hprod herr (hcoercive u)
  have hIP₀ : R ≤ I*(‖ju‖+M) := by
    simpa only [R,M,WeakSobolevJet.parameterNorm,BoundedMultiplier.one_seminorm]
      using hinterpolate q hq ju
  have hIP : R ≤ I*(H+M) :=
    hIP₀.trans (mul_le_mul_of_nonneg_left (add_le_add hn le_rfl) (zero_le_one.trans hI))
  have hNP : N ≤ D*R := (WeakSobolevJet.weightedNorm_le_parameterNorm hq0 w jv).trans
    (hconjugate q hq τ eta heta w hw jv ju hu).2
  have hNH : N ≤ (D*I)*(H+M) := hNP.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hIP hD.le)
  have hm : q^m*w.seminorm (WeakSobolevJet.value jv)=M := by
    dsimp [M]
    rw [hu]
    rfl
  exact (congrArg (fun t : ℝ => (c₀/(2*G))*N^2-((1+B)*E+c₀/2)*t^2) hm).le.trans
    (scaledNorm_lower_of_energy hN hH hM hD.le (zero_le_one.trans hI) rfl hcG hGeq hNH hform)


theorem higherCoefficientForm_closure_weighted_coercivity
    (hΩ : IsBoundedLipschitzDomain S F) {ρ : SpatialCoordinates d → ℝ}
    (hρ : SmoothOnClosure ρ S)
    (a : MultiDerivativeIndex d m → MultiDerivativeIndex d m →
      BoundedMultiplier (volume.restrict S))
    (hcoer : ∃ c > (0 : ℝ), ∀ u : HigherDirichletEnergy S m, c * ‖u‖ * ‖u‖ ≤
      higherCoefficientForm S m a u u) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ q : ℝ, 1 ≤ q → ∀ τ eta : ℝ, |eta|=1 →
      ∀ w : BoundedMultiplier (volume.restrict S),
        w.value=(fun x => q^τ*Real.exp (q*(eta*ρ x))) →
      ∀ v : HigherDirichletEnergy S m, ∃ z : HigherDirichletEnergy S m,
        WeakSobolevJet.value (higherDirichletToJet S m z)=
          w.map (w.map (WeakSobolevJet.value (higherDirichletToJet S m v))) ∧
        c*(WeakSobolevJet.weightedNorm q w (higherDirichletToJet S m v))^2-
          C*(q^m*w.seminorm (WeakSobolevJet.value (higherDirichletToJet S m v)))^2 ≤
          higherCoefficientForm S m a v z := by
  have hρb := hρ.boundedSmoothOn hΩ.isBounded
  have hestimate := higherCoefficientForm_allowedWeight_lower hΩ hρb a hcoer
  let c := hestimate.choose
  have hc := hestimate.choose_spec.1
  let C := hestimate.choose_spec.2.choose
  have hC := hestimate.choose_spec.2.choose_spec.1
  have hbound := hestimate.choose_spec.2.choose_spec.2
  refine ⟨c,hc,C,hC,?_⟩
  intro q hq τ eta heta w hw v
  have hwS : BoundedSmoothOn w.value S := by
    rw [hw]; exact hρb.allowedWeight hΩ.isOpen hq τ eta heta
  have hfirst := higherDirichlet_smoothProduct_exists hΩ.isOpen w hwS v
  let u := hfirst.choose
  have hu := hfirst.choose_spec
  have hsecond := higherDirichlet_smoothProduct_exists hΩ.isOpen w hwS u
  let z := hsecond.choose
  have hz := hsecond.choose_spec
  have hz' : WeakSobolevJet.value (higherDirichletToJet S m z)=
      w.map (w.map (WeakSobolevJet.value (higherDirichletToJet S m v))) := by rw [hz,hu]
  exact ⟨z,hz',hbound q hq τ eta heta w hw v z hz'⟩

end Papers.arxiv_2610_02983
