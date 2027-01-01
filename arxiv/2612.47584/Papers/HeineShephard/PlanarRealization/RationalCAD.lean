/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

/- Rational root counts and cell descriptions adapt work of the Tau Ceti contributors
   under Apache 2.0. See THIRD_PARTY.md and licenses/TauCeti/LICENSE. -/

public import Papers.HeineShephard.PlanarRealization.DegenerateProbes
public import Papers.HeineShephard.PlanarRealization.Probe
public import TauCeti.Algebra.Polynomial.RealClosed.RootsBelow
public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Stack.RootCount
public import TauCeti.RingTheory.Polynomial.Reductum
public import TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex

namespace Papers.HeineShephard

/-! # The six off-diagonal mixed areas

For prescribed off-diagonal entries we can take the first three bodies
to be segments. When two of those probes are parallel we can take all
four to be segments. This gives a criterion on the six mixed areas alone.
-/

@[expose] public section OffDiagonal
noncomputable section
open Matrix Finset
namespace Planar

variable {B C : Mat 4}

theorem Triangle.reindex (h : Triangle B) (hb : B.IsSymm) (φ : Equiv.Perm (Fin 4)) :
    Triangle (B.submatrix φ φ) := by
  have h' (i j k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
      (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
      B (φ i) (φ j) * B (φ k) (φ l) ≤
        B (φ i) (φ k) * B (φ j) (φ l) + B (φ i) (φ l) * B (φ j) (φ k) :=
    h.distinct hb (φ.injective.ne hij) (φ.injective.ne hik) (φ.injective.ne hil)
      (φ.injective.ne hjk) (φ.injective.ne hjl) (φ.injective.ne hkl)
  constructor
  · apply h' 0 1 2 3 <;> decide
  constructor
  · have he := h' 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [symm_entry hb (φ 2) (φ 1)] at he
    exact he
  · have he := h' 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [symm_entry hb (φ 3) (φ 1),symm_entry hb (φ 3) (φ 2)] at he
    exact he

theorem Triangle.congr (ht : Triangle B) (h : ∀ i j, i ≠ j → C i j = B i j) : Triangle C := by
  unfold Triangle X Y Z
  rw [h 0 1 (by decide),h 2 3 (by decide),h 0 2 (by decide),h 1 3 (by decide),
    h 0 3 (by decide),h 1 2 (by decide)]
  exact ht

theorem hollow_degenerate (hb : B.IsSymm) (hn : Nonnegative B) (hz : ∀ i, B i i = 0)
    (ht : Triangle B) (hd : D B = 0) : Realized B := by
  have relabel (φ : Equiv.Perm (Fin 4)) (hp : B (φ 0) (φ 1) ≠ 0)
      (h12 : B (φ 1) (φ 2) = 0) : Realized B := by
    apply Realized.of_reindex φ
    refine two_probes_realize (symm_reindex hb _) (hn.reindex _) ⟨hz _,hz _,hz _⟩
      (lt_of_le_of_ne (hn _ _) hp.symm) h12 ((ht.reindex hb φ).eq_xy h12) ?_
    rw [submatrix_apply,submatrix_apply,hz,mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (hn _ _)) (hn _ _)
  by_cases h01 : B 0 1 = 0
  · by_cases h12 : B 1 2 = 0
    · by_cases h02 : B 0 2 = 0
      · exact parallel_probes hb hn ⟨hz _,hz _,hz _⟩ h01 h02 h12
      · apply relabel (Equiv.swap 1 2)
        · simpa [Equiv.swap_apply_def] using h02
        · simpa [Equiv.swap_apply_def,symm_entry hb 2 1] using h12
    · apply relabel (Equiv.swap 0 2)
      · simpa [Equiv.swap_apply_def,symm_entry hb 2 1] using h12
      · simpa [Equiv.swap_apply_def,symm_entry hb 1 0] using h01
  · by_cases h12 : B 1 2 = 0
    · exact relabel (Equiv.refl _) h01 h12
    · have h02 : B 0 2 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right h12)).resolve_left h01
      apply relabel (Equiv.swap 0 1)
      · simpa [Equiv.swap_apply_def,symm_entry hb 1 0] using h01
      · simpa [Equiv.swap_apply_def] using h02

/-- Keep the off-diagonal entries and set the diagonal to (0,0,0,a). -/
def completion (B : Mat 4) (a : ℝ) : Mat 4 :=
  Matrix.of fun i j => if i = j then (if i = 3 then a else 0) else B i j

theorem completion_off (B : Mat 4) (a : ℝ) (i j : Fin 4) (h : i ≠ j) :
    completion B a i j = B i j := by simp [completion,h]

theorem completion_symm (hb : B.IsSymm) (a : ℝ) : (completion B a).IsSymm := by
  ext i j
  rw [transpose_apply]
  by_cases h : i = j
  · rw [h]
  · rw [completion_off _ _ _ _ (Ne.symm h),completion_off _ _ _ _ h,symm_entry hb]

theorem completion_nonneg (hn : Nonnegative B) {a : ℝ} (ha : 0 ≤ a) :
    Nonnegative (completion B a) := by
  intro i j
  simp only [completion,of_apply]
  split_ifs <;> first | exact ha | exact le_rfl | exact hn _ _

theorem Triangle.complete (ht : Triangle B) (hb : B.IsSymm) (hn : Nonnegative B) :
    ∃ a : ℝ, Realized (completion B a) := by
  rcases (mul_nonneg (mul_nonneg (hn 0 1) (hn 0 2)) (hn 1 2)).eq_or_lt with hd | hd
  · refine ⟨0,hollow_degenerate (completion_symm hb _) (completion_nonneg hn le_rfl)
      (fun i => by simp [completion]) (ht.congr (completion_off B _)) ?_⟩
    norm_num [D,completion]
    simpa using hd.symm
  obtain ⟨p,q,r,hp,hq,hr,hx,hy,hz⟩ := Probes.split ht
  change 0 < D B at hd
  let a := 2*Probes.S p q r / D B
  have ha : 0 ≤ a := by unfold a Probes.S; positivity
  have hD : D (completion B a) = D B := by norm_num [D,completion]
  have he : D (completion B a) * completion B a 3 3 = 2*Probes.S p q r := by
    rw [hD,show completion B a 3 3 = a from rfl]
    exact mul_div_cancel₀ _ hd.ne'
  refine ⟨a,Probes.realize (completion_symm hb a) (completion_nonneg hn ha)
    (hD.trans_gt hd) (by norm_num [ThreeProbes,completion]) ?_⟩
  rw [he,show X (completion B a) = X B by norm_num [X,completion],
    show Y (completion B a) = Y B by norm_num [Y,completion],
    show Z (completion B a) = Z B by norm_num [Z,completion],hx,hy,hz]
  exact Probes.hexagon hp hq hr

/-- The six prescribed off-diagonal entries have mixed-area realizations
exactly when the three products satisfy the triangle inequalities. -/
theorem six_off_diagonal (hb : B.IsSymm) (hn : Nonnegative B) :
    (∃ K : Tuple 4, ∀ i j, i ≠ j → mixedMatrix K i j = B i j) ↔ Triangle B := by
  constructor
  · rintro ⟨K,hK⟩
    exact (Realized.triangle (A := mixedMatrix K) ⟨K,rfl⟩).congr fun i j h => (hK i j h).symm
  · intro ht
    obtain ⟨a,K,hK⟩ := ht.complete hb hn
    exact ⟨K, by rw [hK]; exact completion_off _ _⟩

end Planar

end
end OffDiagonal

/-! # Cumulative horizontal lengths and their integrals

The sign of the slope on the leftward chain is reversed when passing from
the internal track coordinates to the ordinary slope in the statement of
Lemma 3.3. All the integrals below are Lebesgue integrals over the full line.
-/

@[expose] public section SlopeIntegral
noncomputable section
open Finset MeasureTheory
namespace Planar

variable {n l s t : ℕ} {m : Vec n} {B : Mat n}

/-- A real integral, recording its integrability as well as its value. -/
def HasIntegral (f : ℝ → ℝ) (a : ℝ) : Prop :=
  Integrable f ∧ (∫ x, f x) = a

namespace HasIntegral

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem add (hf : HasIntegral f a) (hg : HasIntegral g b) :
    HasIntegral (fun u => f u + g u) (a + b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem sub (hf : HasIntegral f a) (hg : HasIntegral g b) :
    HasIntegral (fun u => f u - g u) (a - b) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

theorem mul (hf : HasIntegral f a) (x y : ℝ) :
    HasIntegral (fun u => x * f u * y) (x * a * y) :=
  ⟨(hf.1.const_mul x).mul_const y, by rw [integral_mul_const, integral_const_mul, hf.2]⟩

theorem sum {ι : Type} [Fintype ι] {F : ι → ℝ → ℝ} {c : ι → ℝ}
    (h : ∀ i, HasIntegral (F i) (c i)) :
    HasIntegral (fun u => ∑ i, F i u) (∑ i, c i) := by
  have hi : ∀ i ∈ univ, Integrable (F i) := fun i _ => (h i).1
  exact ⟨integrable_finsetSum _ hi, (integral_finsetSum _ hi).trans
    (sum_congr rfl fun i _ => (h i).2)⟩

theorem interval (a b c : ℝ) :
    HasIntegral ((Set.Ico a b).indicator fun _ => c) (max (b-a) 0 * c) := by
  constructor
  · rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by simp)
  · rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico, smul_eq_mul]

theorem jump (r a : ℝ) :
    HasIntegral (fun u => (if r ≤ u then a else 0) - (if 0 ≤ u then a else 0)) (-(a*r)) := by
  convert (interval r 0 a).sub (interval 0 r a) using 1
  · funext u
    by_cases hr : r ≤ u <;> by_cases hu : 0 ≤ u <;>
      simp [Set.indicator, hr, hu, not_lt.mpr, lt_of_not_ge]
  · rcases le_total 0 r with hr | hr
    · rw [max_eq_right (sub_nonpos.mpr hr), sub_zero, max_eq_left hr]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hr), sub_zero, max_eq_right hr]
      ring

theorem cross (r s a b : ℝ) :
    HasIntegral (fun u => (if r ≤ u then a else 0) * (b - if s ≤ u then b else 0) +
      (a - if r ≤ u then a else 0) * (if s ≤ u then b else 0)) (a*b*|r-s|) := by
  convert (interval r s (a*b)).add (interval s r (a*b)) using 1
  · funext u
    by_cases hr : r ≤ u <;> by_cases hs : s ≤ u <;>
      simp [Set.indicator, hr, hs, ← not_le]
  · rcases le_total r s with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h)]
      ring

end HasIntegral

/-- Horizontal lengths of edges whose ordinary slopes are at most `u`.
Use σ = 1 on the lower and σ = -1 on the upper chain. -/
def Track.profile (T : Track m l) (σ u : ℝ) (i : Fin n) : ℝ :=
  ∑ k, if σ * T.r k ≤ u then T.a k i else 0

theorem Track.meanIntegral (T : Track m l) (σ : ℝ) (i : Fin n) :
    HasIntegral (fun u => T.profile σ u i - if 0 ≤ u then m i else 0) (-(σ*T.rise i)) := by
  convert HasIntegral.sum (fun k => HasIntegral.jump (σ*T.r k) (T.a k i)) using 1
  · funext u
    rw [sum_sub_distrib]
    by_cases h : 0 ≤ u <;> simp [profile, h, T.total]
  · rw [sum_neg_distrib, rise, mul_sum]
    exact congrArg Neg.neg (sum_congr rfl fun _ _ => by ring)

theorem Track.pairIntegral (T : Track m l) {σ : ℝ} (hσ : |σ| = 1) (i j : Fin n) :
    HasIntegral (fun u => H m (T.profile σ u) i j) (T.distanceSum i j) := by
  convert HasIntegral.sum (fun a => HasIntegral.sum fun b =>
    HasIntegral.cross (σ*T.r a) (σ*T.r b) (T.a a i) (T.a b j)) using 1
  · funext u
    unfold H profile
    rw [← T.total i, ← T.total j, ← sum_sub_distrib, ← sum_sub_distrib,
      mul_comm (∑ b, if σ * T.r b ≤ u then T.a b j else 0), sum_mul, sum_mul,
      ← sum_add_distrib]
    simp only [mul_sum, sum_add_distrib]
  · simp only [distanceSum, ← mul_sub, abs_mul, hσ, one_mul]

/-- The quadratic expression Hₘ(z)(x) for a single slope gap. -/
def cutValue (m z x : Vec n) : ℝ := (∑ i, x i*z i) * ((∑ i, x i*m i) - ∑ i, x i*z i)

theorem cutValue_eq (m z x : Vec n) :
    2 * cutValue m z x = ∑ i, ∑ j, x i * H m z i j * x j := by
  unfold cutValue H
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  let F := fun i j => x i * z i * (x j * (m j-z j))
  have he (i j : Fin n) :
      x i * (z i * (m j - z j) + z j * (m i - z i)) * x j = F i j + F j i := by
    unfold F
    ring
  simp_rw [he, sum_add_distrib]
  rw [sum_comm (f := fun i j => F j i)]
  unfold F
  simp_rw [← mul_sum, ← sum_mul]
  ring

theorem Boundary.integrals (P : Boundary B s t) (x : Vec n) :
    (∀ i, HasIntegral (fun u => P.lo.profile 1 u i - P.hi.profile (-1) u i) 0) ∧
    HasIntegral (fun u => cutValue P.m (P.lo.profile 1 u) x +
      cutValue P.m (P.hi.profile (-1) u) x) (2 * quad B x) := by
  constructor
  · intro i
    convert (P.lo.meanIntegral 1 i).sub (P.hi.meanIntegral (-1) i) using 1
    · funext u
      ring
    · linarith [P.closed i]
  have pair (i j : Fin n) : HasIntegral (fun u => H P.m (P.lo.profile 1 u) i j +
      H P.m (P.hi.profile (-1) u) i j) (4 * B i j) := by
    rw [P.dist]
    exact (P.lo.pairIntegral (by simp) i j).add (P.hi.pairIntegral (by simp) i j)
  convert (HasIntegral.sum fun i =>
    HasIntegral.sum fun j => (pair i j).mul (x i) (x j)).mul (1/2) 1 using 1
  · funext u
    simp only [mul_add, add_mul, sum_add_distrib, ← cutValue_eq]
    ring
  · unfold quad
    simp_rw [mul_one, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

open VolumePolynomials.PlanarEdges

/-- Lemma 3.3 for a polygonal tuple with its actual edge representations.
This also covers degenerate polygons and repeated or zero edge lengths. -/
theorem cumulative_lengths (K : Tuple n) (L : Track m s) (U : Track m t)
    (h : ∀ i, Represents (K i) (edgeFamily L U i)) (x : Vec n) :
    (∀ i, HasIntegral (fun u => L.profile 1 u i - U.profile (-1) u i) 0) ∧
    HasIntegral (fun u => cutValue m (L.profile 1 u) x + cutValue m (U.profile (-1) u) x)
      (2 * quad (mixedMatrix K) x) := by
  rw [represented_matrix h]
  exact (boundaryOfTracks L U fun i => (h i).balance).integrals x

end Planar

end
end SlopeIntegral

/-! # Sign tests over the rationals

A set is semialgebraic over ℚ when it is given by a Boolean condition on
the signs of finitely many rational-coefficient polynomials, evaluated at
**real** arguments. We keep this distinction even during projection.
-/

@[expose] public section RationalSigns
noncomputable section
open MvPolynomial TauCeti
namespace Planar

variable {σ τ α β ι : Type}

/-- Description by the signs of finitely many polynomials with rational coefficients. -/
def IsSemialgebraicOverQ (s : Set (σ → ℝ)) : Prop :=
  ∃ F : Finset (MvPolynomial σ ℚ), ∃ Φ : (F → SignType) → Prop,
    s = {x | Φ fun p => SignType.sign (eval₂Hom (algebraMap ℚ ℝ) x p.val)}

namespace RationalSigns

/-- Evaluate rational multivariate polynomials at real coordinates. -/
abbrev ev (x : σ → ℝ) := eval₂Hom (algebraMap ℚ ℝ) x

/-- Two points have identical signs on every polynomial in the given family. -/
def Agree (F : Finset (MvPolynomial σ ℚ)) (x y : σ → ℝ) : Prop :=
  ∀ p ∈ F, SignType.sign (ev x p) = SignType.sign (ev y p)

/-- A statistic determined by finitely many polynomial signs. -/
def Controlled (f : (σ → ℝ) → α) : Prop :=
  ∃ F : Finset (MvPolynomial σ ℚ), ∀ x y, Agree F x y → f x = f y

variable {x y : σ → ℝ} {f : (σ → ℝ) → α} {g : (σ → ℝ) → β}

theorem Agree.mono {F G : Finset (MvPolynomial σ ℚ)} (h : Agree G x y) (hs : F ⊆ G) :
    Agree F x y := fun p hp => h p (hs hp)

theorem Controlled.const (a : α) : Controlled (fun _ : σ → ℝ => a) :=
  ⟨∅, fun _ _ _ => rfl⟩

theorem Controlled.map (h : Controlled f) {u : (σ → ℝ) → β}
    (hu : ∀ x y, f x = f y → u x = u y) : Controlled u := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, fun x y ha => hu x y (hF x y ha)⟩

theorem Controlled.join (hf : Controlled f) (hg : Controlled g)
    {γ : Type} {u : (σ → ℝ) → γ}
    (hu : ∀ x y, f x = f y → g x = g y → u x = u y) : Controlled u := by
  classical
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨F ∪ G, fun x y ha => hu x y (hF _ _ (ha.mono Finset.subset_union_left))
    (hG _ _ (ha.mono Finset.subset_union_right))⟩

theorem Controlled.pair (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun x => (f x, g x)) := hf.join hg fun _ _ h k => Prod.ext h k

theorem Controlled.finite [Finite ι] {u : (σ → ℝ) → ι → α}
    (hu : ∀ i, Controlled (fun x => u x i)) : Controlled u := by
  classical
  let := Fintype.ofFinite ι
  choose F hF using hu
  refine ⟨Finset.univ.biUnion F, fun x y ha => funext fun i => hF i x y (ha.mono ?_)⟩
  exact fun p hp => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩

theorem Controlled.reindex (hf : Controlled f) (j : σ → τ) :
    Controlled (fun z : τ → ℝ => f (z ∘ j)) := by
  classical
  obtain ⟨F, hF⟩ := hf
  refine ⟨F.image (rename j), fun x y ha => hF _ _ ?_⟩
  intro p hp
  simpa only [ev, eval₂Hom_rename] using ha _ (Finset.mem_image_of_mem (rename j) hp)

theorem agree_iff (F : Finset (MvPolynomial σ ℚ)) :
    Agree F x y ↔ (fun p : F => SignType.sign (ev x p.val)) =
      (fun p : F => SignType.sign (ev y p.val)) :=
  ⟨fun h => funext fun p => h _ p.property, fun h p hp => congrFun h ⟨p, hp⟩⟩

theorem controlled_iff {s : Set (σ → ℝ)} :
    Controlled (fun x => x ∈ s) ↔ IsSemialgebraicOverQ s := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F, fun v => ∃ x ∈ s, (fun p : F => SignType.sign (ev x p.val)) = v, ?_⟩
    ext x
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, he⟩ =>
      (hF y x ((agree_iff _).mpr he)).mp hy⟩
  · rintro ⟨F, Φ, rfl⟩
    exact ⟨F, fun x y ha => congrArg Φ ((agree_iff F).mp ha)⟩

theorem semialgebraic {s : Set (σ → ℝ)} (h : IsSemialgebraicOverQ s) :
    IsSemialgebraic s := by
  obtain ⟨F, Φ, rfl⟩ := h
  simpa only [eval_map, coe_eval₂Hom] using
    isSemialgebraic_setOf_sign_eval (fun p : F => MvPolynomial.map (algebraMap ℚ ℝ) p.val) Φ

theorem Controlled.sign (p : MvPolynomial σ ℚ) :
    Controlled (fun x => SignType.sign (ev x p)) := by
  classical
  exact ⟨{p}, fun x y ha => ha p (Finset.mem_singleton_self _)⟩

theorem Controlled.zero (p : MvPolynomial σ ℚ) :
    Controlled (fun x => ev x p = 0) := by
  apply (Controlled.sign p).map
  intro x y h
  rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]

theorem Controlled.nonneg (p : MvPolynomial σ ℚ) :
    Controlled (fun x => 0 ≤ ev x p) := by
  apply (Controlled.sign p).map
  intro x y h
  rw [← not_lt, ← not_lt, ← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, h]

end RationalSigns
end Planar

end
end RationalSigns

/-! # Rational sign tests for specialized root counts

The method is that of the Tau Ceti real-algebraic geometry library,
`Semialgebraic/RootCount` and `Semialgebraic/SharedRoots`.
By applying its signed subresultant theorem to the real specializations
of a family over ℚ, all auxiliary polynomials remain over ℚ.
-/

@[expose] public section RootSigns
noncomputable section
open Polynomial
namespace Planar.RationalSigns
variable {σ : Type}

/-- Polynomials in one variable with rational multivariate polynomial coefficients. -/
abbrev Family (σ : Type) := (MvPolynomial σ ℚ)[X]

theorem Controlled.vanish (P : Family σ) :
    Controlled (fun x => fun j : ℕ => (P.map (ev x)).coeff j = 0) := by
  apply Controlled.map
    (Controlled.finite (u := fun x (i : Fin (P.natDegree+1)) => ev x (P.coeff i) = 0)
      fun _ => Controlled.zero _)
  intro x y h
  funext j
  by_cases hj : j < P.natDegree + 1
  · simp only [coeff_map]
    exact congrFun h ⟨j, hj⟩
  · simp [coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega)]

theorem Controlled.null (P : Family σ) : Controlled (fun x => P.map (ev x) = 0) := by
  apply (Controlled.vanish P).map
  intro x y h
  have he (q : ℝ[X]) : q = 0 ↔ ∀ j, q.coeff j = 0 :=
    ⟨fun eqn => by simp [eqn], fun hz => by ext j; simp [hz]⟩
  rw [he, he]
  exact congrArg (fun f : ℕ → Prop => ∀ i, f i) h

theorem Controlled.degree (P : Family σ) : Controlled (fun x => (P.map (ev x)).natDegree) := by
  apply (Controlled.vanish P).map
  intro x y h
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact (congrFun h j).mpr (coeff_eq_zero_of_natDegree_lt hj)
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact (congrFun h j).mp (coeff_eq_zero_of_natDegree_lt hj)

theorem Controlled.pmv (L : List (MvPolynomial σ ℚ)) :
    Controlled (fun x => (L.map (ev x)).permanencesMinusVariations) := by
  classical
  refine ⟨L.toFinset, fun x y h => List.permanencesMinusVariations_congr ?_⟩
  simp only [List.map_map]
  exact List.map_congr_left fun p hp => h p (List.mem_toFinset.mpr hp)

/-- A single rational list works on the entire degree-`d` stratum. -/
def countList (P : Family σ) (d : ℕ) : List (MvPolynomial σ ℚ) :=
  let Q := P.reductum (d + 1)
  (List.range (d + 1)).reverse.map (signedPsc Q (derivative Q) d (d - 1))

theorem root_count {P : Family σ} {x : σ → ℝ} {d : ℕ}
    (hd : (P.map (ev x)).natDegree = d) :
    ((P.map (ev x)).roots.toFinset.card : ℤ) =
      ((countList P d).map (ev x)).permanencesMinusVariations := by
  rw [card_roots_toFinset_eq_permanencesMinusVariations_signedPsc, natDegree_derivative, hd]
  have he : P.map (ev x) = (P.reductum (d + 1)).map (ev x) := by
    rw [← hd, map_reductum_natDegree_map_add_one]
  rw [he, derivative_map]
  apply congrArg List.permanencesMinusVariations
  unfold countList
  rw [List.map_map]
  exact List.map_congr_left fun _ _ => signedPsc_map_map _ _ _ _ _ _

theorem Controlled.rootCount (P : Family σ) :
    Controlled (fun x => (P.map (ev x)).roots.toFinset.card) := by
  apply (Controlled.degree P).join
    (Controlled.finite (u := fun x (i : Fin (P.natDegree+1)) =>
      ((countList P i).map (ev x)).permanencesMinusVariations) fun _ => Controlled.pmv _)
  intro x y hd hs
  have h := congrFun hs ⟨(P.map (ev x)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩
  exact Int.ofNat_inj.mp ((root_count (P := P) (x := x) rfl).trans
    (h.trans (root_count hd.symm).symm))

/-- Number of distinct members of the finite set strictly below a. -/
def below (a : ℝ) (S : Finset ℝ) : ℕ := (S.filter (· < a)).card

theorem Controlled.belowCount (P : Family σ) (T : MvPolynomial σ ℚ) :
    Controlled (fun x => below (ev x T) (P.map (ev x)).roots.toFinset) := by
  classical
  let Q := P.comp (C T - Polynomial.X ^ 2)
  have hcount (x : σ → ℝ) (h : P.map (ev x) ≠ 0) :
      (Q.map (ev x)).roots.toFinset.card = 2 * below (ev x T) (P.map (ev x)).roots.toFinset +
        if ev x (P.eval T) = 0 then 1 else 0 := by
    simp only [Q, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, card_roots_toFinset_comp_C_sub_X_sq h, IsRoot.def,
      eval_map_apply, below]
  apply (Controlled.null P).join (Controlled.rootCount Q)
  -- The parity term also detects a root at the endpoint.
  intro x y hn hc
  by_cases h : P.map (ev x) = 0
  · simp [h, hn.mp h, below]
  rw [hcount x h, hcount y (mt hn.mpr h)] at hc
  split_ifs at hc <;> omega

end Planar.RationalSigns

end
end RootSigns

/-! # Rational descriptions of ordered sections and sectors

The signs control which univariate families are nonzero on each fiber.
Therefore one can count shared distinct roots using a product over just
the nonzero families, with no assumptions about collisions or multiplicity.
-/

@[expose] public section SharedSigns
noncomputable section
open Polynomial
namespace Planar.RationalSigns

variable {σ : Type} {n : ℕ}

/-- Root membership and the count of distinct roots below the test point. -/
def status (a : ℝ) (S : Finset ℝ) : Prop × ℕ := (a ∈ S, below a S)

theorem Controlled.statusOne (P : Family σ) (T : MvPolynomial σ ℚ) :
    Controlled (fun x => status (ev x T) (P.map (ev x)).roots.toFinset) := by
  apply Controlled.pair _ (Controlled.belowCount _ _)
  apply (Controlled.null P).join (Controlled.zero (P.eval T))
  intro x y hn ht
  simp only [Multiset.mem_toFinset, mem_roots', IsRoot.def, eval_map_apply, ne_eq, hn, ht]

/-- Union of the real root sets of the specialized univariate polynomials. -/
def jointRoots (F : Finset (Family σ)) (x : σ → ℝ) : Finset ℝ :=
  F.biUnion fun P => (P.map (ev x)).roots.toFinset

theorem jointRoots_eq (F A : Finset (Family σ)) (hAF : A ⊆ F) (x : σ → ℝ)
    (hA : ∀ P ∈ F, P ∈ A ↔ P.map (ev x) ≠ 0) :
    jointRoots F x = ((∏ P ∈ A, P).map (ev x)).roots.toFinset := by
  classical
  have hne : ∀ P ∈ A, P.map (ev x) ≠ 0 := fun P hp => (hA P (hAF hp)).mp hp
  rw [Polynomial.map_prod, roots_prod _ _ (Finset.prod_ne_zero_iff.mpr hne)]
  ext r
  simp only [jointRoots, Finset.mem_biUnion, Multiset.mem_toFinset, Multiset.mem_bind,
    Finset.mem_val]
  exact ⟨fun ⟨P, hp, hr⟩ => ⟨P, (hA P hp).mpr (ne_zero_of_mem_roots hr), hr⟩,
    fun ⟨P, hp, hr⟩ => ⟨P, hAF hp, hr⟩⟩

theorem Controlled.statusJoint (F : Finset (Family σ)) (T : MvPolynomial σ ℚ) :
    Controlled (fun x => status (ev x T) (jointRoots F x)) := by
  classical
  apply (Controlled.finite (u := fun x (P : F) => P.val.map (ev x) = 0)
    fun _ => Controlled.null _).join
    (Controlled.finite (u := fun x (A : F.powerset) =>
      status (ev x T) ((∏ P ∈ A.val, P).map (ev x)).roots.toFinset)
      fun _ => Controlled.statusOne _ _)
  intro x y hz hs
  let A := F.filter fun P => P.map (ev x) ≠ 0
  have hAF : A ⊆ F := Finset.filter_subset _ _
  have hx (P : Family σ) (hP : P ∈ F) : P ∈ A ↔ P.map (ev x) ≠ 0 := by simp [A, hP]
  have hy (P : Family σ) (hP : P ∈ F) : P ∈ A ↔ P.map (ev y) ≠ 0 :=
    (hx P hP).trans (not_congr (Iff.of_eq (congrFun hz ⟨P,hP⟩)))
  rw [jointRoots_eq F A hAF x hx, jointRoots_eq F A hAF y hy]
  exact congrFun hs ⟨A, Finset.mem_powerset.mpr hAF⟩

theorem Controlled.cylinder (F : Finset (Family (Fin n))) :
    Controlled (fun y : Fin (n+1) → ℝ => status (y 0) (jointRoots F (Fin.tail y))) := by
  classical
  let lift := (MvPolynomial.rename (R := ℚ) (Fin.succ (n := n))).toRingHom
  have he (P : Family (Fin n)) (y : Fin (n+1) → ℝ) :
      (P.map lift).map (ev y) = P.map (ev (Fin.tail y)) := by
    ext j
    simp only [coeff_map, lift, ev, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.eval₂Hom_rename]
    rfl
  convert Controlled.statusJoint (F.image (fun P => P.map lift)) (MvPolynomial.X 0) using 1
  funext y
  simp only [jointRoots, Finset.image_biUnion, he]
  simp [ev]

end Planar.RationalSigns

end
end SharedSigns

/-! # Cylindrical decomposition with rational defining polynomials

We refine the Tau Ceti CAD existence theorem. Collins projection and
delineability already work with a coefficient homomorphism into ℝ.
The extra invariant here is that each cell and its projection have
rational sign descriptions.
-/

@[expose] public section RationalCAD
noncomputable section
open MvPolynomial TauCeti Set
namespace Planar.RationalSigns

variable {n : ℕ}

theorem Controlled.stack {F : Finset (Family (Fin n))} {C : Set (Fin n → ℝ)}
    (hC : Controlled (fun x => x ∈ C))
    (D : Delineation fun (p : F) (x : C) => p.val.map (ev x.val))
    {E : Set (Fin (n + 1) → ℝ)} (hE : E ∈ stackCells C D.root) :
    Controlled (fun y => y ∈ E) := by
  classical
  have hroots (x : C) : jointRoots F x.val = Finset.univ.image (fun i => D.root i x) := by
    ext a
    simp only [jointRoots, Finset.mem_biUnion, Multiset.mem_toFinset, Polynomial.mem_roots',
      Finset.mem_image, Finset.mem_univ, true_and]
    simpa only [Set.mem_range, Set.mem_ofPred_eq, Subtype.exists, exists_prop] using
      (Set.ext_iff.mp (D.range_root x) a).symm
  have tag : ∃ P : Prop × ℕ → Prop, ∀ y, y ∈ E ↔ Fin.tail y ∈ C ∧
      P (status (y 0) (jointRoots F (Fin.tail y))) := by
    rcases mem_stackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨fun s => s.1 ∧ s.2 = i.val, fun y => ?_⟩
      rw [mem_image_cylinder]
      by_cases hy : Fin.tail y ∈ C
      · simp only [hy, true_and, exists_true_left]
        rw [hroots ⟨Fin.tail y, hy⟩]
        exact mem_sectionSet_iff_mem_image_card_lt i _ (D.strictMono_root _)
      · simp [hy]
    · refine ⟨fun s => ¬s.1 ∧ s.2 = j.val, fun y => ?_⟩
      rw [mem_image_cylinder]
      by_cases hy : Fin.tail y ∈ C
      · simp only [hy, true_and, exists_true_left]
        rw [hroots ⟨Fin.tail y, hy⟩]
        exact mem_sectorSet_iff_notMem_image_card_lt j _ (D.strictMono_root _)
      · simp [hy]
  obtain ⟨P, hP⟩ := tag
  apply (hC.reindex Fin.succ).join (Controlled.cylinder F)
  intro x y hxy ht
  change (Fin.tail x ∈ C) = (Fin.tail y ∈ C) at hxy
  rw [hP, hP, hxy, ht]

/-- Lift one cylindrical decomposition and retain rational descriptions of
all cells, including their projections. -/
theorem lift_CAD (F : Finset (MvPolynomial (Fin (n + 1)) ℚ))
    {D : Set (Set (Fin n → ℝ))} (hd : IsCAD n D)
    (hr : ∀ C ∈ D, Controlled (fun x => x ∈ C))
    (hi : ∀ p ∈ (F.image (finSuccEquiv ℚ n)).collinsProjection, ∀ C ∈ D,
      SignInvariant (fun x => eval₂ (algebraMap ℚ ℝ) x p) C) :
    ∃ K, IsCAD (n+1) K ∧ Set.image Fin.tail '' K = D ∧
      ∀ E ∈ K, Controlled (fun x => x ∈ E) ∧
        ∀ p ∈ F, SignInvariant (fun x => eval₂ (algebraMap ℚ ℝ) x p) E := by
  classical
  apply hd.exists_succ_of_forall_exists_stack
  intro C hC
  obtain ⟨A⟩ := nonempty_delineation_of_signInvariant_collinsProjection
    (F := F.image (finSuccEquiv ℚ n)) (φ := algebraMap ℚ ℝ) (hd.isConnected hC).isPreconnected
    fun p hp => hi p hp C hC
  exact ⟨A.count, A.root, A.isSemialgebraicStack (hd.isSemialgebraic hC),
    fun E hE => ⟨(hr C hC).stack A hE, fun p hp =>
      A.signInvariant_eval₂_of_mem_stackCells (Finset.mem_image_of_mem _ hp) hE⟩⟩

theorem rational_CAD (F : Finset (MvPolynomial (Fin n) ℚ)) :
    ∃ K, IsCAD n K ∧ (∀ E ∈ K, Controlled (fun x => x ∈ E)) ∧
      ∀ p ∈ F, ∀ E ∈ K, SignInvariant (fun x => eval₂ (algebraMap ℚ ℝ) x p) E := by
  classical
  induction n with
  | zero =>
    refine ⟨{univ}, .zero, ?_, ?_⟩
    · rintro E (rfl : E = univ)
      exact Controlled.const True
    · intro p hp E hE
      apply signInvariant_def.mpr
      intro x hx y hy
      rw [Subsingleton.elim x y]
  | succ n ih =>
    obtain ⟨D, hd, hr, hi⟩ := ih (F.image (finSuccEquiv ℚ n)).collinsProjection
    obtain ⟨K, hk, _, h⟩ := lift_CAD F hd hr hi
    exact ⟨K, hk, fun E hE => (h E hE).1, fun p hp E hE => (h E hE).2 p hp⟩

/-- Projection onto the last `n` coordinates preserves rational sign tests. -/
theorem Controlled.tail {s : Set (Fin (n + 1) → ℝ)} (hs : Controlled (fun x => x ∈ s)) :
    Controlled (fun y => y ∈ Fin.tail '' s) := by
  classical
  obtain ⟨F, hF⟩ := hs
  obtain ⟨D, hd, hr, hi⟩ := rational_CAD (F.image (finSuccEquiv ℚ n)).collinsProjection
  obtain ⟨K, hk, hD, h⟩ := lift_CAD F hd hr hi
  let := hk.finite.fintype
  apply Controlled.map (Controlled.finite (u := fun x (E : K) => x ∈ Fin.tail '' E.val)
    fun E => hr _ (hD ▸ mem_image_of_mem _ E.property))
  have go (x y : Fin n → ℝ)
      (he : (fun E : K => x ∈ Fin.tail '' E.val) = fun E : K => y ∈ Fin.tail '' E.val)
      (hx : x ∈ Fin.tail '' s) : y ∈ Fin.tail '' s := by
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨E, ⟨hE, huE⟩, _⟩ := hk.isPartition.2 u
    obtain ⟨v, hvE, rfl⟩ := (congrFun he ⟨E, hE⟩).mp (mem_image_of_mem _ huE)
    exact ⟨v, (hF u v fun p hp => signInvariant_def.mp ((h E hE).2 p hp) u huE v hvE).mp hu, rfl⟩
  exact fun x y he => propext ⟨go x y he, go y x he.symm⟩

end Planar.RationalSigns

end
end RationalCAD

end Papers.HeineShephard
