/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierScalarObservedFrame
public import Papers.fourier_ten_percent.FourierScalarWindowCalibration
public import Papers.fourier_ten_percent.RandomColorOneBasis
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The old eligible two-basis frame and its spectral window. All geometry
is evaluated on the actual record, before drawing the next reveal mask. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarOldGeometry
open Finset Matrix RandomHermitianBorder RandomHermitianGap RandomColorVariance
  RandomColorSpectralWindow FourierScalarObservedFrame FourierScalarWindowChart
  FourierScalarWindowCalibration
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] {J : ℕ}

private def full (U : Matrix I I ℂ) : Matrix I (Bool×I) ℂ :=
  fun i a => if a.1 then Uᴴ i a.2 else (1:Matrix I I ℂ) i a.2

private theorem full_gram (U : Matrix I I ℂ) (hU : U ∈ unitary (Matrix I I ℂ)) :
    full U * (full U)ᴴ = (2:ℂ) • (1:Matrix I I ℂ) := by
  have unit : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have ht : (1:Matrix I I ℂ) * (1:Matrix I I ℂ)ᴴ = 1 := by simp
  ext i j
  change (∑ z : Bool × I, full U i z * star (full U j z)) = _
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  change (Uᴴ * (Uᴴ)ᴴ) i j + ((1:Matrix I I ℂ)*(1:Matrix I I ℂ)ᴴ) i j = _
  rw [conjTranspose_conjTranspose,unit,ht, two_smul]
  rfl

theorem eligible_norm_sq (U : Matrix I I ℂ) (hU : U ∈ unitary (Matrix I I ℂ)) (r : Record I J) :
    ‖eligible U r‖^2 ≤ 2 := by
  let D : Matrix (Bool×I) (Bool×I) ℂ := diagonal (fun z => if (r z.2).isNone then 1 else 0)
  have cap : ‖D‖ ≤ 1 := by
    unfold D
    rw [euclidean_norm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
    intro z
    cases r z.2 <;> simp
  have eq : eligible U r = full U * D := by
    ext i z
    rw [Matrix.mul_diagonal]
    cases h : r z.2 <;> simp [full,eligible,h]
  have max : ‖eligible U r‖ ≤ ‖full U‖ := by
    rw [eq]
    exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_right
      (by rw [l2_opNorm_def]; exact norm_nonneg _) cap)
  apply (pow_le_pow_left₀ (by rw [l2_opNorm_def]; exact norm_nonneg _) max 2).trans
  rw [←norm_gram,full_gram U hU,norm_smul]
  have oneCap : ‖(1:Matrix I I ℂ)‖ ≤ (1:ℝ) := by nontriviality Matrix I I ℂ; simp
  simpa using (mul_le_mul_of_nonneg_left oneCap (norm_nonneg (2:ℂ)))

private theorem window_norm {A : Matrix H H ℂ} (h : A.IsHermitian) (g : ℝ) (E : Matrix H I ℂ) :
    ‖F h g E‖ ≤ ‖E‖ := by
  let q : InFin h g ↪ H := (inIndex h g).toEmbedding.trans (Function.Embedding.subtype _)
  let U := (h.eigenvectorUnitary : Matrix H H ℂ)
  have hU : ‖Uᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    nontriviality Matrix H H ℂ
    exact (CStarRing.norm_coe_unitary h.eigenvectorUnitary).le
  have restrict : ‖F h g E‖ ≤ ‖Uᴴ*E‖ := by
    have z := norm_columns q (Uᴴ*E)ᴴ
    rw [l2_opNorm_conjTranspose] at z
    change ‖(Uᴴ*E).submatrix q id‖ ≤ _
    rw [←l2_opNorm_conjTranspose,conjTranspose_submatrix]
    exact z
  exact restrict.trans ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left
    (by rw [l2_opNorm_def]; exact norm_nonneg _) hU))

omit [DecidableEq I] [Fintype H] [DecidableEq H] in
theorem site_gram_sum (Z : Matrix H (Bool × I) ℂ) : ∑ i, atSite Z i*(atSite Z i)ᴴ = Z*Zᴴ := by
  ext a b
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,atSite,submatrix_apply,id_eq,
    Fintype.sum_prod_type]
  rw [sum_comm]

theorem window_covariance {A : Matrix I I ℂ} (h : A.IsHermitian) (g : ℝ)
    (U : Matrix I I ℂ) (hU : U ∈ unitary (Matrix I I ℂ)) (r : Record I J) :
    let Z := F h g (eligible U r)
    ((2:ℂ) • 1 - ∑ i, atSite Z i*(atSite Z i)ᴴ).PosSemidef := by
  intro Z
  rw [site_gram_sum]
  have cap : ‖Z*Zᴴ‖ ≤ 2 := by
    rw [norm_gram]
    exact (pow_le_pow_left₀ (by rw [l2_opNorm_def]; exact norm_nonneg _)
        (window_norm h g _) 2).trans
      (eligible_norm_sq U hU r)
  have pos := positive_shift (posSemidef_self_mul_conjTranspose Z).isHermitian.neg
    (by simpa using cap : ‖-(Z*Zᴴ)‖ ≤ 2)
  simpa only [shift,Complex.ofReal_ofNat,sub_eq_add_neg,add_comm] using pos

/-- A cutoff test in the actual two-column site gives its observed window leverage. -/
theorem site_leverage {A : Matrix I I ℂ} (h : A.IsHermitian) (U : Matrix I I ℂ) (r : Record I J)
    {g K ℓ : ℝ} (hg : 0 ≤ g) (hgK : g < K) (hK : ∀ j, |h.eigenvalues j| ≤ K) (hℓ : 0 ≤ ℓ)
    (k : ℕ) (i : I) (test : ‖(atSite (eligible U r) i)ᴴ * (spectral h (cutoff K g)) ^ k *
          atSite (eligible U r) i‖ ≤ ℓ) :
    ‖(atSite (F h g (eligible U r)) i)ᴴ * atSite (F h g (eligible U r)) i‖ ≤ ℓ := by
  let E := atSite (eligible U r) i
  let M := Eᴴ * (spectral h (cutoff K g))^k * E
  have hm : M.IsHermitian := by
    apply isHermitian_conjTranspose_mul_mul
    apply Matrix.IsHermitian.pow
    unfold spectral
    apply isHermitian_mul_mul_conjTranspose
    apply FourierScalarRevealPencil.diag_herm
  have psd := positive_shift hm.neg (by simpa using test : ‖-M‖ ≤ ℓ)
  have psd' : ((ℓ:ℂ) • 1 - M).PosSemidef := by simpa only [shift,sub_eq_add_neg,add_comm] using psd
  have cap := window_leverage h E hg hgK hK k psd'
  rw [compressed_window] at cap
  exact norm_le_of_psd_cap (posSemidef_conjTranspose_mul_self _) hℓ cap

theorem inactive_window {A : Matrix I I ℂ} (h : A.IsHermitian) (g : ℝ) (U : Matrix I I ℂ)
    (r : Record I J) (i : I) (hi : (r i).isSome) : atSite (F h g (eligible U r)) i = 0 := by
  ext j b
  cases hc : r i with
  | none => simp [hc] at hi
  | some _ => simp [atSite,F,Matrix.mul_apply,eligible,hc]

theorem inactive_poly (D U : Matrix I I ℂ) (r : Record I J) (a b : Bool) (i j : I)
    (inactive : (r i).isSome ∨ (r j).isSome) :
    ((eligible U r)ᴴ*D*eligible U r) (a,i) (b,j) = 0 := by
  rcases inactive with hi | hj
  · cases ei : r i with
    | none => simp [ei] at hi
    | some _ => simp [Matrix.mul_apply,conjTranspose_apply,eligible,ei]
  · cases ej : r j with
    | none => simp [ej] at hj
    | some _ => simp [Matrix.mul_apply,eligible,ej]

theorem inactive_offsite (D U : Matrix I I ℂ) (r : Record I J) (a b : Bool) (i j : I)
    (inactive : (r i).isSome ∨ (r j).isSome) :
    offSite ((eligible U r)ᴴ*D*eligible U r) (a,i) (b,j) = 0 := by
  simp [offSite,inactive_poly D U r a b i j inactive]

/-- Removing all equal-site blocks costs at most twice the operator norm. -/
theorem offsite_norm (P : Matrix (Bool × I) (Bool × I) ℂ) : ‖offSite P‖ ≤ 2*‖P‖ := by
  let q (i : I) : Bool ↪ Bool×I := ⟨fun b => (b,i), fun _ _ h => congrArg Prod.fst h⟩
  let D (i : I) := P.submatrix (q i) (q i)
  have blocks : offSite P = P - blockDiagonal D := by
    ext ⟨a,i⟩ ⟨b,j⟩
    have atSiteIndex (c : Bool) (k : I) : q k c = (c, k) := rfl
    by_cases eq : i=j <;> simp [offSite,blockDiagonal_apply,D,atSiteIndex,eq,submatrix_apply]
  have cap : ‖blockDiagonal D‖ ≤ ‖P‖ := by
    have m := RandomColorOneBasis.norm_all_values (id:I→I) Function.surjective_id D
    change ‖blockDiagonal D‖=‖D‖ at m
    rw [m,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun i => norm_submatrix (q i) P
  rw [blocks]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Uniform deterministic paving norm for the inverse polynomial of the eligible pencil. -/
theorem offSite_polynomial_norm {A : Matrix I I ℂ} (h : A.IsHermitian)
    (U : Matrix I I ℂ) (hU : U ∈ unitary (Matrix I I ℂ)) (r : Record I J)
    {K : ℝ} (hK : 0 < K) (cap : ∀ i, |h.eigenvalues i| ≤ K) (k : ℕ) :
    let E := eligible U r
    ‖offSite (Eᴴ * spectral h (fun z => inverseTest K z k) * E)‖ ≤ 4*(Real.sqrt k/K) := by
  intro E
  let S := spectral h (fun z => inverseTest K z k)
  let c := Real.sqrt k/K
  have hc : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) hK.le
  have bound : ‖S‖ ≤ c := by
    change ‖(h.eigenvectorUnitary : Matrix I I ℂ) *
      realDiag (fun i => inverseTest K (h.eigenvalues i) k) *
          star (h.eigenvectorUnitary : Matrix I I ℂ)‖ ≤ c
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem h.eigenvectorUnitary.2),
      CStarRing.norm_mem_unitary_mul _ h.eigenvectorUnitary.2]
    unfold realDiag
    rw [euclidean_norm_diagonal,pi_norm_le_iff_of_nonneg hc]
    intro i
    rw [Complex.norm_real,Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) hc).mp
    simpa only [c,sq_abs,div_pow,Real.sq_sqrt (Nat.cast_nonneg k)] using
      inverseTest_envelope hK (cap i) k
  have compressed : ‖Eᴴ*S*E‖ ≤ 2*c := by
    calc
      _ ≤ ‖Eᴴ*S‖*‖E‖ := l2_opNorm_mul _ _
      _ ≤ (‖Eᴴ‖*‖S‖)*‖E‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
        (by rw [l2_opNorm_def]; exact norm_nonneg _)
      _ = ‖E‖^2*‖S‖ := by rw [l2_opNorm_conjTranspose]; ring
      _ ≤ _ := mul_le_mul (eligible_norm_sq U hU r) bound (norm_nonneg _) (by norm_num)
  have eq := offsite_norm (Eᴴ*S*E)
  change ‖offSite (Eᴴ*S*E)‖ ≤ 4*c
  linarith

/-- Uniform spectrum bound for the stage matrix, independent of the old record. -/
theorem history_spectrum (U : Matrix I I ℂ) (hU : U ∈ unitary (Matrix I I ℂ)) (r : Record I J)
    {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (t : ℝ) (i : I) :
    |(history_herm U r e t).eigenvalues i| ≤ 2+|t| := by
  apply (abs_eigen_le_norm _ _).trans
  let D := realDiag (fun i => (r i).elim e (fun z => FourierScalarRevealPencil.atom z.2))
  have cap : ‖D‖ ≤ 1 := by
    unfold D realDiag
    rw [euclidean_norm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    cases hj : r j with
    | none => simpa [hj,Option.elim,abs_of_nonneg he] using he'
    | some z => cases hz : z.2 <;> simp [hj,Option.elim,FourierScalarRevealPencil.atom,hz]
  have same : ‖Uᴴ*D*U‖ = ‖D‖ := by
    change ‖star U*D*U‖=‖D‖
    rw [CStarRing.norm_mul_mem_unitary _ hU,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU)]
  have scalar : ‖((-t:ℝ):ℂ) • (1:Matrix I I ℂ)‖ ≤ |t| := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_neg]
    have oneCap : ‖(1:Matrix I I ℂ)‖ ≤ (1:ℝ) := by nontriviality Matrix I I ℂ; simp
    exact mul_le_of_le_one_right (abs_nonneg _) oneCap
  change ‖(D+Uᴴ*D*U)+((-t:ℝ):ℂ) • 1‖ ≤ _
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by linarith)) scalar)

end FourierScalarOldGeometry

end

end Papers.fourier_ten_percent
