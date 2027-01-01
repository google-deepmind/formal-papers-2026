module

/-
Formalization of:
  Zejia Chen, Chunyang Wang, Xinyuan Zhang,
  "Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold"
  (arXiv:2610.40510v2, 2026), https://arxiv.org/abs/2610.40510.
Source sections: Appendix B (input to the proof of Lemma B.1 `lem:global-entropy-coercivity`).
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Averages over Point Stabilizers of a Symmetric Group

For a symmetric group acting by linear isometries `R` on a real inner product space, `stabAvg R B`
averages over the permutations supported on `B`. The main result `exists_stabAvg_norm_sq_ge` says
that a vector of low transposition energy keeps most of its squared norm (up to an exponential
factor with small rate) under `stabAvg R B` for some `B` missing only `k₀` points.

This replaces the hypercontractive operator and the representation theory of the symmetric group
used in the source proof of Lemma B.1. The argument is elementary: `stabMass R w m` is the mean of
`‖stabAvg R B w‖²` over `m`-subsets `B`, the Fisher--Yates identity `stabAvg_insert` relates three
consecutive masses, and Cauchy--Schwarz turns this into a recursion (`stabMass_two_step`) showing
that consecutive ratios stay close to `1`.
-/

public section
namespace Papers.arxiv_2610_40510
open scoped BigOperators Finset RealInnerProductSpace

section StabAvg
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Permutations of `ι` supported on `B`. -/
@[expose] def permsOn (B : Finset ι) : Finset (Equiv.Perm ι) :=
  Finset.univ.filter fun σ ↦ ∀ x, x ∉ B → σ x = x

/-- Average of `R σ v` over the permutations `σ` supported on `B`. -/
@[expose] noncomputable def stabAvg (R : Equiv.Perm ι →* (V →ₗ[ℝ] V)) (B : Finset ι) (v : V) : V :=
  (#(permsOn B) : ℝ)⁻¹ • ∑ σ ∈ permsOn B, R σ v

lemma mem_permsOn {B : Finset ι} {σ : Equiv.Perm ι} :
    σ ∈ permsOn B ↔ ∀ x, x ∉ B → σ x = x := by simp [permsOn]

lemma permsOn_mul {B : Finset ι} {σ τ : Equiv.Perm ι} (hσ : σ ∈ permsOn B) (hτ : τ ∈ permsOn B) :
    σ * τ ∈ permsOn B := by
  rw [mem_permsOn] at *
  intro x hx; rw [Equiv.Perm.mul_apply, hτ x hx, hσ x hx]

lemma permsOn_inv {B : Finset ι} {σ : Equiv.Perm ι} (hσ : σ ∈ permsOn B) : σ⁻¹ ∈ permsOn B := by
  rw [mem_permsOn] at *
  intro x hx; rw [Equiv.Perm.inv_eq_iff_eq, hσ x hx]

lemma permsOn_mono {B C : Finset ι} (h : C ⊆ B) : permsOn C ⊆ permsOn B := fun σ hσ ↦ by
  rw [mem_permsOn] at *
  exact fun x hx ↦ hσ x fun hxC ↦ hx (h hxC)

lemma one_mem_permsOn (B : Finset ι) : (1 : Equiv.Perm ι) ∈ permsOn B := by simp [mem_permsOn]

lemma card_permsOn_pos (B : Finset ι) : (0 : ℝ) < #(permsOn B) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, one_mem_permsOn B⟩)

lemma swap_mem_permsOn {B : Finset ι} {x y : ι} (hx : x ∈ B) (hy : y ∈ B) :
    Equiv.swap x y ∈ permsOn B := by
  rw [mem_permsOn]
  intro z hz
  exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hz (h ▸ hx)) (fun h ↦ hz (h ▸ hy))

lemma permsOn_empty : permsOn (∅ : Finset ι) = {1} := by
  ext σ; simp [mem_permsOn, Equiv.ext_iff]

variable (R : Equiv.Perm ι →* (V →ₗ[ℝ] V))

lemma stabAvg_empty (v : V) : stabAvg R ∅ v = v := by
  simp [stabAvg, permsOn_empty]

lemma stabAvg_smul (B : Finset ι) (c : ℝ) (v : V) : stabAvg R B (c • v) = c • stabAvg R B v := by
  simp only [stabAvg, map_smul, ← Finset.smul_sum, smul_comm c]

lemma stabAvg_sub (B : Finset ι) (v w : V) :
    stabAvg R B (v - w) = stabAvg R B v - stabAvg R B w := by
  simp only [stabAvg, map_sub, Finset.sum_sub_distrib, smul_sub]

lemma stabAvg_add (B : Finset ι) (v w : V) :
    stabAvg R B (v + w) = stabAvg R B v + stabAvg R B w := by
  simp only [stabAvg, map_add, Finset.sum_add_distrib, smul_add]

/-- A vector fixed by all permutations supported on `B` is fixed by the average. -/
lemma stabAvg_of_fixed {B : Finset ι} {v : V} (h : ∀ σ ∈ permsOn B, R σ v = v) :
    stabAvg R B v = v := by
  rw [stabAvg, Finset.sum_congr rfl h, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (card_permsOn_pos B).ne', one_smul]

lemma apply_stabAvg {B : Finset ι} {σ : Equiv.Perm ι} (hσ : σ ∈ permsOn B) (v : V) :
    R σ (stabAvg R B v) = stabAvg R B v := by
  simp only [stabAvg, map_smul, map_sum]
  congr 1
  refine Finset.sum_bij' (fun τ _ ↦ σ * τ) (fun τ _ ↦ σ⁻¹ * τ)
    (fun τ hτ ↦ permsOn_mul hσ hτ) (fun τ hτ ↦ permsOn_mul (permsOn_inv hσ) hτ)
    (fun τ _ ↦ by simp) (fun τ _ ↦ by simp) (fun τ _ ↦ by rw [map_mul]; rfl)

lemma stabAvg_apply {B : Finset ι} {σ : Equiv.Perm ι} (hσ : σ ∈ permsOn B) (v : V) :
    stabAvg R B (R σ v) = stabAvg R B v := by
  simp only [stabAvg]
  congr 1
  refine Finset.sum_bij' (fun τ _ ↦ τ * σ) (fun τ _ ↦ τ * σ⁻¹)
    (fun τ hτ ↦ permsOn_mul hτ hσ) (fun τ hτ ↦ permsOn_mul hτ (permsOn_inv hσ))
    (fun τ _ ↦ by simp) (fun τ _ ↦ by simp) (fun τ _ ↦ by rw [map_mul]; rfl)

lemma stabAvg_stabAvg_of_subset {B C : Finset ι} (h : C ⊆ B) (v : V) :
    stabAvg R B (stabAvg R C v) = stabAvg R B v := by
  have hsum : stabAvg R B (∑ σ ∈ permsOn C, R σ v) = ∑ σ ∈ permsOn C, stabAvg R B (R σ v) := by
    simp only [stabAvg, map_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
  conv_lhs => rw [stabAvg.eq_def R C v, stabAvg_smul, hsum,
    Finset.sum_congr rfl fun σ hσ ↦ stabAvg_apply R (permsOn_mono h hσ) v, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (card_permsOn_pos C).ne', one_smul]

lemma sum_permsOn_insert {M : Type*} [AddCommMonoid M] {C : Finset ι} {b : ι} (hb : b ∉ C)
    (F : Equiv.Perm ι → M) :
    ∑ σ ∈ permsOn (insert b C), F σ =
      ∑ z ∈ insert b C, ∑ τ ∈ permsOn C, F (Equiv.swap b z * τ) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun p _ ↦ Equiv.swap b p.1 * p.2)
    (fun σ _ ↦ (σ b, Equiv.swap b (σ b) * σ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨z, τ⟩ h
    rw [Finset.mem_product] at h
    exact permsOn_mul (swap_mem_permsOn (Finset.mem_insert_self b C) h.1)
      (permsOn_mono (Finset.subset_insert b C) h.2)
  · intro σ hσ
    have hσ' := mem_permsOn.mp hσ
    have hmem : σ b ∈ insert b C := by
      by_contra hn
      exact hn (by rw [σ.injective (hσ' _ hn)]; exact Finset.mem_insert_self b C)
    rw [Finset.mem_product]
    refine ⟨hmem, mem_permsOn.mpr fun x hx ↦ ?_⟩
    rw [Equiv.Perm.mul_apply]
    by_cases hxb : x = b
    · rw [hxb, Equiv.swap_apply_right]
    · have hxi : x ∉ insert b C := by simp [hxb, hx]
      rw [hσ' x hxi]
      exact Equiv.swap_apply_of_ne_of_ne hxb fun h ↦ hxi (h ▸ hmem)
  · rintro ⟨z, τ⟩ h
    rw [Finset.mem_product] at h
    have hτb : τ b = b := mem_permsOn.mp h.2 b hb
    simp [hτb, ← mul_assoc]
  · intro σ _
    simp [← mul_assoc]
  · rintro ⟨z, τ⟩ _
    rfl

lemma card_permsOn_insert {C : Finset ι} {b : ι} (hb : b ∉ C) :
    (#(permsOn (insert b C)) : ℝ) = (#C + 1) * #(permsOn C) := by
  have h := sum_permsOn_insert hb (fun _ ↦ (1 : ℝ))
  simpa [Finset.card_insert_of_notMem hb] using h

/-- Fisher--Yates decomposition of the average over `insert b C`. -/
lemma stabAvg_insert {C : Finset ι} {b : ι} (hb : b ∉ C) (v : V) :
    ((#C : ℝ) + 1) • stabAvg R (insert b C) v =
      stabAvg R C v + ∑ y ∈ C, R (Equiv.swap b y) (stabAvg R C v) := by
  have hC := (card_permsOn_pos C).ne'
  have hc1 : ((#C : ℝ) + 1) ≠ 0 := by positivity
  have key : ∀ z, R (Equiv.swap b z) (stabAvg R C v) =
      (#(permsOn C) : ℝ)⁻¹ • ∑ τ ∈ permsOn C, R (Equiv.swap b z * τ) v := fun z ↦ by
    simp only [stabAvg, map_smul, map_sum, map_mul]; rfl
  rw [stabAvg.eq_def R (insert b C) v, sum_permsOn_insert hb, card_permsOn_insert hb, smul_smul,
    mul_inv, ← mul_assoc, mul_inv_cancel₀ hc1, one_mul, Finset.smul_sum, Finset.sum_insert hb]
  simp only [← key, Equiv.swap_self]
  congr 1

variable (hR : ∀ σ v, ‖R σ v‖ = ‖v‖)
include hR

omit [Fintype ι] [DecidableEq ι] in
lemma inner_apply_apply (σ : Equiv.Perm ι) (v w : V) : ⟪R σ v, R σ w⟫ = ⟪v, w⟫ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
    hR, hR, hR]

omit [Fintype ι] [DecidableEq ι] in
lemma inner_apply_left (σ : Equiv.Perm ι) (v w : V) : ⟪R σ v, w⟫ = ⟪v, R σ⁻¹ w⟫ := by
  rw [← inner_apply_apply R hR σ v (R σ⁻¹ w)]
  congr 1
  change _ = (R σ * R σ⁻¹) w
  rw [← map_mul, mul_inv_cancel, map_one]; rfl

omit [Fintype ι] in
lemma inner_swap_left (x y : ι) (v w : V) :
    ⟪R (Equiv.swap x y) v, w⟫ = ⟪v, R (Equiv.swap x y) w⟫ := by
  rw [inner_apply_left R hR, Equiv.swap_inv]

lemma inner_stabAvg_left (B : Finset ι) (v w : V) : ⟪stabAvg R B v, w⟫ = ⟪v, stabAvg R B w⟫ := by
  simp only [stabAvg, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
  congr 1
  refine Finset.sum_bij' (fun σ _ ↦ σ⁻¹) (fun σ _ ↦ σ⁻¹) (fun σ h ↦ permsOn_inv h)
    (fun σ h ↦ permsOn_inv h) (fun σ _ ↦ inv_inv σ) (fun σ _ ↦ inv_inv σ)
    (fun σ _ ↦ inner_apply_left R hR σ v w)

lemma norm_stabAvg_sq (B : Finset ι) (v : V) : ‖stabAvg R B v‖ ^ 2 = ⟪v, stabAvg R B v⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_stabAvg_left R hR,
    stabAvg_stabAvg_of_subset R (Finset.Subset.refl B)]

/-- Transposition energy of `v` summed over ordered pairs of distinct points of `S`. -/
@[expose] noncomputable def swapEnergy (S : Finset ι) (v : V) : ℝ :=
  ∑ a ∈ S, ∑ b ∈ S.erase a, ‖R (Equiv.swap a b) v - v‖ ^ 2

omit hR in
omit [Fintype ι] in
lemma swapEnergy_mono {S T : Finset ι} (h : S ⊆ T) (v : V) :
    swapEnergy R S v ≤ swapEnergy R T v :=
  (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset_erase a h) fun _ _ _ ↦ by positivity).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- One-step identity for adding two points `a ≠ b` to `B`. -/
lemma two_step_identity {B : Finset ι} {v : V} {a b : ι} (ha : a ∉ B)
    (hb : b ∉ B) (hab : a ≠ b) :
    ((#B : ℝ) + 2) * ‖stabAvg R (insert b (insert a B)) v‖ ^ 2 =
      ((#B : ℝ) + 1) * ⟪stabAvg R (insert b B) v, stabAvg R (insert a B) v⟫ +
        ⟪R (Equiv.swap a b) v, stabAvg R (insert a B) v⟫ := by
  set z := stabAvg R (insert a B) v with hz
  have hb' : b ∉ insert a B := by simp [hb, hab.symm]
  have hBz : stabAvg R B z = z := stabAvg_of_fixed R fun σ hσ ↦
    apply_stabAvg R (permsOn_mono (Finset.subset_insert a B) hσ) v
  have h1 := stabAvg_insert R hb' v
  have h2 := stabAvg_insert R hb z
  rw [hBz] at h2
  rw [← hz, Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Nat.cast_add, Nat.cast_one]
    at h1
  have e1 := congrArg (fun u ↦ ⟪v, u⟫) h1
  have e2 := congrArg (fun u ↦ ⟪v, u⟫) h2
  simp only [inner_add_right, real_inner_smul_right] at e1 e2
  rw [norm_stabAvg_sq R hR, inner_stabAvg_left R hR (insert b B), inner_swap_left R hR,
    Equiv.swap_comm a b]
  linarith

/-- Lower bound for the swapped inner product by the swap defect and the averaging defect. -/
lemma inner_swap_stabAvg_ge {B : Finset ι} (v : V) (a b : ι) :
    ‖stabAvg R B v‖ ^ 2 - ‖R (Equiv.swap a b) v - v‖ ^ 2 -
        (‖v‖ ^ 2 - ‖stabAvg R B v‖ ^ 2) / 2 ≤
      ⟪R (Equiv.swap a b) v, stabAvg R B v⟫ := by
  set z := stabAvg R B v
  set w := R (Equiv.swap a b) v
  have hz : ‖z‖ ^ 2 = ⟪v, z⟫ := norm_stabAvg_sq R hR B v
  have hw : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by rw [hR]
  have h1 : ‖w - v‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real w v
  have h2 : ‖(w - v) - (v - z)‖ ^ 2 =
      ‖w - v‖ ^ 2 - 2 * ⟪w - v, v - z⟫ + ‖v - z‖ ^ 2 := norm_sub_sq_real _ _
  have h3 : ‖v - z‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, z⟫ + ‖z‖ ^ 2 := norm_sub_sq_real v z
  have h4 : ⟪w - v, v - z⟫ = ⟪w, v⟫ - ⟪w, z⟫ - (⟪v, v⟫ - ⟪v, z⟫) := by
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [real_inner_self_eq_norm_sq] at h4
  nlinarith [sq_nonneg ‖(w - v) - (v - z)‖]

/-- Two-step recursion at a fixed `B`, linearized with a free parameter `t`. -/
lemma two_step_fixed (B : Finset ι) (v : V) (t : ℝ) :
    ((#B : ℝ) + 1) * (2 * t * ∑ a ∈ Bᶜ, ‖stabAvg R (insert a B) v‖ ^ 2 - t ^ 2 * ‖v‖ ^ 2 -
          ∑ a ∈ Bᶜ, ‖stabAvg R (insert a B) v‖ ^ 2) +
        3 / 2 * ((#Bᶜ : ℝ) - 1) * ∑ a ∈ Bᶜ, ‖stabAvg R (insert a B) v‖ ^ 2 -
        swapEnergy R Finset.univ v - (#Bᶜ : ℝ) * ((#Bᶜ : ℝ) - 1) / 2 * ‖v‖ ^ 2 ≤
      ((#B : ℝ) + 2) *
        ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a, ‖stabAvg R (insert b (insert a B)) v‖ ^ 2 := by
  set z : ι → V := fun a ↦ stabAvg R (insert a B) v
  set T : ℝ := ∑ a ∈ Bᶜ, ‖z a‖ ^ 2
  have hcard : ∀ a ∈ Bᶜ, (#(Bᶜ.erase a) : ℝ) = (#Bᶜ : ℝ) - 1 := fun a ha ↦ by
    rw [Finset.card_erase_of_mem ha, Nat.cast_sub (Finset.card_pos.mpr ⟨a, ha⟩), Nat.cast_one]
  have hcross : 2 * t * T - t ^ 2 * ‖v‖ ^ 2 - T ≤
      ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a, ⟪z b, z a⟫ := by
    have h1 : ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a, ⟪z b, z a⟫ = ‖∑ a ∈ Bᶜ, z a‖ ^ 2 - T := by
      rw [← real_inner_self_eq_norm_sq, inner_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [sum_inner, ← Finset.add_sum_erase _ _ ha, real_inner_self_eq_norm_sq]; ring
    have h2 : ⟪v, ∑ a ∈ Bᶜ, z a⟫ = T := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (norm_stabAvg_sq R hR _ v).symm
    have h3 := norm_sub_sq_real (∑ a ∈ Bᶜ, z a) (t • v)
    rw [real_inner_smul_right, real_inner_comm, h2, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs] at h3
    rw [h1]
    nlinarith [sq_nonneg ‖∑ a ∈ Bᶜ, z a - t • v‖]
  have hswap : 3 / 2 * ((#Bᶜ : ℝ) - 1) * T - swapEnergy R Finset.univ v -
      (#Bᶜ : ℝ) * ((#Bᶜ : ℝ) - 1) / 2 * ‖v‖ ^ 2 ≤
        ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a, ⟪R (Equiv.swap a b) v, z a⟫ := by
    have h1 : ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a, (3 / 2 * ‖z a‖ ^ 2 - ‖R (Equiv.swap a b) v - v‖ ^ 2 -
        ‖v‖ ^ 2 / 2) ≤ ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a, ⟪R (Equiv.swap a b) v, z a⟫ :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
        have := inner_swap_stabAvg_ge R hR (B := insert a B) v a b
        linarith
    have h2 : ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a, (3 / 2 * ‖z a‖ ^ 2 - ‖R (Equiv.swap a b) v - v‖ ^ 2 -
        ‖v‖ ^ 2 / 2) = 3 / 2 * ((#Bᶜ : ℝ) - 1) * T - swapEnergy R Bᶜ v -
          (#Bᶜ : ℝ) * ((#Bᶜ : ℝ) - 1) / 2 * ‖v‖ ^ 2 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, swapEnergy]
      rw [Finset.sum_congr rfl fun a ha ↦ by rw [hcard a ha],
        Finset.sum_congr (s₁ := Bᶜ) (f := fun a ↦ (#(Bᶜ.erase a) : ℝ) * (‖v‖ ^ 2 / 2)) rfl
          fun a ha ↦ by rw [hcard a ha], ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul]
      ring
    have h3 := swapEnergy_mono R (Finset.subset_univ Bᶜ) v
    linarith
  have hsum : ((#B : ℝ) + 2) * ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a,
      ‖stabAvg R (insert b (insert a B)) v‖ ^ 2 =
        ((#B : ℝ) + 1) * ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a, ⟪z b, z a⟫ +
          ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a, ⟪R (Equiv.swap a b) v, z a⟫ := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_erase, Finset.mem_compl] at hb
    exact two_step_identity R hR (Finset.mem_compl.mp ha) hb.2 hb.1.symm
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hcross (by positivity : (0 : ℝ) ≤ (#B : ℝ) + 1)
  linarith

omit hR in
/-- Double counting of one-point extensions of `m`-subsets. -/
lemma sum_powersetCard_insert (m : ℕ) (F : Finset ι → ℝ) :
    ∑ B ∈ Finset.powersetCard m (Finset.univ : Finset ι), ∑ a ∈ Bᶜ, F (insert a B) =
      ((m : ℝ) + 1) * ∑ B ∈ Finset.powersetCard (m + 1) (Finset.univ : Finset ι), F B := by
  have h : ∑ B ∈ Finset.powersetCard (m + 1) (Finset.univ : Finset ι), ∑ _a ∈ B, F B =
      ((m : ℝ) + 1) * ∑ B ∈ Finset.powersetCard (m + 1) (Finset.univ : Finset ι), F B := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hB).2, nsmul_eq_mul]; push_cast; ring
  rw [← h, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨B, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_compl] at hp ⊢
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hp.2, hp.1.2]⟩,
      Finset.mem_insert_self a B⟩
  · rintro ⟨B, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_compl] at hp ⊢
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hp.2, hp.1.2]; omega⟩,
      Finset.notMem_erase a B⟩
  · rintro ⟨B, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_compl] at hp
    simp [Finset.erase_insert hp.2]
  · rintro ⟨B, a⟩ hp
    simp only [Finset.mem_sigma] at hp
    simp [Finset.insert_erase hp.2]
  · rintro ⟨B, a⟩ _; rfl

/-- Average of `‖stabAvg R B w‖²` over all `m`-subsets `B`. -/
@[expose] noncomputable def stabMass (w : V) (m : ℕ) : ℝ :=
  (((Fintype.card ι).choose m : ℕ) : ℝ)⁻¹ *
    ∑ B ∈ Finset.powersetCard m (Finset.univ : Finset ι), ‖stabAvg R B w‖ ^ 2

omit hR in
lemma sum_eq_choose_mul_stabMass (w : V) {m : ℕ} (hm : m ≤ Fintype.card ι) :
    ∑ B ∈ Finset.powersetCard m (Finset.univ : Finset ι), ‖stabAvg R B w‖ ^ 2 =
      ((Fintype.card ι).choose m : ℝ) * stabMass R w m := by
  rw [stabMass, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'),
    one_mul]

omit hR in
lemma stabMass_zero (w : V) : stabMass R w 0 = ‖w‖ ^ 2 := by
  simp [stabMass, stabAvg_empty]

omit [Fintype ι] [DecidableEq ι] hR in
private lemma choose_succ_real {N m : ℕ} (h : m ≤ N) :
    ((m : ℝ) + 1) * (N.choose (m + 1) : ℝ) = ((N : ℝ) - m) * (N.choose m : ℝ) := by
  have := Nat.choose_succ_right_eq N m
  have h2 : ((N.choose (m + 1) * (m + 1) : ℕ) : ℝ) = ((N.choose m * (N - m) : ℕ) : ℝ) := by
    rw [this]
  push_cast [Nat.cast_sub h] at h2
  linarith

/-- Two-step recursion for the averaged masses, linearized with a free parameter `t`. -/
lemma stabMass_two_step {w : V} {Λ : ℝ}
    (hE : ∀ B, swapEnergy R Finset.univ (stabAvg R B w) ≤ Λ * ‖stabAvg R B w‖ ^ 2) {m : ℕ}
    (hm : m + 2 ≤ Fintype.card ι) (t : ℝ) :
    let k : ℝ := (Fintype.card ι : ℝ) - m
    ((m : ℝ) + 1) * (2 * t * k * stabMass R w (m + 1) - t ^ 2 * stabMass R w m -
          k * stabMass R w (m + 1)) +
        3 / 2 * (k - 1) * k * stabMass R w (m + 1) -
        (Λ + k * (k - 1) / 2) * stabMass R w m ≤
      ((m : ℝ) + 2) * (k * (k - 1)) * stabMass R w (m + 2) := by
  intro k
  set N := Fintype.card ι
  have hc0 : (0 : ℝ) < N.choose m := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hBk : ∀ B ∈ Finset.powersetCard m (Finset.univ : Finset ι), (#Bᶜ : ℝ) = k := fun B hB ↦ by
    rw [Finset.card_compl, (Finset.mem_powersetCard.mp hB).2, Nat.cast_sub (by omega)]
  have hsum := Finset.sum_le_sum fun B (hB : B ∈ Finset.powersetCard m Finset.univ) ↦
    two_step_fixed R hR B (stabAvg R B w) t
  have hQ0 := sum_eq_choose_mul_stabMass R w (m := m) (by omega)
  have hT : ∑ B ∈ Finset.powersetCard m (Finset.univ : Finset ι), ∑ a ∈ Bᶜ,
      ‖stabAvg R (insert a B) w‖ ^ 2 = k * N.choose m * stabMass R w (m + 1) := by
    rw [sum_powersetCard_insert m fun B ↦ ‖stabAvg R B w‖ ^ 2,
      sum_eq_choose_mul_stabMass R w (by omega), ← mul_assoc, choose_succ_real (by omega)]
  have hU : ∑ B ∈ Finset.powersetCard m (Finset.univ : Finset ι), ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a,
      ‖stabAvg R (insert b (insert a B)) w‖ ^ 2 =
        k * (k - 1) * N.choose m * stabMass R w (m + 2) := by
    have h1 := sum_powersetCard_insert (ι := ι) m fun B ↦ ∑ b ∈ Bᶜ, ‖stabAvg R (insert b B) w‖ ^ 2
    have h2 : ∀ (B : Finset ι) (a : ι), Bᶜ.erase a = (insert a B)ᶜ := fun B a ↦
      (Finset.compl_insert).symm
    simp only [h2]
    rw [h1, sum_powersetCard_insert (m + 1) fun B ↦ ‖stabAvg R B w‖ ^ 2,
      sum_eq_choose_mul_stabMass R w (by omega)]
    have e1 := choose_succ_real (N := N) (m := m) (by omega)
    have e2 := choose_succ_real (N := N) (m := m + 1) (by omega)
    push_cast at e2 ⊢
    calc ((m : ℝ) + 1) * (((m : ℝ) + 1 + 1) * (((N.choose (m + 1 + 1) : ℕ) : ℝ) *
          stabMass R w (m + 1 + 1)))
        = ((m : ℝ) + 1) * ((((m : ℝ) + 1 + 1) * (N.choose (m + 1 + 1) : ℝ)) *
            stabMass R w (m + 2)) := by ring_nf
      _ = (((m : ℝ) + 1) * (N.choose (m + 1) : ℝ)) * ((N : ℝ) - (m + 1)) *
            stabMass R w (m + 2) := by rw [e2]; ring
      _ = _ := by rw [e1]; ring
  have hL : ∑ B ∈ Finset.powersetCard m (Finset.univ : Finset ι),
      (((m : ℝ) + 1) * (2 * t * ∑ a ∈ Bᶜ, ‖stabAvg R (insert a B) w‖ ^ 2 -
          t ^ 2 * ‖stabAvg R B w‖ ^ 2 - ∑ a ∈ Bᶜ, ‖stabAvg R (insert a B) w‖ ^ 2) +
        3 / 2 * (k - 1) * ∑ a ∈ Bᶜ, ‖stabAvg R (insert a B) w‖ ^ 2 -
        Λ * ‖stabAvg R B w‖ ^ 2 - k * (k - 1) / 2 * ‖stabAvg R B w‖ ^ 2) ≤
      ∑ B ∈ Finset.powersetCard m (Finset.univ : Finset ι), ((m : ℝ) + 2) *
        ∑ a ∈ Bᶜ, ∑ b ∈ Bᶜ.erase a, ‖stabAvg R (insert b (insert a B)) w‖ ^ 2 := by
    refine Finset.sum_le_sum fun B hB ↦ ?_
    have h1 := two_step_fixed R hR B (stabAvg R B w) t
    have h2 : ∀ a, stabAvg R (insert a B) (stabAvg R B w) = stabAvg R (insert a B) w := fun a ↦
      stabAvg_stabAvg_of_subset R (Finset.subset_insert a B) w
    have h3 : ∀ a b, stabAvg R (insert b (insert a B)) (stabAvg R B w) =
        stabAvg R (insert b (insert a B)) w := fun a b ↦ stabAvg_stabAvg_of_subset R
      ((Finset.subset_insert a B).trans (Finset.subset_insert b _)) w
    simp only [h2, h3, hBk B hB, (Finset.mem_powersetCard.mp hB).2] at h1
    have h4 := hE B
    linarith
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hT, hU, hQ0] at hL
  refine le_of_mul_le_mul_left ?_ hc0
  linarith

omit [Fintype ι] [DecidableEq ι] hR in
private lemma real_recursion {m k N μ Λ x y z : ℝ} (hm : 0 ≤ m) (hk : 1 < k) (hkN : k ≤ N)
    (hμ : 0 ≤ μ) (hx : 0 < x) (hΛ : Λ ≤ μ * (k * (k - 1)))
    (h : ∀ t : ℝ, (m + 1) * (2 * t * k * y - t ^ 2 * x - k * y) + 3 / 2 * (k - 1) * k * y -
      (Λ + k * (k - 1) / 2) * x ≤ (m + 2) * (k * (k - 1)) * z)
    (h1 : k * (x - y) ≤ 4 * μ * N * x) (h2 : 16 * μ * N ≤ k) :
    3 / 4 * x ≤ y ∧ (k - 1) * (y - z) ≤ 4 * μ * N * y := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hy34 : 3 / 4 * x ≤ y := by
    have h3 : k * (x - y) ≤ k * (x / 4) := by nlinarith
    have := le_of_mul_le_mul_left h3 hk0
    linarith
  have hy : 0 < y := by linarith
  refine ⟨hy34, ?_⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, y = τ * x := ⟨y / x, by field_simp⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, z = ρ * y := ⟨z / y, by field_simp⟩
  have hτ34 : 3 / 4 ≤ τ := by
    rw [hτ] at hy34; exact le_of_mul_le_mul_right hy34 hx
  have hτ0 : 0 < τ := by linarith
  have h3 : k * (1 - τ) ≤ 4 * μ * N := by
    refine le_of_mul_le_mul_right ?_ hx
    rw [hτ] at h1; linarith
  have h4 := h (k * τ)
  rw [hρ, hτ] at h4
  have h5 : (m + 1) * (k * τ ^ 2 - τ) + 3 / 2 * (k - 1) * τ - (μ + 1 / 2) * (k - 1) ≤
      (m + 2) * (k - 1) * (ρ * τ) := by
    have h6 : Λ * x ≤ μ * (k * (k - 1)) * x := mul_le_mul_of_nonneg_right hΛ hx.le
    refine le_of_mul_le_mul_right ?_ (mul_pos hk0 hx)
    have e1 : ((m + 1) * (k * τ ^ 2 - τ) + 3 / 2 * (k - 1) * τ - (μ + 1 / 2) * (k - 1)) * (k * x) =
        (m + 1) * (2 * (k * τ) * k * (τ * x) - (k * τ) ^ 2 * x - k * (τ * x)) +
          3 / 2 * (k - 1) * k * (τ * x) - (μ * (k * (k - 1)) * x + k * (k - 1) / 2 * x) := by ring
    have e2 : (m + 2) * (k - 1) * (ρ * τ) * (k * x) =
        (m + 2) * (k * (k - 1)) * (ρ * (τ * x)) := by ring
    rw [e1, e2]
    linarith
  have hgoal : (k - 1) * (1 - ρ) ≤ 4 * μ * N := by
    set M : ℝ := 4 * μ * N with hM
    have hM0 : 0 ≤ M := by rw [hM]; exact mul_nonneg (by linarith) (by linarith)
    have hμk : μ * (k - 1) ≤ M / 4 := by
      have := mul_le_mul_of_nonneg_left (by linarith : k - 1 ≤ N) hμ
      rw [hM]; linarith
    have h7 : (k - 1) * (1 - τ) ≤ M := by
      by_cases hc : 1 < τ
      · exact (mul_nonpos_of_nonneg_of_nonpos hk1.le (by linarith)).trans hM0
      · push Not at hc
        exact (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans h3
    have h8 : 3 / 4 * M ≤ τ * M := mul_le_mul_of_nonneg_right hτ34 hM0
    have h9 : (m + 1) * τ * (k - 1 - M) ≤ (m + 1) * τ * (k * τ - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h10 : (m + 2) * τ * (k - 1 - M) ≤ (m + 2) * τ * ((k - 1) * ρ) := by
      have e1 : (m + 2) * τ * ((k - 1) * ρ) = (m + 2) * (k - 1) * (ρ * τ) := by ring
      have e2 : (m + 1) * (k * τ ^ 2 - τ) = (m + 1) * τ * (k * τ - 1) := by ring
      have e3 : (m + 2) * τ * (k - 1 - M) = (m + 1) * τ * (k - 1 - M) + τ * (k - 1) - τ * M := by
        ring
      rw [e1, e3]
      rw [e2] at h5
      linarith
    have h11 := le_of_mul_le_mul_left h10 (by positivity)
    linarith
  calc (k - 1) * (y - z) = (k - 1) * (1 - ρ) * y := by rw [hρ]; ring
    _ ≤ 4 * μ * N * y := mul_le_mul_of_nonneg_right hgoal hy.le

/-- **Mass retained by a random point stabilizer.** If all averages of `w` have transposition
energy at most `Λ ‖·‖²`, then some average over a set missing only `k₀` points keeps a
`(1 - 4 μ N / k₀) ^ (N - k₀)` fraction of `‖w‖²`, where `μ k₀² = Λ`. -/
theorem exists_stabAvg_norm_sq_ge {w : V} {Λ μ : ℝ} (hμ : 0 ≤ μ) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hk₀N : k₀ ≤ Fintype.card ι) (hΛ : Λ ≤ μ * (k₀ : ℝ) ^ 2)
    (hμN : 16 * μ * (Fintype.card ι : ℝ) ≤ k₀)
    (hE : ∀ B, swapEnergy R Finset.univ (stabAvg R B w) ≤ Λ * ‖stabAvg R B w‖ ^ 2) :
    ∃ B : Finset ι, #B = Fintype.card ι - k₀ ∧
      (1 - 4 * μ * (Fintype.card ι : ℝ) / k₀) ^ (Fintype.card ι - k₀) * ‖w‖ ^ 2 ≤
        ‖stabAvg R B w‖ ^ 2 := by
  set N := Fintype.card ι with hN
  have hk₀R : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  set c : ℝ := 1 - 4 * μ * (N : ℝ) / k₀ with hc
  have hc0 : 0 ≤ c := by
    have : 4 * μ * (N : ℝ) / k₀ ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  by_cases hw : w = 0
  · obtain ⟨B, _, hB⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset ι)) (n := N - k₀) (by rw [Finset.card_univ]; omega)
    exact ⟨B, hB, by simp [hw]⟩
  have hw0 : 0 < ‖w‖ ^ 2 := by positivity
  have hmass0 : stabMass R w 0 = stabMass R w 1 ∨ N = 0 := by
    by_cases hN0 : N = 0
    · exact Or.inr hN0
    left
    have hs : ∀ a : ι, stabAvg R {a} w = w := fun a ↦ stabAvg_of_fixed R fun σ hσ ↦ by
      have : σ = 1 := Equiv.ext fun x ↦ by
        by_cases hx : x = a
        · subst hx
          by_contra hne
          exact hne (σ.injective (mem_permsOn.mp hσ (σ x) (by simpa using hne)))
        · exact mem_permsOn.mp hσ x (by simpa using hx)
      rw [this, map_one]; rfl
    rw [stabMass_zero, stabMass, Finset.powersetCard_one, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, hs, Finset.sum_const, Finset.card_univ, ← hN,
      Nat.choose_one_right, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN0), one_mul]
  have hN1 : N ≠ 0 := by omega
  have key : ∀ m : ℕ, m ≤ N - k₀ → 0 < stabMass R w m ∧
      ((N : ℝ) - m) * (stabMass R w m - stabMass R w (m + 1)) ≤ 4 * μ * N * stabMass R w m := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [stabMass_zero]
      refine ⟨hw0, ?_⟩
      rw [zero_add, ← hmass0.resolve_right hN1, stabMass_zero, sub_self, mul_zero]
      positivity
    | succ m ih =>
      intro hm
      obtain ⟨h0, h1⟩ := ih (by omega)
      have hkR : (k₀ : ℝ) + 1 ≤ (N : ℝ) - m := by
        have : k₀ + 1 + m ≤ N := by omega
        have : ((k₀ + 1 + m : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr this
        push_cast at this; linarith
      have h2 := real_recursion (m := m) (k := (N : ℝ) - m) (N := N) (μ := μ) (Λ := Λ)
        (x := stabMass R w m) (y := stabMass R w (m + 1)) (z := stabMass R w (m + 2))
        (Nat.cast_nonneg m) (by linarith) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) hμ h0
        (hΛ.trans (mul_le_mul_of_nonneg_left (by nlinarith) hμ))
        (fun t ↦ stabMass_two_step R hR hE (by omega) t) h1 (by linarith)
      refine ⟨by linarith [h2.1], ?_⟩
      push_cast
      have := h2.2
      rw [show (N : ℝ) - (m + 1) = (N : ℝ) - m - 1 by ring]
      exact this
  have hpow : ∀ m : ℕ, m ≤ N - k₀ → c ^ m * ‖w‖ ^ 2 ≤ stabMass R w m := by
    intro m
    induction m with
    | zero => intro _; rw [stabMass_zero]; simp
    | succ m ih =>
      intro hm
      obtain ⟨h0, h1⟩ := key m (by omega)
      have hkR : (k₀ : ℝ) ≤ (N : ℝ) - m := by
        have : ((k₀ + m : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (by omega)
        push_cast at this; linarith
      have hstep : c * stabMass R w m ≤ stabMass R w (m + 1) := by
        by_cases hneg : stabMass R w m ≤ stabMass R w (m + 1)
        · have : c ≤ 1 := by
            have : 0 ≤ 4 * μ * (N : ℝ) / k₀ := by positivity
            linarith
          nlinarith
        · push Not at hneg
          have h2 : (k₀ : ℝ) * (stabMass R w m - stabMass R w (m + 1)) ≤
              4 * μ * N * stabMass R w m :=
            (mul_le_mul_of_nonneg_right hkR (by linarith)).trans h1
          have h3 : stabMass R w m - stabMass R w (m + 1) ≤
              4 * μ * N * stabMass R w m / k₀ := by
            rw [le_div_iff₀ (by linarith)]; linarith
          rw [hc, sub_mul, one_mul, div_mul_eq_mul_div]; linarith
      calc c ^ (m + 1) * ‖w‖ ^ 2 = c * (c ^ m * ‖w‖ ^ 2) := by ring
        _ ≤ c * stabMass R w m := mul_le_mul_of_nonneg_left (ih (by omega)) hc0
        _ ≤ _ := hstep
  have hfin := hpow (N - k₀) le_rfl
  have hne : (Finset.powersetCard (N - k₀) (Finset.univ : Finset ι)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ]; omega)
  have hsumc : ∑ _B ∈ Finset.powersetCard (N - k₀) (Finset.univ : Finset ι),
      c ^ (N - k₀) * ‖w‖ ^ 2 ≤
        ∑ B ∈ Finset.powersetCard (N - k₀) (Finset.univ : Finset ι), ‖stabAvg R B w‖ ^ 2 := by
    rw [sum_eq_choose_mul_stabMass R w (by omega), Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hfin (Nat.cast_nonneg _)
  obtain ⟨B, hB, hle⟩ := Finset.exists_le_of_sum_le hne hsumc
  exact ⟨B, (Finset.mem_powersetCard.mp hB).2, hle⟩

end StabAvg
end Papers.arxiv_2610_40510
