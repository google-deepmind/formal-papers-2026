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

public import Papers.quantum_learning_and_measurement.PaperAuditQSpinLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Counting the symmetric spin layers

A subset specifies the sites in the negative Y eigenstate. Its cardinality
specifies a symmetric layer. Flipping any one site interchanges the two
phases in the chosen basis. I count each edge in both orientations.
-/

open Finset
noncomputable section
namespace QuantumLearning.PaperAuditQ.Spin

theorem sum_levels (m : ℕ) (f : ℕ → ℝ) :
    (∑ x : Finset (Fin m), f x.card) = ∑ k ∈ Icc 0 m, m.choose k * f k := by
  have hm : ∀ x ∈ (univ : Finset (Finset (Fin m))), x.card ∈ Icc 0 m := by
    intro x _
    exact mem_Icc.mpr ⟨Nat.zero_le _,by simpa using x.card_le_univ⟩
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) hm]
  refine sum_congr rfl fun k _ => ?_
  have he : (univ.filter fun x : Finset (Fin m) => x.card = k) =
      powersetCard k univ := by ext x; simp
  rw [he]
  calc
    _ = ∑ _ ∈ powersetCard k (univ : Finset (Fin m)), f k :=
      sum_congr rfl fun x hx => congrArg f (mem_powersetCard.mp hx).2
    _ = _ := by simp [card_powersetCard]

theorem sum_window {m s t : ℕ} (ht : t ≤ m) {f : ℕ → ℝ}
    (hf : ∀ k, k ∉ Icc s t → f k = 0) :
    (∑ x : Finset (Fin m), f x.card) = ∑ k ∈ Icc s t, m.choose k * f k := by
  rw [sum_levels]
  symm
  refine sum_subset (fun k hk => mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hk).2.trans ht⟩)
    (fun k _ hk => ?_)
  rw [hf k hk,mul_zero]

theorem sign_sum {m : ℕ} (x : Finset (Fin m)) :
    reading (bit x) = m - 2 * (x.card : ℝ) := by
  have he (i : Fin m) : sign (bit x i) = 1 - (if i ∈ x then (2:ℝ) else 0) := by
    by_cases h : i ∈ x <;> norm_num [sign,bit,h]
  simp only [reading,he,sum_sub_distrib,← sum_filter,sum_const,card_univ,Fintype.card_fin,
    filter_mem_eq_inter,univ_inter,nsmul_eq_mul,mul_one]
  rw [mul_comm]

theorem flip_twice {m : ℕ} (i : Fin m) : Function.Involutive (fun x => flipAt x i) := by
  intro x
  apply bit_ext
  intro j
  rw [bit_flip,bit_flip]
  by_cases h : j = i <;> simp [h]

theorem count_edges {m : ℕ} (f : ℕ → ℝ) :
    transverse (fun x : Finset (Fin m) => f x.card) =
      2 * ∑ k ∈ Icc 0 m, m.choose k * ((m-k:ℕ) * (f k * f (k+1))) := by
  let u := fun (i : Fin m) (x : Finset (Fin m)) =>
    if i ∉ x then f x.card * f (x.card+1) else 0
  have he (i : Fin m) (x : Finset (Fin m)) :
      f x.card * f (flipAt x i).card = u i x + u i (flipAt x i) := by
    by_cases h : i ∈ x
    · have hh : 1 ≤ x.card := card_pos.mpr ⟨i,h⟩
      simp [u,flipAt,h,Nat.sub_add_cancel hh,mul_comm]
    · simp [u,flipAt,h]
  have hsum (i : Fin m) : (∑ x, u i (flipAt x i)) = ∑ x, u i x :=
    Equiv.sum_comp ((flip_twice i).toPerm _) (u i)
  have hcount (x : Finset (Fin m)) : ∑ i, u i x =
      ((m-x.card:ℕ):ℝ) * (f x.card * f (x.card+1)) := by
    have he : (univ.filter fun i => i ∉ x) = xᶜ := by ext; simp
    simp only [u,← sum_filter,he,sum_const,card_compl,Fintype.card_fin,nsmul_eq_mul]
  simp only [transverse,he,sum_add_distrib,hsum,← two_mul,← mul_sum]
  rw [sum_comm]
  simp only [hcount]
  rw [sum_levels m (fun k => ((m-k:ℕ):ℝ) * (f k * f (k+1)))]

/-- Equal amplitudes on the normalized symmetric vectors at levels s through t. -/
def layer (m s t k : ℕ) : ℝ :=
  if k ∈ Icc s t then √(1 / (((t+1-s:ℕ):ℝ) * m.choose k)) else 0

/-- `band` is given by `layer m s t x.card`. -/
def band (m s t : ℕ) (x : Finset (Fin m)) : ℝ := layer m s t x.card

theorem layer_mass {m s t k : ℕ} (ht : t ≤ m) (hk : k ∈ Icc s t) :
    m.choose k * (layer m s t k)^2 = 1 / ((t+1-s:ℕ):ℝ) := by
  have hn := Nat.choose_pos ((mem_Icc.mp hk).2.trans ht)
  have hs : 0 < t+1-s := by obtain ⟨_,_⟩ := mem_Icc.mp hk; omega
  rw [layer,ite_eq_left hk,Real.sq_sqrt (by positivity)]
  field_simp

theorem band_normalized {m s t : ℕ} (hs : s ≤ t) (ht : t ≤ m) :
    ∑ x, (band m s t x)^2 = 1 := by
  have h : 0 < t+1-s := by omega
  rw [show (∑ x, (band m s t x)^2) =
    ∑ k ∈ Icc s t, m.choose k * (layer m s t k)^2 from
    sum_window ht (f := fun k => (layer m s t k)^2) (fun k hk => by simp [layer,hk])]
  rw [sum_congr rfl (fun k hk => layer_mass ht hk),sum_const,nsmul_eq_mul,Nat.card_Icc]
  field_simp

theorem band_spread {m s t : ℕ} (hs : s ≤ t) (ht : t ≤ m) {B : ℝ}
    (hb : ∀ k ∈ Icc s t, |(m : ℝ) - 2 * k| ≤ B) :
    longitudinal (band m s t) ≤ B^2 := by
  calc
    _ ≤ ∑ x, (band m s t x)^2 * B^2 := by
      refine sum_le_sum fun x _ => ?_
      by_cases h : x.card ∈ Icc s t
      · rw [sign_sum]
        exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hb _ h).trans (le_abs_self _))) (sq_nonneg
            _)
      · simp [band,layer,h]
    _ = _ := by rw [← sum_mul,band_normalized hs ht,one_mul]


/-- The neighboring-layer matrix element, summed with its conjugate and
the two normalized layer amplitudes. The observable is twice J_x. -/
theorem edge_strength {m s t k : ℕ} (ht : t ≤ m) (hk : k ∈ Ico s t) :
    (m.choose k : ℝ) * (((m-k:ℕ):ℝ) * (layer m s t k * layer m s t (k+1))) =
      √(((m-k:ℕ):ℝ) * ((k:ℝ)+1)) / ((t+1-s:ℕ):ℝ) := by
  obtain ⟨hs,hk⟩ := mem_Ico.mp hk
  have hk₁ := layer_mass ht (mem_Icc.mpr ⟨hs,hk.le⟩)
  have hk₂ := layer_mass ht (k := k+1) (s := s) (mem_Icc.mpr ⟨by omega,hk⟩)
  have hc : (m.choose k : ℝ) * ((m-k:ℕ):ℝ) = (m.choose (k+1) : ℝ) * ((k:ℝ)+1) := by
    exact_mod_cast (Nat.choose_succ_right_eq m k).symm
  have hpos (j : ℕ) : 0 ≤ layer m s t j := by unfold layer; split <;> positivity
  have hsq : ((m.choose k : ℝ) * (((m-k:ℕ):ℝ) * (layer m s t k * layer m s t (k+1))))^2 =
      (√(((m-k:ℕ):ℝ) * ((k:ℝ)+1)) / ((t+1-s:ℕ):ℝ))^2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    calc
      _ = ((m.choose k : ℝ) * ((m-k:ℕ):ℝ)) *
          ((m.choose k : ℝ) * (layer m s t k)^2) *
          ((m-k:ℕ):ℝ) * (layer m s t (k+1))^2 := by ring
      _ = (m-k:ℕ) * ((k:ℝ)+1) * ((m.choose k : ℝ) * (layer m s t k)^2) *
          ((m.choose (k+1) : ℝ) * (layer m s t (k+1))^2) := by rw [hc]; ring
      _ = _ := by rw [hk₁,hk₂]; ring
  exact (sq_eq_sq₀ (by have := hpos k; have := hpos (k+1); positivity) (by positivity)).mp hsq

theorem band_response {m s t : ℕ} (ht : t ≤ m) :
    transverse (band m s t) =
      2 * ∑ k ∈ Ico s t, √(((m-k:ℕ):ℝ)*((k:ℝ)+1)) / ((t+1-s:ℕ):ℝ) := by
  unfold band
  rw [count_edges]
  congr 1
  refine Eq.trans (sum_subset (s₁ := Ico s t) (s₂ := Icc 0 m)
    (fun k hk => mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ico.mp hk).2.le.trans ht⟩) ?_).symm
      (sum_congr rfl (fun k hk => edge_strength ht hk))
  intro k _ hk
  rw [mem_Ico] at hk
  by_cases h : k ∈ Icc s t
  · have h' : k+1 ∉ Icc s t := by rw [mem_Icc] at *; omega
    simp [layer,h']
  · simp [layer,h]


end QuantumLearning.PaperAuditQ.Spin
end

end Papers.quantum_learning_and_measurement
