module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.GraphHit
public import Papers.arxiv_2611_05981.GraphValues

/-!
# Stability of the empirical law under insertion of an independent random star
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Augmentation

variable {n d N m K t : ℕ} {f : ℝ → ℝ}

/-- Empirical average of a test on the reference probabilities. -/
@[expose] def empirical (hn : 0 < n) (K t : ℕ) (F : Instance n (d + 1)) (f : ℝ → ℝ) :=
  E (uniformIdx hn) (fun i ↦ f (prior K t F i))

theorem empirical_unit (hn : 0 < n) (K t : ℕ) (F : Instance n (d + 1))
    (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) : empirical hn K t F f ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨E_nonneg fun _ _ ↦ (hf _).1, E_le fun _ _ ↦ (hf _).2⟩

theorem unit_diff {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |u - v| ≤ 1 :=
  abs_le.mpr ⟨by linarith only [hu.1, hv.2], by linarith only [hu.2, hv.1]⟩

theorem empirical_compare (hn : 0 < n) (v : Fin (n + 1))
    {F : Instance n (d + 1)} {H : Instance (n + 1) (d + 1)}
    (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    |empirical (Nat.succ_pos n) K t H f - empirical hn K t F f| ≤
      1 / (n + 1) + E (uniformIdx hn) (fun i ↦
        |f (prior K t H (skip v i)) - f (prior K t F i)|) := by
  let h := fun i ↦ f (prior K t H i)
  let g := fun i ↦ f (prior K t F i)
  have he : |E (uniformIdx hn) (h ∘ skip v) - E (uniformIdx hn) g| ≤
      E (uniformIdx hn) (fun i ↦ |h (skip v i) - g i|) := by
    rw [← E_sub]
    exact abs_E _ _
  refine (abs_sub_le _ (E (uniformIdx hn) (h ∘ skip v)) _).trans (add_le_add ?_ he)
  change |E (uniformIdx (Nat.succ_pos n)) h - _| ≤ _
  rw [E_skip hn v]
  let b := E (uniformIdx hn) (h ∘ skip v)
  have hb : b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨E_nonneg fun _ _ ↦ (hf _).1, E_le fun _ _ ↦ (hf _).2⟩
  change |(h v + n * b) / (n + 1) - b| ≤ _
  rw [show (h v + n * b) / (n + 1) - b = (h v - b) / (n + 1) by field_simp; ring,
    abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
  exact div_le_div_of_nonneg_right (unit_diff (hf _) hb) (by positivity)

theorem site_change (hn : 0 < n) (hd : d ≤ n) (v : Fin (n + 1)) (i : Fin n)
    (y : FormulaDraw n (d + 1) m) (K t N : ℕ) (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    E (iid (ordered hd) N) (fun x ↦ |f (prior K t (restore v y (Prod.snd ∘ x)) (skip v i)) -
      f (prior K t (bag y) i)|) ≤
      ratio n d N * (↑(N * d) * (budget (d + 1) K t / (n : ℝ))) := by
  let S := inspected K t (promote v (bag y)) (skip v i)
  have hv : v ∉ S := inspected_avoids K t (out_promote v _) (skip_ne v i)
  refine (ordered_le hn hd _ (fun I _ ↦ hits v S I) (fun I _ ↦ hits_nonneg _ _ I) ?_).trans ?_
  case refine_2 =>
    simp only [E_const]
    apply mul_le_mul_of_nonneg_left _ (ratio_nonneg _ _ _)
    exact (expected_hits hn v S _).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (inspected_card _ _ _ _)) (by positivity))
        (by positivity))
  intro x
  rcases lt_or_ge (hits v S (partners x)) 1 with h|h
  · have he := inspected_stable (F := promote v (bag y)) (i := skip v i)
      (K := K) (t := t) (added_avoids x hv h)
    rw [restore_eq, he, ← Function.comp_apply (f := prior K t (promote v (bag y))),
      prior_promote, sub_self, abs_zero]
    exact hits_nonneg _ _ _
  exact (unit_diff (hf _) (hf _)).trans h

/-- Worst-case effect of one insertion on an empirical test in the unit interval. -/
@[expose] def perturbation (n d K t N : ℕ) :=
  1 / ((n : ℝ) + 1) + ratio n d N * (↑(N * d) * (budget (d + 1) K t / (n : ℝ)))

theorem empirical_change (hn : 0 < n) (hd : d ≤ n) (v : Fin (n + 1))
    (y : FormulaDraw n (d + 1) m) (K t N : ℕ) (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    E (iid (ordered hd) N) (fun x ↦
      |empirical (Nat.succ_pos n) K t (restore v y (Prod.snd ∘ x)) f -
        empirical hn K t (bag y) f|) ≤ perturbation n d K t N := by
  refine (E_mono (fun x _ ↦ empirical_compare hn v hf)).trans ?_
  rw [E_add, E_const, E_comm, perturbation]
  exact add_le_add le_rfl (E_le fun i _ ↦ site_change hn hd v i y K t N hf)

open Filter
open scoped Topology

theorem perturbation_zero (d K t N : ℕ) :
    Tendsto (fun n : ℕ ↦ perturbation n d K t N) atTop (𝓝 0) := by
  have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_atTop_mono (show ∀ n : ℕ, (n : ℝ) ≤ n + 1 from fun _ ↦
      le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have h₂ := (tendsto_const_nhds (x := (budget (d + 1) K t : ℝ))).div_atTop
    tendsto_natCast_atTop_atTop
  simpa only [perturbation, mul_zero, add_zero] using
    h₁.add ((ratio_limit d N).mul (h₂.const_mul (↑(N * d) : ℝ)))

end

end

end Papers.arxiv_2611_05981.GraphLaw
