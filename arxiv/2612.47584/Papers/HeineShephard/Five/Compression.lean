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

public import Papers.HeineShephard.Five.Comparison
public import Papers.HeineShephard.PlanarRealization.Conic

/-!
# Compressing one list of normals

A vector in the normal cone annihilates the directions of the corresponding
face. Save this functional together with its values on the n bodies. For a
test polytope, evaluation of any support difference is linear in these
n + j coordinates. The same conic reduction works for every test.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison

open VolumePolynomials
open Set MeasureTheory Module
open scoped Pointwise Topology

variable {n d : ℕ} {Q : Fan d}

open BodySupport

theorem support_normal_smul (Y : Body d) (u : Normal d) {r : ℝ} (hr : 0 ≤ r) :
    support Y (r • u) = r * support Y u := by
  apply le_antisymm
  · exact support_le Y _ fun _ hx =>
      mul_le_mul_of_nonneg_left (le_support Y u hx) hr
  · obtain ⟨p, hp, he⟩ := exists_support Y u
    rw [← he]
    exact le_support Y (r • u) hp

@[simp] theorem support_zero_normal (Y : Body d) : support Y (0 : Normal d) = 0 := by
  obtain ⟨p, _, hp⟩ := exists_support Y (0 : Normal d)
  exact hp.symm

theorem support_weighted (K : Fin n → Body d) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (u : Normal d) : support (weightedSum K x) u = ∑ i, x i * support (K i) u := by
  have h : ∀ s : Finset (Fin n), support (∑ i ∈ s, x i • K i) u =
      ∑ i ∈ s, x i * support (K i) u := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h := support_add (0 : Body d) 0 u
      rw [zero_add] at h
      linarith
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, support_add, ih, support_smul _ _ (hx i)]
  exact h Finset.univ

@[simp] theorem supportGap_zero (Y P : Body d) : supportGap Y P 0 = 0 := by
  simp [supportGap]

theorem supportGap_smul (Y P : Body d) (u : Normal d) {r : ℝ} (hr : 0 ≤ r) :
    supportGap Y P (r • u) = r * supportGap Y P u := by
  rw [supportGap, supportGap, support_normal_smul _ _ hr, support_normal_smul _ _ hr, mul_sub]

/-- Pad a finite family by zero, preserving all sums with a zero-preserving summand. -/
theorem pad_normals (F : Q.Face) {ι : Type*} [Fintype ι] {m : ℕ} (u : ι → Normal d)
    (hu : ∀ i, u i ∈ F.cone) (hc : Fintype.card ι ≤ m) :
    ∃ v : Fin m → Normal d, (∀ i, v i ∈ F.cone) ∧
      ∀ f : Normal d → ℝ, f 0 = 0 → ∑ i, f (v i) = ∑ i, f (u i) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hc : Fintype.card ι ≤ Fintype.card (Fin m))
  let v := Function.extend e u (fun _ => 0)
  have he (i : ι) : v (e i) = u i := e.injective.extend_apply u _ _
  have hz (i : Fin m) (hi : i ∉ Set.range e) : v i = 0 := Function.extend_apply' u _ i hi
  refine ⟨v, fun i => ?_, fun f hf => ?_⟩
  · by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [he]
      exact hu j
    rw [hz i hi]
    exact F.zero_mem
  · symm
    exact Fintype.sum_of_injective e e.injective _ _
      (fun i hi => by rw [hz i hi, hf]) (fun i => by rw [he])

private def gapForm (F : Q.Face) (x : Fin n → ℝ) (p : Space d) :
    (Space n × F.directions.dualAnnihilator) →ₗ[ℝ] ℝ where
  toFun z := (∑ i, x i * z.1 i) - z.2.val p
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      Submodule.coe_add, LinearMap.add_apply]
    ring
  map_smul' r a := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul,
      LinearMap.smul_apply, RingHom.id_apply, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The Carathéodory reduction in Lemma 5.1. The output list is chosen
before quantifying over the weights and the test polytope. -/
theorem compress_atoms (K : Fin n → Body d) (F : Q.Face) {ι : Type*} [Fintype ι]
    (u : ι → Normal d) (hu : ∀ i, u i ∈ F.cone) :
    ∃ v : Fin (n + F.j) → Normal d, (∀ i, v i ∈ F.cone) ∧
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∀ P : Body d, Q.IsTest P →
        ∑ i, supportGap (weightedSum K x) P (v i) =
          ∑ i, supportGap (weightedSum K x) P (u i) := by
  classical
  let z : ι → Space n × F.directions.dualAnnihilator :=
    fun i => (fun j => support (K j) (u i), ⟨(u i).toLinearMap, F.annihilates (hu i)⟩)
  obtain ⟨w, hw, hc, he⟩ := Planar.conic_reduce z (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_smul] at he
  rw [finrank_prod, F.rank_normal, finrank_pi, Fintype.card_fin] at hc
  let t := Finset.univ.filter (fun i => 0 < w i)
  have ht : Fintype.card t ≤ n + F.j := by rw [Fintype.card_coe]; exact hc
  obtain ⟨v, hv, hpad⟩ := pad_normals F (fun i : t => w i.val • u i.val)
    (fun i => F.smul_mem (hu _) (hw _)) ht
  refine ⟨v, hv, ?_⟩
  intro x hx P hP
  obtain ⟨p, hp⟩ := hP.linear F
  have heval (i : ι) : gapForm F x p (z i) = supportGap (weightedSum K x) P (u i) := by
    rw [supportGap, support_weighted K hx, hp _ (hu i)]
    rfl
  have hlin := congrArg (gapForm F x p) he
  simp only [map_sum, map_smul, heval, smul_eq_mul] at hlin
  rw [hpad _ (supportGap_zero _ _), ← hlin]
  simp_rw [supportGap_smul _ _ _ (hw _)]
  rw [Finset.sum_coe_sort t (fun i => w i * supportGap (weightedSum K x) P (u i))]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i hi hni
  have hz : w i = 0 := le_antisymm (le_of_not_gt fun h => hni (Finset.mem_filter.mpr ⟨hi, h⟩))
    (hw i)
  rw [hz, zero_mul]

end Papers.HeineShephard.Comparison

end
