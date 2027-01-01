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

public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Papers.HeineShephard.PlanarRealization.Conic

namespace Papers.HeineShephard

/-! # Rank and the image of the mixed-area matrix

A positive entry gives a positive vector for the bilinear form. Any functional
annihilating the image must annihilate the width vector, since otherwise one
could correct the positive vector along the radical to kill the width without
changing its energy. The resulting energy is a negative sum of squares.
-/

@[expose] public section Radical
noncomputable section
open Finset Module
namespace Planar

variable {n k : ℕ} {B : Mat n}

/-- Column space of the mixed-area matrix. -/
def imageSpace (B : Mat n) : Submodule ℝ (Vec n) := Submodule.span ℝ (Set.range B.col)

theorem finrank_imageSpace (B : Mat n) : finrank ℝ (imageSpace B) = B.rank :=
  (Matrix.finrank_span_range_col B).symm

theorem States.column (D : States B k) (j : Fin n) :
    B.col j = (D.c * D.m j) • D.m - ∑ u, (D.w u * D.z u j) • D.z u := by
  funext i
  simp only [Matrix.col_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have heq : 2 * B i j =
      (∑ u, D.w u * D.z u i) * D.m j + (∑ u, D.w u * D.z u j) * D.m i -
      2 * (∑ u, D.w u * D.z u j * D.z u i) := by
    rw [D.energy, sum_mul, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    unfold H
    ring
  rw [D.mean, D.mean] at heq
  linarith

/-- Real linear functional on the space of n-tuples. -/
abbrev Form (n : ℕ) := Vec n →ₗ[ℝ] ℝ

/-- Action of a linear form on every column. -/
def dualVec (B : Mat n) (f : Form n) : Vec n := fun j => f (B.col j)

theorem States.dualVec_eq (D : States B k) (f : Form n) :
    dualVec B f = (D.c * f D.m) • D.m - ∑ u, (D.w u * f (D.z u)) • D.z u := by
  funext j
  unfold dualVec
  rw [D.column]
  simp only [map_sub, map_smul, map_sum, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  congr 1
  · ring
  · apply sum_congr rfl
    intro u _
    ring

theorem States.pairing (D : States B k) (f g : Form n) :
    g (dualVec B f) =
      D.c * f D.m * g D.m - ∑ u, D.w u * f (D.z u) * g (D.z u) := by
  rw [D.dualVec_eq]
  simp only [map_sub, map_smul, map_sum, smul_eq_mul]

theorem States.pairing_comm (D : States B k) (f g : Form n) :
    g (dualVec B f) = f (dualVec B g) := by
  rw [D.pairing, D.pairing]
  congr 1
  · ring
  · apply sum_congr rfl
    intro u _
    ring

theorem States.exists_positive_form (D : States B k) (hne : B ≠ 0) :
    ∃ g : Form n, 0 < g (dualVec B g) := by
  have hp : ∃ i j, 0 < B i j := by
    by_contra! h
    exact hne (Matrix.ext fun i j => le_antisymm (h i j) (D.entry_nonneg i j))
  obtain ⟨i,j,hij⟩ := hp
  refine ⟨(LinearMap.proj i : Form n) + (LinearMap.proj j : Form n), ?_⟩
  simp only [LinearMap.add_apply, LinearMap.proj_apply, dualVec, Matrix.col_apply]
  linarith [D.entry_nonneg i i, D.entry_nonneg j i, D.entry_nonneg j j]

theorem dualVec_zero {f : Form n} (hf : imageSpace B ≤ LinearMap.ker f) :
    dualVec B f = 0 := by
  funext j
  exact hf (Submodule.subset_span (Set.mem_range_self j))

theorem States.width_mem (D : States B k) (hne : B ≠ 0) : D.m ∈ imageSpace B := by
  by_contra hm
  obtain ⟨f, hf, hfker⟩ := Submodule.exists_le_ker_of_notMem hm
  obtain ⟨g, hg⟩ := D.exists_positive_form hne
  let p := g - (g D.m / f D.m) • f
  have hp : p D.m = 0 := by simp [p, hf]
  have hz := dualVec_zero hfker
  have hswap : f (dualVec B g) = 0 := by rw [D.pairing_comm, hz, map_zero]
  have hpg : dualVec B p = dualVec B g := by
    funext i
    have he := congrFun hz i
    simp only [dualVec, Pi.zero_apply] at he
    simp [dualVec, p, he]
  have hpos : 0 < p (dualVec B p) := by
    rw [hpg]
    simpa [p, hswap] using hg
  rw [D.pairing, hp, mul_zero, zero_sub, neg_pos] at hpos
  refine (not_lt_of_ge (sum_nonneg fun u _ => ?_)) hpos
  rw [mul_assoc]
  exact mul_nonneg (D.pos u).le (mul_self_nonneg _)

theorem States.state_mem (D : States B k) (hne : B ≠ 0) (u : Fin k) :
    D.z u ∈ imageSpace B := by
  by_contra hu
  obtain ⟨f, hf, hfker⟩ := Submodule.exists_le_ker_of_notMem hu
  have hm : f D.m = 0 := hfker (D.width_mem hne)
  have hpair := D.pairing f f
  rw [dualVec_zero hfker, map_zero, hm, mul_zero, zero_sub,
    eq_neg_iff_add_eq_zero, zero_add] at hpair
  have hsum : 0 < ∑ v, D.w v * f (D.z v) * f (D.z v) := by
    apply sum_pos'
    · intro v _
      rw [mul_assoc]
      exact mul_nonneg (D.pos v).le (mul_self_nonneg _)
    · refine ⟨u, mem_univ _, ?_⟩
      rw [mul_assoc, ← pow_two]
      exact mul_pos (D.pos u) (sq_pos_of_ne_zero hf)
  exact hsum.ne' hpair

end Planar

end
end Radical

/-! # Rank-sensitive compression of the slope gaps

Keep the polarized energy on every unordered pair of basis forms and the
class of the mean in the quotient by the width. These coordinates live in a
space of dimension exactly binomial(r+1,2)+r−1. Extend the compressed
identity from basis forms to all linear forms by bilinearity.
-/

@[expose] public section Compression
noncomputable section
open Finset Module
namespace Planar

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}

private def polar (m x : E) (f g : Module.Dual ℝ E) : ℝ :=
  f x * (g m - g x) + g x * (f m - f x)

private theorem polar_symm (m x : E) (f g : Module.Dual ℝ E) :
    polar m x f g = polar m x g f := add_comm _ _

private def aggregate (m : E) (z : Fin k → E) (w : Vec k) (f : Module.Dual ℝ E) :
    Module.Dual ℝ (Module.Dual ℝ E) :=
  ∑ u, w u • (f (z u) • (Module.Dual.eval ℝ E m - Module.Dual.eval ℝ E (z u)) +
    (f m - f (z u)) • Module.Dual.eval ℝ E (z u))

private theorem aggregate_apply (m : E) (z : Fin k → E) (w : Vec k)
    (f g : Module.Dual ℝ E) :
    aggregate m z w f g = ∑ u, w u * polar m (z u) f g := by
  simp only [aggregate, polar, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, Module.Dual.eval_apply]
  apply sum_congr rfl
  intro u _
  ring

private theorem aggregate_comm (m : E) (z : Fin k → E) (w : Vec k)
    (f g : Module.Dual ℝ E) :
    aggregate m z w f g = aggregate m z w g f := by
  rw [aggregate_apply, aggregate_apply]
  simp_rw [polar_symm m _ f g]

private theorem aggregate_ext {ι : Type*} (m : E) (z : Fin k → E) (w v : Vec k)
    (b : Basis ι ℝ (Module.Dual ℝ E))
    (h : ∀ i j, (∑ u, w u * polar m (z u) (b i) (b j)) =
      ∑ u, v u * polar m (z u) (b i) (b j)) (f g : Module.Dual ℝ E) :
    (∑ u, w u * polar m (z u) f g) = ∑ u, v u * polar m (z u) f g := by
  have hb (i : ι) : aggregate m z w (b i) = aggregate m z v (b i) := by
    apply b.ext
    intro j
    rw [aggregate_apply, aggregate_apply, h]
  have hf : aggregate m z w f = aggregate m z v f := by
    apply b.ext
    intro i
    rw [aggregate_comm m z w, hb, aggregate_comm m z v]
  rw [← aggregate_apply, ← aggregate_apply, hf]

private theorem compress_weights [FiniteDimensional ℝ E]
    (m : E) (z : Fin k → E) (w : Vec k) (c : ℝ) (hm : m ≠ 0) (hw : ∀ u, 0 ≤ w u)
    (hmean : ∑ u, w u • z u = c • m) :
    ∃ v : Vec k, ∃ a : ℝ, (∀ u, 0 ≤ v u) ∧
      (univ.filter (fun u => 0 < v u)).card ≤ N (finrank ℝ E) ∧
      (∑ u, v u • z u) = a • m ∧
      ∀ f g : Module.Dual ℝ E, (∑ u, w u * polar m (z u) f g) =
        ∑ u, v u * polar m (z u) f g := by
  classical
  let d := finrank ℝ (Module.Dual ℝ E)
  let b := Module.finBasis ℝ (Module.Dual ℝ E)
  let L := Submodule.span ℝ ({m} : Set E)
  let atom (u : Fin k) : (Sym2 (Fin d) → ℝ) × (E ⧸ L) :=
    (Sym2.lift ⟨fun i j => polar m (z u) (b i) (b j),
      fun i j => polar_symm m (z u) (b i) (b j)⟩, L.mkQ (z u))
  have hdim : finrank ℝ ((Sym2 (Fin d) → ℝ) × (E ⧸ L)) = N (finrank ℝ E) := by
    have hd : d = finrank ℝ E := Subspace.dual_finrank_eq
    have hl : finrank ℝ L = 1 := finrank_span_singleton hm
    have he := L.finrank_quotient_add_finrank
    rw [hl] at he
    rw [finrank_prod, finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin, hd]
    unfold N
    omega
  obtain ⟨v, hv, hvcard, hvsum⟩ := conic_reduce atom w hw
  rw [hdim] at hvcard
  have hvmean : ∑ u, v u • z u ∈ L := by
    have hx := congrArg Prod.snd hvsum
    simp only [Prod.snd_sum, Prod.smul_snd, atom] at hx
    have hwzero : L.mkQ (∑ u, w u • z u) = 0 := by
      rw [hmean, map_smul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span (Set.mem_singleton m)),
        smul_zero]
    rw [← Submodule.Quotient.mk_eq_zero L, ← Submodule.mkQ_apply]
    simp only [map_sum, map_smul] at hwzero ⊢
    exact hx.trans hwzero
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hvmean
  refine ⟨v, a, hv, hvcard, ha.symm, aggregate_ext m z w v b ?_⟩
  intro i j
  have h := congrFun (congrArg Prod.fst hvsum.symm) s(i,j)
  simpa only [Prod.fst_sum, Prod.smul_fst, atom, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Sym2.lift_mk] using h

/-- Conic reduction for one chain. Without a closing constraint only the
symmetric square of the column space enters the dimension bound. -/
theorem compress_one_chain {n : ℕ} {B : Mat n}
    (m : Vec n) (z : Fin k → Vec n) (w : Vec k)
    (hm : m ∈ imageSpace B) (hz : ∀ u, z u ∈ imageSpace B) (hw : ∀ u, 0 ≤ w u) :
    ∃ v : Vec k, (∀ u, 0 ≤ v u) ∧
      (univ.filter (fun u => 0 < v u)).card ≤ (B.rank + 1).choose 2 ∧
      ∀ i j, (∑ u, w u * H m (z u) i j) = ∑ u, v u * H m (z u) i j := by
  classical
  let E := imageSpace B
  let m' : E := ⟨m, hm⟩
  let z' (u : Fin k) : E := ⟨z u, hz u⟩
  let d := finrank ℝ (Module.Dual ℝ E)
  let b := Module.finBasis ℝ (Module.Dual ℝ E)
  let atom (u : Fin k) : Sym2 (Fin d) → ℝ :=
    Sym2.lift ⟨fun i j => polar m' (z' u) (b i) (b j),
      fun i j => polar_symm m' (z' u) (b i) (b j)⟩
  obtain ⟨v, hv, hcard, hsum⟩ := conic_reduce atom w hw
  have hd : d = B.rank := Subspace.dual_finrank_eq.trans (finrank_imageSpace B)
  rw [finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin, hd] at hcard
  refine ⟨v, hv, hcard, fun i j => ?_⟩
  let e (i : Fin n) : Module.Dual ℝ E := (LinearMap.proj i : Form n).comp E.subtype
  refine aggregate_ext m' z' w v b ?_ (e i) (e j)
  intro a c
  simpa only [atom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Sym2.lift_mk] using
    congrFun hsum.symm s(a,c)

end

variable {n k : ℕ} {B : Mat n}

theorem States.compress (D : States B k) (hne : B ≠ 0) :
    ∃ l ≤ N B.rank, Nonempty (States B l) := by
  let m : imageSpace B := ⟨D.m, D.width_mem hne⟩
  let z (u : Fin k) : imageSpace B := ⟨D.z u, D.state_mem hne u⟩
  have hm : m ≠ 0 := by
    obtain ⟨i, hi⟩ := D.exists_width hne
    intro he
    exact hi.ne' (congrFun (congrArg Subtype.val he) i)
  have hmean : ∑ u, D.w u • z u = D.c • m := by
    apply Subtype.ext
    funext i
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, m, z] using D.mean i
  obtain ⟨v, a, hv, hvcard, hav, he⟩ := compress_weights m z D.w D.c hm
    (fun u => (D.pos u).le) hmean
  rw [finrank_imageSpace] at hvcard
  refine ⟨_, hvcard, states_of_nonnegative D.m D.z v a D.split D.nonneg hv
    (fun u _ => D.box u) (fun u t _ _ => D.inc u t) ?_ ?_⟩
  · intro i
    have h := congrFun (congrArg Subtype.val hav) i
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, m, z] using h
  · intro i j
    let e (i : Fin n) : Module.Dual ℝ (imageSpace B) :=
      (LinearMap.proj i : Form n).comp (imageSpace B).subtype
    exact (D.energy i j).trans (he (e i) (e j))

theorem States.toGram (D : States B k) (hn : 0 < n) : OrderedGram B := by
  by_cases h : B = 0
  · rw [h]
    exact orderedGram_zero hn
  obtain ⟨l, hl, ⟨D'⟩⟩ := D.compress h
  exact D'.orderedGram hn (hl.trans (N_mono (by simpa using B.rank_le_card_width)))

end Planar

end
end Compression

/-! # Conversion between two tracks and the finite cone of states -/

@[expose] public section Boundary
noncomputable section
open Finset
namespace Planar

variable {n k s t : ℕ} {B : Mat n}

/-- Lower and upper tracks with equal widths and cancelling heights.
The fourth field is the finite determinant formula for the mixed areas. -/
structure Boundary (B : Mat n) (s t : ℕ) where
  /-- Common vector of horizontal widths of the lower and upper chains. -/
  m : Vec n
  /-- Lower track of the polygonal boundaries. -/
  lo : Track m s
  /-- Upper track sharing the same vector of widths. -/
  hi : Track m t
  closed : ∀ i, lo.rise i + hi.rise i = 0
  dist : ∀ i j, 4 * B i j = lo.distanceSum i j + hi.distanceSum i j

theorem Boundary.states (P : Boundary B s t) : ∃ l ≤ s + t, Nonempty (States B l) := by
  let z := Fin.append P.lo.cum P.hi.cum
  let w := Fin.append P.lo.weight P.hi.weight
  let c := (P.lo.r (Fin.last s) + P.hi.r (Fin.last t)) / 2
  refine ⟨(univ.filter (fun u => 0 < w u)).card,
    (card_filter_le _ _).trans (by simp), states_of_nonnegative P.m z w c s ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    rw [← P.lo.total]
    exact sum_nonneg fun u _ => P.lo.nonneg u i
  · intro u
    refine Fin.addCases (m := s) (n := t) ?_ ?_ u
    · intro i
      simpa only [w, Fin.append_left] using P.lo.weight_nonneg i
    · intro i
      simpa only [w, Fin.append_right] using P.hi.weight_nonneg i
  · intro u
    refine Fin.addCases (m := s) (n := t) ?_ ?_ u
    · intro i _
      simpa only [z, Fin.append_left] using P.lo.cum_box i
    · intro i _
      simpa only [z, Fin.append_right] using P.hi.cum_box i
  · intro u v _ _ huv hsplit i
    by_cases hu : u.val < s
    · have hv := hsplit.mp hu
      have h := P.lo.cum_inc (u := ⟨u.val, hu⟩) (v := ⟨v.val, hv⟩)
        (show u.val < v.val from huv) i
      have ha : Fin.castAdd t (⟨u.val, hu⟩ : Fin s) = u := rfl
      have hb : Fin.castAdd t (⟨v.val, hv⟩ : Fin s) = v := rfl
      rw [← ha, ← hb]
      simpa only [z, Fin.append_left] using h
    · have hv := mt hsplit.mpr hu
      let a : Fin t := ⟨u.val - s, by omega⟩
      let b : Fin t := ⟨v.val - s, by omega⟩
      have ha : Fin.natAdd s a = u := Fin.ext (by simp [a]; omega)
      have hb : Fin.natAdd s b = v := Fin.ext (by simp [b]; omega)
      have hab : a < b := by change u.val - s < v.val - s; omega
      rw [← ha, ← hb]
      simpa only [z, Fin.append_right] using P.hi.cum_inc hab i
  · intro i
    rw [Fin.sum_univ_add]
    simp only [w, z, c, Fin.append_left, Fin.append_right]
    have h := P.closed i
    rw [Track.rise_eq, Track.rise_eq] at h
    linarith
  · intro i j
    rw [Fin.sum_univ_add]
    simp only [w, z, Fin.append_left, Fin.append_right]
    have h := P.dist i j
    rw [Track.distanceSum_eq, Track.distanceSum_eq] at h
    linarith

theorem States.boundary_of_split (D : States B (s + t)) (hs : D.split = s) :
    Nonempty (Boundary B s t) := by
  let u : Fin s → Fin (s+t) := Fin.castAdd t
  let v : Fin t → Fin (s+t) := Fin.natAdd s
  obtain ⟨lo, hlo, hlo', hlast⟩ := Track.ofStates D.nonneg (D.z ∘ u) (D.w ∘ u)
    (2 * D.c) (fun i => (D.pos (u i)).le) (fun i => D.box (u i))
    (fun i j hij => D.inc (u i) (u j) (show i.val < j.val from hij)
      (by simp [u, hs, i.isLt, j.isLt]))
  obtain ⟨hi, hhi, hhi', hlast'⟩ := Track.ofStates D.nonneg (D.z ∘ v) (D.w ∘ v)
    0 (fun i => (D.pos (v i)).le) (fun i => D.box (v i))
    (fun i j hij => D.inc (v i) (v j) (by simpa [v] using hij)
      (by simp [v, hs]))
  refine ⟨⟨D.m, lo, hi, ?_, ?_⟩⟩
  · intro i
    rw [lo.rise_eq, hi.rise_eq, hlo, hlo', hhi, hhi', hlast, hlast']
    simp only [Function.comp_apply, u, v]
    have h := D.mean i
    rw [Fin.sum_univ_add] at h
    linarith
  · intro i j
    rw [lo.distanceSum_eq, hi.distanceSum_eq, hlo, hlo', hhi, hhi']
    simp only [Function.comp_apply, u, v]
    have h := D.energy i j
    rw [Fin.sum_univ_add] at h
    linarith

theorem States.boundary (D : States B k) : ∃ s t, s + t = k ∧ Nonempty (Boundary B s t) := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le D.split_le
  generalize hs : D.split = s at ht ⊢
  subst k
  exact ⟨s, t, rfl, D.boundary_of_split hs⟩

theorem Boundary.orderedGram (P : Boundary B s t) (hn : 0 < n) :
    OrderedGram B := by
  obtain ⟨_, _, ⟨D⟩⟩ := P.states
  exact D.toGram hn

theorem Boundary.compress (P : Boundary B s t) (hne : B ≠ 0) :
    ∃ a b, a + b + 2 ≤ R B.rank ∧ Nonempty (Boundary B a b) := by
  obtain ⟨_, _, ⟨D⟩⟩ := P.states
  obtain ⟨l, hl, ⟨D'⟩⟩ := D.compress hne
  obtain ⟨a, b, ha, P'⟩ := D'.boundary
  have hr : 0 < B.rank := by
    by_contra! h
    have hz : B.rank = 0 := by omega
    rw [hz, show N 0 = 0 from rfl] at hl
    exact (not_lt_of_ge hl) (D'.exists_slot hne)
  exact ⟨a, b, by rw [ha, ← N_add_two hr]; omega, P'⟩

end Planar

end
end Boundary

/-! # The corner identity in slope coordinates

An edge of a track has vector (σ a, a r) with σ = 1 or −1 and a ≥ 0.
Only edges in the same open quadrant interact in the corner correction.
Summing that correction recovers the distance kernel for cumulative lengths.
-/

@[expose] public section EdgeSums
noncomputable section
open Finset
namespace Planar

/-- Point or displacement vector in the real coordinate plane. -/
abbrev Point := ℝ × ℝ

/-- Displacement of horizontal length a with orientation σ and vertical increment ar. -/
def step (σ r a : ℝ) : Point := (σ * a, a * r)

/-- Overlap correction for two edges moving strictly in the same coordinate directions. -/
def overlap (e f : Point) : ℝ :=
  if 0 < e.1 * f.1 ∧ 0 < e.2 * f.2 then
    min (|e.1| * |f.2|) (|e.2| * |f.1|) else 0

private theorem twice_overlap_abs (x y : ℝ) :
    2 * (if 0 < x * y then min |y| |x| else 0) = |y| + |x| - |x-y| := by
  rcases lt_trichotomy 0 x with hx | hx | hx
  · rcases lt_trichotomy 0 y with hy | hy | hy
    · rw [ite_eq_left (mul_pos hx hy), abs_of_pos hx, abs_of_pos hy]
      rcases le_total y x with h | h
      · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
    · simp [← hy]
    · rw [ite_eq_right (mul_neg_of_pos_of_neg hx hy).not_gt, abs_of_pos hx,
        abs_of_neg hy, abs_of_pos (sub_pos.mpr (hy.trans hx))]
      ring
  · simp [← hx]
  · rcases lt_trichotomy 0 y with hy | hy | hy
    · rw [ite_eq_right (mul_neg_of_neg_of_pos hx hy).not_gt, abs_of_neg hx,
        abs_of_pos hy, abs_of_neg (sub_neg.mpr (hx.trans hy))]
      ring
    · simp [← hy]
    · rw [ite_eq_left (mul_pos_of_neg_of_neg hx hy), abs_of_neg hx, abs_of_neg hy]
      rcases le_total y x with h | h
      · rw [min_eq_right (neg_le_neg h), abs_of_nonneg (sub_nonneg.mpr h)]
        ring
      · rw [min_eq_left (neg_le_neg h), abs_of_nonpos (sub_nonpos.mpr h)]
        ring

theorem overlap_opposite {σ τ a b : ℝ} (hστ : σ * τ ≤ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    overlap (step σ x a) (step τ y b) = 0 := by
  have hf : σ * a * (τ * b) ≤ 0 := by
    rw [mul_mul_mul_comm]
    exact mul_nonpos_of_nonpos_of_nonneg hστ (mul_nonneg ha hb)
  simp [overlap, step, hf.not_gt]

theorem overlap_same {σ a b : ℝ} (hσ : |σ| = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    2 * overlap (step σ x a) (step σ y b) =
      a * |b * y| + |a * x| * b - a * b * |x-y| := by
  rcases ha.eq_or_lt with h | ha
  · simp [← h, step, overlap]
  rcases hb.eq_or_lt with h | hb
  · simp [← h, step, overlap]
  have hp := mul_pos ha hb
  have hσ0 : σ ≠ 0 := by intro h; simp [h] at hσ
  have hf : 0 < σ * a * (σ * b) := by
    rw [mul_mul_mul_comm]
    exact mul_pos (mul_self_pos.mpr hσ0) hp
  have hs : 0 < a * x * (b * y) ↔ 0 < x * y := by
    rw [mul_mul_mul_comm, mul_pos_iff_of_pos_left hp]
  simp only [overlap, step, hf, hs, true_and, abs_mul, hσ, one_mul,
    abs_of_pos ha, abs_of_pos hb]
  have h := congrArg (fun z => a * b * z) (twice_overlap_abs x y)
  have hmin : min (a * (b * |y|)) (a * |x| * b) = a * b * min |y| |x| := by
    rw [mul_min_of_nonneg _ _ hp.le]
    congr 1 <;> ring
  rw [hmin, ← mul_ite_zero]
  linarith

variable {n l s t : ℕ} {m : Vec n}

namespace Track

/-- Edge displacement of the ith polygon in a given slot of the track. -/
def edge (T : Track m l) (σ : ℝ) (i : Fin n) (u : Fin (l + 1)) : Point :=
  step σ (T.r u) (T.a u i)

/-- Sum of absolute vertical increments of the ith track. -/
def totalRise (T : Track m l) (i : Fin n) : ℝ := ∑ u, |T.a u i * T.r u|

theorem overlap_sum (T : Track m l) {σ : ℝ} (hσ : |σ| = 1) (i j : Fin n) :
    2 * (∑ u, ∑ v, overlap (T.edge σ i u) (T.edge σ j v)) =
      m i * T.totalRise j + T.totalRise i * m j - T.distanceSum i j := by
  unfold totalRise distanceSum
  rw [← T.total i, ← T.total j, sum_mul, sum_mul, ← sum_add_distrib,
    ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  exact overlap_same hσ (T.nonneg u i) (T.nonneg v j) _ _

end Track

/-- Disjoint index sets for the lower and upper edge slots. -/
abbrev Slots (s t : ℕ) := Fin (s+1) ⊕ Fin (t+1)

/-- Combined edge vectors with opposite horizontal orientations on the two tracks. -/
def edgeFamily (L : Track m s) (U : Track m t) (i : Fin n) : Slots s t → Point :=
  Sum.elim (L.edge 1 i) (U.edge (-1) i)

theorem edgeFamily_horizontal (L : Track m s) (U : Track m t) (i : Fin n) :
    (∑ u, (edgeFamily L U i u).1) = 0 := by
  rw [Fintype.sum_sum_type]
  simp [edgeFamily, Track.edge, step, L.total, U.total]

theorem edgeFamily_vertical (L : Track m s) (U : Track m t) (i : Fin n) :
    (∑ u, (edgeFamily L U i u).2) = L.rise i + U.rise i := by
  rw [Fintype.sum_sum_type]
  rfl

theorem edgeFamily_abs_horizontal (L : Track m s) (U : Track m t) (i : Fin n) :
    (∑ u, |(edgeFamily L U i u).1|) = 2 * m i := by
  rw [Fintype.sum_sum_type]
  simp only [edgeFamily, Track.edge, step, Sum.elim_inl, Sum.elim_inr, one_mul,
    neg_one_mul, abs_neg, abs_of_nonneg (L.nonneg _ _), abs_of_nonneg (U.nonneg _ _),
    L.total, U.total, two_mul]

theorem edgeFamily_abs_vertical (L : Track m s) (U : Track m t) (i : Fin n) :
    (∑ u, |(edgeFamily L U i u).2|) = L.totalRise i + U.totalRise i := by
  rw [Fintype.sum_sum_type]
  rfl

theorem edgeFamily_overlap (L : Track m s) (U : Track m t) (i j : Fin n) :
    2 * (∑ u, ∑ v, overlap (edgeFamily L U i u) (edgeFamily L U j v)) =
    m i * (L.totalRise j + U.totalRise j) + (L.totalRise i + U.totalRise i) * m j -
      (L.distanceSum i j + U.distanceSum i j) := by
  have h₁ (u : Fin (s+1)) (v : Fin (t+1)) :
      overlap (L.edge 1 i u) (U.edge (-1) j v) = 0 :=
    overlap_opposite (show (1 : ℝ) * (-1) ≤ 0 by norm_num) (L.nonneg _ _) (U.nonneg _ _) _ _
  have h₂ (u : Fin (t+1)) (v : Fin (s+1)) :
      overlap (U.edge (-1) i u) (L.edge 1 j v) = 0 :=
    overlap_opposite (show (-1 : ℝ) * 1 ≤ 0 by norm_num) (U.nonneg _ _) (L.nonneg _ _) _ _
  simp only [Fintype.sum_sum_type, edgeFamily, Sum.elim_inl, Sum.elim_inr, h₁, h₂,
    sum_const_zero, add_zero, zero_add]
  rw [mul_add, L.overlap_sum (by norm_num), U.overlap_sum (by norm_num)]
  ring

end Planar

end
end EdgeSums

/-! # Balanced finite edge codes

The matrix read from an edge code uses the mixed-area corner formula. We
do not impose any nondegeneracy conditions. The realization lemma for
balanced edge codes is proved separately using the finite first variation.
-/

@[expose] public section Code
noncomputable section
open Finset
namespace Planar

variable {n s t : ℕ} {B : Mat n}

/-- Planar edge vector at each polygon and common edge slot. -/
abbrev Code (n : ℕ) (ι : Type*) := Fin n → ι → Point

variable {ι : Type*} [Fintype ι]

/-- The total edge displacement vanishes in both coordinates for each polygon. -/
def Balanced (e : Code n ι) : Prop :=
  ∀ i, (∑ u, (e i u).1) = 0 ∧ (∑ u, (e i u).2) = 0

/-- Mixed-area expression from coordinate variations and pairwise edge overlaps. -/
def edgeMatrix (e : Code n ι) : Mat n :=
  Matrix.of fun i j =>
    ((∑ u, |(e i u).1|) * (∑ u, |(e j u).2|) +
     (∑ u, |(e i u).2|) * (∑ u, |(e j u).1|) -
      4 * (∑ u, ∑ v, overlap (e i u) (e j v))) / 8

theorem edgeMatrix_apply (e : Code n ι) (i j : Fin n) :
    edgeMatrix e i j =
    ((∑ u, |(e i u).1|) * (∑ u, |(e j u).2|) +
     (∑ u, |(e i u).2|) * (∑ u, |(e j u).1|) -
      4 * (∑ u, ∑ v, overlap (e i u) (e j v))) / 8 := rfl

theorem edgeMatrix_edgeFamily {m : Vec n} (L : Track m s) (U : Track m t)
    (i j : Fin n) :
    4 * edgeMatrix (edgeFamily L U) i j = L.distanceSum i j + U.distanceSum i j := by
  rw [edgeMatrix_apply, edgeFamily_abs_horizontal, edgeFamily_abs_vertical,
    edgeFamily_abs_horizontal, edgeFamily_abs_vertical]
  linarith [edgeFamily_overlap L U i j]

theorem Boundary.balanced (P : Boundary B s t) : Balanced (edgeFamily P.lo P.hi) :=
  fun i => ⟨edgeFamily_horizontal P.lo P.hi i, (edgeFamily_vertical P.lo P.hi i).trans (P.closed i)⟩

theorem Boundary.edgeMatrix_eq (P : Boundary B s t) : edgeMatrix (edgeFamily P.lo P.hi) = B := by
  ext i j
  linarith [edgeMatrix_edgeFamily P.lo P.hi i j, P.dist i j]

/-- Boundary data obtained from two tracks whose combined displacements vanish. -/
def boundaryOfTracks {m : Vec n} (L : Track m s) (U : Track m t)
    (h : Balanced (edgeFamily L U)) : Boundary (edgeMatrix (edgeFamily L U)) s t :=
  ⟨m, L, U, fun i => (edgeFamily_vertical L U i).symm.trans (h i).2, edgeMatrix_edgeFamily L U⟩

end Planar

end
end Code

end Papers.HeineShephard
