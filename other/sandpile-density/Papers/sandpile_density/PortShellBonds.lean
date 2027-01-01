module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.PortShellApplication
public import Mathlib.Data.Set.Card

/-!
# Counting the closed bonds of a rooted attachment

Write S for the set of nonroots. An internal bond has both endpoints in
S together with the root. A closed bond touches S and leaves this set.
The sum of degrees on S counts all closed bonds once and all internal
bonds twice except those incident to the root.
-/

namespace Papers.sandpile_density

@[expose] public section

open Set Function MeasureTheory MeasurableSpace ProbabilityTheory

namespace Sandpile.Density.Shell

variable {d : ℕ} {w : Fin d → ℕ} {r : Vertex d}


open scoped Classical in
private theorem bond_ends (e : Bond d) :
    ∃ u v, e.val = s(u, v) ∧ u ≠ v := by
  obtain ⟨u, v, h, i, hi, _⟩ := e.property
  refine ⟨u, v, h, ?_⟩
  rintro rfl
  simp at hi

open scoped Classical in
private theorem count_open (S : Finset (Vertex d)) (hr : r ∉ S)
    (e : Bond d) (he : ∀ z ∈ e.val, z ∈ S ∨ z = r) :
    (∑ z ∈ S, if z ∈ e.val then 1 else 0 : ℕ) + (if r ∈ e.val then 1 else 0) = 2 := by
  obtain ⟨u, v, huv, hne⟩ := bond_ends e
  have heq : ((insert r S).filter fun z => z ∈ e.val) = {u, v} := by
    ext z
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => Sym2.mem_iff.mp (huv ▸ h.2 : z ∈ s(u, v)), fun h => by
      have hm : z ∈ e.val := by rw [huv]; exact Sym2.mem_iff.mpr h
      exact ⟨(he z hm).symm, hm⟩⟩
  have h := congrArg Finset.card heq
  rw [Finset.card_filter, Finset.sum_insert hr] at h
  rw [add_comm]
  simpa only [Finset.card_insert_of_notMem (show u ∉ ({v} : Finset (Vertex d)) by simp [hne]),
    Finset.card_singleton] using h

open scoped Classical in
private theorem count_closed (S : Finset (Vertex d)) (e : Bond d)
    (htouch : ∃ z ∈ e.val, z ∈ S)
    (hout : ¬ ∀ z ∈ e.val, z ∈ S ∨ z = r) :
    (∑ z ∈ S, if z ∈ e.val then 1 else 0 : ℕ) = 1 := by
  obtain ⟨a, ha, hS⟩ := htouch
  have heq : (S.filter fun z => z ∈ e.val) = {a} := by
    ext z
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨?_, fun h => h.symm ▸ ⟨hS, ha⟩⟩
    rintro ⟨hz, hze⟩
    by_contra hn
    apply hout
    intro t ht
    left
    obtain ⟨u, v, huv, _⟩ := bond_ends e
    rw [huv] at ht hze ha
    have h : t = a ∨ t = z := by
      rcases Sym2.mem_iff.mp ha with h | h <;> rcases Sym2.mem_iff.mp hze with g | g <;>
        rcases Sym2.mem_iff.mp ht with i | i <;> grind
    exact h.elim (fun h => h.symm ▸ hS) (fun h => h.symm ▸ hz)
  rw [← Finset.sum_filter, heq]
  simp

open scoped Classical in
/-- Count closed bonds from the exact induced lattice graph of a rooted
shape. The extra summand on the right is the degree of the root in the shape. -/
theorem closure_count (S : Finset (Vertex d)) (hr : r ∉ S)
    (hS : ∀ z ∈ S, interior w z)
    (O C : Finset (Bond d))
    (hO : ∀ e : Bond d, e ∈ O ↔ ∀ z ∈ e.val, z ∈ S ∨ z = r)
    (hC : ∀ e : Bond d, e ∈ C ↔ (∃ z ∈ e.val, z ∈ S) ∧ e ∉ O) :
    C.card + 2 * O.card = 2 * d * S.card + (O.filter fun e => r ∈ e.val).card := by
  classical
  have hdis : Disjoint O C :=
    Finset.disjoint_left.mpr fun e he hc => ((hC e).mp hc).2 he
  let f := fun (e : Bond d) (z : Vertex d) => if z ∈ e.val then (1 : ℕ) else 0
  have per_vertex (z : Vertex d) (hz : z ∈ S) :
      ∑ e ∈ O ∪ C, f e z = 2 * d := by
    have h : ∀ e : Bond d, e ∈ ((O ∪ C).filter fun e => z ∈ e.val) ↔ z ∈ e.val := by
      intro e
      rw [Finset.mem_filter, Finset.mem_union, hC]
      exact ⟨And.right, fun he => ⟨or_iff_not_imp_left.mpr (fun hn => ⟨⟨z, he, hz⟩, hn⟩), he⟩⟩
    have hcount := incident_card (hS z hz) _ h
    unfold f
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    exact hcount
  have htotal : ((∑ e ∈ O, ∑ z ∈ S, f e z) + (∑ e ∈ C, ∑ z ∈ S, f e z)) =
      2 * d * S.card := by
    rw [← Finset.sum_union hdis, Finset.sum_comm]
    calc
      _ = ∑ _z ∈ S, 2 * d := Finset.sum_congr rfl per_vertex
      _ = _ := by simp [Nat.mul_comm]
  have ho : (∑ e ∈ O, ∑ z ∈ S, f e z) + (O.filter fun e => r ∈ e.val).card =
      2 * O.card := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _e ∈ O, 2 := Finset.sum_congr rfl fun e he => count_open S hr e ((hO e).mp he)
      _ = _ := by simp [Nat.mul_comm]
  have hc : (∑ e ∈ C, ∑ z ∈ S, f e z) = C.card := by
    calc
      _ = ∑ _e ∈ C, 1 := Finset.sum_congr rfl fun e he =>
        count_closed S e ((hC e).mp he).1 (fun h => ((hC e).mp he).2 ((hO e).mpr h))
      _ = _ := by simp
  omega

open scoped Classical in
private theorem flip_unrestricted {d : ℕ} (a : Fin d → ℕ)
    {r : Vertex d} {ω : Bond d → Bool} (h : ω ∈ infiniteReach opens univ r) :
    flipConfig a ω ∈ infiniteReach opens univ (flipSite a r) := by
  obtain ⟨x, hx, hi, hstep⟩ := (infiniteReach_iff_ray _ _ _ _).mp h
  refine (infiniteReach_iff_ray _ _ _ _).mpr ⟨flipSite a ∘ x, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, hx]
  · exact flipSite_involutive.injective.comp hi
  · intro n
    obtain ⟨e, he, hop⟩ := (hstep n).2
    refine ⟨mem_univ _, flipBond a e, ?_, ?_⟩
    · change Sym2.map (flipSite a) e.val = s(flipSite a (x n), flipSite a (x (n + 1)))
      rw [he, Sym2.map_mk]
    · change ω (flipBond a (flipBond a e)) = true
      rw [flipBond_involutive e]
      exact hop

open scoped Classical in
/-- On the translated box the unrestricted root probability equals the
percolation probability at the origin. Reflect about the midpoint of 0 and r. -/
theorem escape_univ_eq_origin {d : ℕ} {w : Fin d → ℕ} {r : Vertex d}
    (hr : interior w r) (p : unitInterval) : escape p r ∅ = escape p (0 : Vertex d) ∅ := by
  let a := fun i => (r i).toNat
  have ha : flipSite a 0 = r := by
    funext i
    change ((r i).toNat : ℤ) - 0 = r i
    rw [Int.toNat_of_nonneg (hr i).1.le, sub_zero]
  have hb : flipSite a r = 0 := by
    rw [← ha, flipSite_involutive]
  have hm : MeasurableSet (infiniteReach opens univ r) := by
    have le : bondField (opens (I := Bond d)) univ ≤
        (inferInstance : MeasurableSpace (Bond d → Bool)) := by
      apply generateFrom_le
      rintro s ⟨e, _, rfl⟩
      exact measurable_opens e
    exact le _ (measurable_infiniteReach opens univ univ r (fun _ _ _ _ _ _ => mem_univ _))
  have he : flipConfig a ⁻¹' infiniteReach opens univ r =
      infiniteReach opens univ (0 : Vertex d) := by
    ext ω
    rw [mem_preimage]
    constructor
    · intro h
      have hh := flip_unrestricted a h
      rwa [flipConfig_involutive, hb] at hh
    · intro h
      exact ha ▸ flip_unrestricted a h
  have ht := flipConfig_preserving (w := a) p
  unfold escape
  rw [compl_empty, ← he, ← map_measureReal_apply ht.measurable hm, ht.map_eq]

open scoped Classical in
/-- The internal nearest-neighbor bonds of the shape consisting of r and S. -/
def internal (r : Vertex d) (S : Finset (Vertex d)) : Set (Bond d) :=
  {e | ∀ z ∈ e.val, z ∈ S ∨ z = r}

open scoped Classical in
/-- The root degree in the induced shape. -/
noncomputable def rootDegree (r : Vertex d) (S : Finset (Vertex d)) : ℕ :=
  {e ∈ internal r S | r ∈ e.val}.ncard

open scoped Classical in
/-- All internal bonds are open, all bonds from S to the complement of the
shape are closed, and the root has an infinite open path avoiding S. -/
def inducedAttachment (r : Vertex d) (S : Finset (Vertex d)) : Set (Bond d → Bool) :=
  {ω | (∀ e : Bond d, (∃ z ∈ e.val, z ∈ S) → (ω e = true ↔ e ∈ internal r S)) ∧
       ω ∈ infiniteReach opens (S : Set (Vertex d))ᶜ r}

open scoped Classical in
private theorem internal_touches {S : Finset (Vertex d)} {e : Bond d}
    (he : e ∈ internal r S) : ∃ z ∈ e.val, z ∈ S := by
  obtain ⟨u, v, huv, hne⟩ := bond_ends e
  have hu : u ∈ e.val := by rw [huv]; exact Sym2.mem_mk_left _ _
  have hv : v ∈ e.val := by rw [huv]; exact Sym2.mem_mk_right _ _
  rcases he u hu with h | h
  · exact ⟨u, hu, h⟩
  rcases he v hv with g | g
  · exact ⟨v, hv, g⟩
  exact (hne (h.trans g.symm)).elim

open scoped Classical in
private theorem finite_prescription (r : Vertex d) (S : Finset (Vertex d))
    (hS : ∀ z ∈ S, interior w z) :
    ∃ O C : Finset (Bond d), (∀ e : Bond d, e ∈ O ↔ e ∈ internal r S) ∧
      (∀ e : Bond d, e ∈ C ↔ (∃ z ∈ e.val, z ∈ S) ∧ e ∉ O) := by
  let F : Set (Bond d) := {e | ∃ z ∈ e.val, z ∈ S}
  have hf : F.Finite := by
    have h : (⋃ z ∈ S, {e : Bond d | z ∈ e.val}).Finite := by
      apply S.finite_toSet.biUnion
      intro z hz
      obtain ⟨star, _, _, hstar⟩ := exists_star (hS z hz)
      exact star.finite_toSet.subset fun e he => hstar e he
    apply h.subset
    rintro e ⟨z, he, hz⟩
    exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hz, he⟩⟩
  let O := hf.toFinset.filter fun e => e ∈ internal r S
  refine ⟨O, hf.toFinset.filter (fun e => e ∉ O), ?_, ?_⟩
  · intro e
    unfold O
    rw [Finset.mem_filter, hf.mem_toFinset]
    exact ⟨And.right, fun he => ⟨internal_touches he, he⟩⟩
  · intro e
    rw [Finset.mem_filter, hf.mem_toFinset]
    rfl

open scoped Classical in
private theorem induced_eq {S : Finset (Vertex d)} {O C : Finset (Bond d)}
    (hO : ∀ e : Bond d, e ∈ O ↔ e ∈ internal r S)
    (hC : ∀ e : Bond d, e ∈ C ↔ (∃ z ∈ e.val, z ∈ S) ∧ e ∉ O) :
    inducedAttachment r S = rootedEvent r S O C := by
  ext ω
  simp only [inducedAttachment, mem_ofPred_eq, rootedEvent, mem_inter_iff,
    mem_iInter, opens, mem_compl_iff]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · intro h
    constructor
    · intro e he
      have hm := (hO e).mp he
      exact (h e (internal_touches hm)).mpr hm
    · intro e he ho
      obtain ⟨ht, hn⟩ := (hC e).mp he
      exact hn ((hO e).mpr ((h e ht).mp ho))
  · rintro ⟨hop, hcl⟩ e he
    refine ⟨fun h => ?_, fun h => hop e ((hO e).mpr h)⟩
    by_contra hn
    exact hcl e ((hC e).mpr ⟨he, fun ho => hn ((hO e).mp ho)⟩) h

open scoped Classical in
/-- Exact probability before estimating the infinite connection. The
subtraction is last in the exponent so that natural subtraction is exact. -/
theorem induced_probability (r : Vertex d) (S : Finset (Vertex d)) (hn : r ∉ S)
    (hS : ∀ z ∈ S, interior w z) (p : unitInterval) :
    (iidBonds (Bond d) p).real (inducedAttachment r S) =
      (p : ℝ) ^ (internal r S).ncard *
      (1 - (p : ℝ)) ^ (2*d*S.card + rootDegree r S - 2*(internal r S).ncard) *
      escape p r S := by
  obtain ⟨O, C, hO, hC⟩ := finite_prescription r S hS
  have hdis : Disjoint O C :=
    Finset.disjoint_left.mpr fun e he hc => ((hC e).mp hc).2 he
  have hdeg : rootDegree r S = (O.filter fun e => r ∈ e.val).card := by
    rw [rootDegree, ← Set.ncard_coe_finset]
    congr 1
    ext e
    simp only [Finset.mem_coe, Finset.mem_filter, hO, mem_ofPred_eq]
  have hnum : (internal r S).ncard = O.card := by
    rw [show internal r S = (O : Set (Bond d)) from Set.ext fun e => (hO e).symm,
      Set.ncard_coe_finset]
  have hcount := closure_count S hn hS O C hO hC
  rw [induced_eq hO hC, rooted_probability r S hn O C hdis
        (fun e he => internal_touches ((hO e).mp he)) (fun e he => ((hC e).mp he).1) p,
      hnum, hdeg, ← hcount, Nat.add_sub_cancel]

open scoped Classical in
/-- Root-by-root lower bound for a prescribed induced attachment. The
unrestricted probability is evaluated at the origin. -/
theorem induced_lower (hd : 2 ≤ d) (S : Finset (Vertex d)) (hn : r ∉ S)
    (hr : interior w r) (hS : ∀ z ∈ S, interior w z)
    (y : Boundary w) (hy : neighbor r y.val) {t : ℕ} (ht : 2 + ∑ i, w i ≤ 2 * t)
    (p : unitInterval) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    (p : ℝ) ^ (internal r S).ncard *
      (1 - (p : ℝ)) ^ (2*d*S.card + rootDegree r S - 2*(internal r S).ncard) *
      (escape p (0 : Vertex d) ∅ * ((p : ℝ) ^ t / (1 - (1 - (p : ℝ)) ^ (2*d)))) ≤
        (iidBonds (Bond d) p).real (inducedAttachment r S) := by
  rw [induced_probability r S hn hS p, ← escape_univ_eq_origin hr p]
  exact mul_le_mul_of_nonneg_left (shell_escape hd hr y hy p hp₀ hp₁ S hS ht)
    (mul_nonneg (pow_nonneg hp₀.le _) (pow_nonneg (sub_nonneg.mpr hp₁.le) _))

end Sandpile.Density.Shell

end

end Papers.sandpile_density
