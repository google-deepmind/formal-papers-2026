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

public import Papers.sandpile_density.PortClusterModel

/-!
# Exterior box connectivity, hole filling `K̂`, and boundary bonds `Π = ∂K̂`
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.ClusterExpansion

open Filter Topology Finset MeasureTheory Asymptotics

section HoleFilling

/-- Lattice connectivity restricted to a subset `S ⊆ ℤ^d`. -/
def ConnectedIn {d : ℕ} (S : Set (Site d)) (x y : Site d) : Prop :=
  x ∈ S ∧ Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ LatticeAdj u v) x y

lemma ConnectedIn.mem_left {d : ℕ} {S : Set (Site d)} {x y : Site d}
    (h : ConnectedIn S x y) : x ∈ S := h.1

lemma ConnectedIn.mem_right {d : ℕ} {S : Set (Site d)} {x y : Site d}
    (h : ConnectedIn S x y) : y ∈ S := by
  induction h.2 with
  | refl => exact h.1
  | tail _ huv _ => exact huv.2.1

lemma ConnectedIn.refl {d : ℕ} {S : Set (Site d)} {x : Site d} (hx : x ∈ S) :
    ConnectedIn S x x :=
  ⟨hx, Relation.ReflTransGen.refl⟩

lemma ConnectedIn.step {d : ℕ} {S : Set (Site d)} {x y : Site d}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : LatticeAdj x y) : ConnectedIn S x y :=
  ⟨hx, Relation.ReflTransGen.single ⟨hx, hy, hxy⟩⟩

lemma ConnectedIn.trans {d : ℕ} {S : Set (Site d)} {x y z : Site d}
    (h1 : ConnectedIn S x y) (h2 : ConnectedIn S y z) : ConnectedIn S x z :=
  ⟨h1.1, h1.2.trans h2.2⟩

lemma ConnectedIn.symm {d : ℕ} {S : Set (Site d)} {x y : Site d}
    (h : ConnectedIn S x y) : ConnectedIn S y x := by
  refine ⟨h.mem_right, ?_⟩
  obtain ⟨_, hpath⟩ := h
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ huv ih => exact Relation.ReflTransGen.head ⟨huv.2.1, huv.1, huv.2.2.symm⟩ ih

lemma ConnectedIn.mono {d : ℕ} {S T : Set (Site d)} (hST : S ⊆ T) {x y : Site d}
    (h : ConnectedIn S x y) : ConnectedIn T x y := by
  refine ⟨hST h.1, ?_⟩
  obtain ⟨_, hpath⟩ := h
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ huv ih => exact ih.tail ⟨hST huv.1, hST huv.2.1, huv.2.2⟩

/-- Walk along a single coordinate axis inside `S`. -/
private lemma connectedIn_line_le {d : ℕ} {S : Set (Site d)} (x : Site d) (j : Fin d)
    {a b : ℤ} (hab : a ≤ b)
    (hS : ∀ t : ℤ, a ≤ t → t ≤ b → setCoord x j t ∈ S) :
    ConnectedIn S (setCoord x j a) (setCoord x j b) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  subst hn
  induction n with
  | zero =>
    simpa using ConnectedIn.refl (hS a le_rfl (by omega))
  | succ n ih =>
    have hprev := ih (by omega) (fun t h1 h2 => hS t h1 (by omega))
    have hstep : LatticeAdj (setCoord x j (a + n)) (setCoord x j (a + (n + 1 : ℕ))) := by
      refine ⟨(j, true), ?_⟩
      simp only [stepSite, stepDelta, ↓reduceIte, setCoord_add_unitVec]
      congr 1
      omega
    exact hprev.trans (ConnectedIn.step (hS _ (by omega) (by omega))
      (hS _ (by omega) (by omega)) hstep)

private lemma connectedIn_line {d : ℕ} {S : Set (Site d)} (x : Site d) (j : Fin d) (a b : ℤ)
    (hS : ∀ t : ℤ, min a b ≤ t → t ≤ max a b → setCoord x j t ∈ S) :
    ConnectedIn S (setCoord x j a) (setCoord x j b) := by
  rcases le_total a b with h | h
  · exact connectedIn_line_le x j h fun t h1 h2 =>
      hS t (by rwa [min_eq_left h]) (by rwa [max_eq_right h])
  · exact (connectedIn_line_le x j h fun t h1 h2 =>
      hS t (by rwa [min_eq_right h]) (by rwa [max_eq_left h])).symm

/-- First coordinate axis `0` when `2 ≤ d`. -/
def axis0 {d : ℕ} (hd : 2 ≤ d) : Fin d := ⟨0, by omega⟩

/-- Second coordinate axis `1` when `2 ≤ d`. -/
def axis1 {d : ℕ} (hd : 2 ≤ d) : Fin d := ⟨1, by omega⟩

lemma axis0_ne_axis1 {d : ℕ} (hd : 2 ≤ d) : axis0 hd ≠ axis1 hd := by
  intro h
  have := congrArg Fin.val h
  simp [axis0, axis1] at this

/-- `ℓ^∞` norm of a lattice site. -/
def siteNorm {d : ℕ} (x : Site d) : ℕ :=
  Finset.univ.sup (fun i : Fin d => (x i).natAbs)

/-- Maximum `ℓ^∞` coordinate of a finite set `K ⊆ ℤ^d`. -/
def boundOf {d : ℕ} (K : Finset (Site d)) : ℕ :=
  K.sup siteNorm

lemma coord_natAbs_le_boundOf {d : ℕ} {K : Finset (Site d)} {x : Site d}
    (hx : x ∈ K) (i : Fin d) : (x i).natAbs ≤ boundOf K := by
  have h1 : (x i).natAbs ≤ siteNorm x :=
    Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)
  have h2 : siteNorm x ≤ boundOf K := Finset.le_sup (f := siteNorm) hx
  exact h1.trans h2

/-- Axis-parallel box `[-M, M]^d ∩ ℤ^d`. -/
noncomputable def box (d M : ℕ) : Finset (Site d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(M : ℤ)) (M : ℤ))

lemma mem_box_iff {d M : ℕ} (x : Site d) :
    x ∈ box d M ↔ ∀ i : Fin d, (x i).natAbs ≤ M := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun i => by omega

/-- Exterior of the box `[-M, M]^d`. -/
def ExtBox (d M : ℕ) : Set (Site d) :=
  {x : Site d | ∃ i : Fin d, M < (x i).natAbs}

/-- Reference exterior site `(M + 1) e₀`. -/
def pInf (d M : ℕ) (hd : 2 ≤ d) : Site d :=
  setCoord 0 (axis0 hd) ((M : ℤ) + 1)

lemma pInf_mem_extBox {d M : ℕ} (hd : 2 ≤ d) : pInf d M hd ∈ ExtBox d M := by
  refine ⟨axis0 hd, ?_⟩
  simp only [pInf, setCoord_self]
  omega

/-- Pivot from `s e_k` (`|s| > M`) to `(M + 1) e_j` inside `ExtBox d M` for `k ≠ j`. -/
private lemma extBox_pivot {d M : ℕ} {k j : Fin d} (hkj : k ≠ j) {s : ℤ}
    (hs : M < s.natAbs) :
    ConnectedIn (ExtBox d M) (setCoord 0 k s) (setCoord 0 j ((M : ℤ) + 1)) := by
  have h1 : ConnectedIn (ExtBox d M)
      (setCoord (setCoord 0 k s) j 0) (setCoord (setCoord 0 k s) j ((M : ℤ) + 1)) := by
    refine connectedIn_line (setCoord 0 k s) j 0 ((M : ℤ) + 1) fun t _ _ => ⟨k, ?_⟩
    rw [setCoord_ne _ _ hkj, setCoord_self]
    exact hs
  have hstart : setCoord (setCoord 0 k s) j 0 = setCoord 0 k s := by
    funext r
    by_cases hrj : r = j
    · subst hrj; simp [setCoord, hkj.symm]
    · simp [setCoord, hrj]
  rw [hstart] at h1
  let mid := setCoord (setCoord 0 k s) j ((M : ℤ) + 1)
  have h2 : ConnectedIn (ExtBox d M) (setCoord mid k s) (setCoord mid k 0) := by
    refine connectedIn_line mid k s 0 fun t _ _ => ⟨j, ?_⟩
    rw [setCoord_ne _ _ hkj.symm]
    simp only [mid, setCoord_self]
    omega
  have hmid : setCoord mid k s = mid := by
    funext r
    by_cases hrk : r = k
    · subst hrk; simp [mid, setCoord, hkj]
    · simp [mid, setCoord, hrk]
  have hend : setCoord mid k 0 = setCoord 0 j ((M : ℤ) + 1) := by
    funext r
    by_cases hrk : r = k
    · subst hrk; simp [mid, setCoord, hkj]
    · by_cases hrj : r = j
      · subst hrj; simp [mid, setCoord, hrk]
      · simp [mid, setCoord, hrk, hrj]
  rw [hmid, hend] at h2
  exact h1.trans h2

/-- For `d ≥ 2`, the exterior of `[-M, M]^d` is connected to `pInf d M hd`. -/
theorem exterior_connected_to_pInf {d M : ℕ} (hd : 2 ≤ d) {x : Site d}
    (hx : x ∈ ExtBox d M) : ConnectedIn (ExtBox d M) x (pInf d M hd) := by
  rcases hx with ⟨k, hk⟩
  -- Step 1: zero out all coordinates `j ≠ k` one by one.
  have hzero : ∀ n : ℕ, n ≤ d →
      ConnectedIn (ExtBox d M) x
        (fun j : Fin d => if j = k ∨ n ≤ j.val then x j else 0) := by
    intro n
    induction n with
    | zero =>
      intro _
      have heq : (fun j : Fin d => if j = k ∨ 0 ≤ j.val then x j else 0) = x := by
        funext j; simp
      rw [heq]
      exact ConnectedIn.refl ⟨k, hk⟩
    | succ n ih =>
      intro hn
      let cur : Site d := fun j : Fin d => if j = k ∨ n ≤ j.val then x j else 0
      have hcur : ConnectedIn (ExtBox d M) x cur := ih (by omega)
      let j₀ : Fin d := ⟨n, by omega⟩
      by_cases hjk : j₀ = k
      · have heq : (fun j : Fin d => if j = k ∨ n + 1 ≤ j.val then x j else 0) = cur := by
          funext j
          by_cases h1 : j = k
          · simp [cur, h1]
          · have hne : j.val ≠ n := fun hv => h1 (by rw [← hjk]; exact Fin.ext hv)
            have hiff : n + 1 ≤ j.val ↔ n ≤ j.val := by omega
            simp [cur, h1, hiff]
        rw [heq]
        exact hcur
      · have hstep : ConnectedIn (ExtBox d M) (setCoord cur j₀ (x j₀)) (setCoord cur j₀ 0) := by
          refine connectedIn_line cur j₀ (x j₀) 0 fun t _ _ => ⟨k, ?_⟩
          rw [setCoord_ne _ _ (Ne.symm hjk)]
          simp [cur, hk]
        have hs1 : setCoord cur j₀ (x j₀) = cur := by
          funext j
          by_cases hj : j = j₀
          · subst hj; simp [cur, setCoord, j₀]
          · simp [setCoord, hj]
        have hs2 : setCoord cur j₀ 0 =
            (fun j : Fin d => if j = k ∨ n + 1 ≤ j.val then x j else 0) := by
          funext j
          by_cases hj : j = j₀
          · subst hj; simp [setCoord, hjk, j₀]
          · have hne : j.val ≠ n := fun hv => hj (Fin.ext hv)
            have hiff : n ≤ j.val ↔ n + 1 ≤ j.val := by omega
            simp [cur, setCoord, hj, hiff]
        rw [hs1, hs2] at hstep
        exact hcur.trans hstep
  have h1 := hzero d le_rfl
  have h1eq : (fun j : Fin d => if j = k ∨ d ≤ j.val then x j else 0) = setCoord 0 k (x k) := by
    funext j
    have hlt : ¬ d ≤ j.val := not_le.mpr j.isLt
    by_cases h : j = k <;> simp [setCoord, hlt, h]
  rw [h1eq] at h1
  -- Step 2: move coordinate `k` to `±(M + 1)`.
  have hcases : (M : ℤ) + 1 ≤ x k ∨ x k ≤ -((M : ℤ) + 1) := by omega
  rcases hcases with hpos | hneg
  · have h2 : ConnectedIn (ExtBox d M) (setCoord 0 k (x k)) (setCoord 0 k ((M : ℤ) + 1)) := by
      refine connectedIn_line 0 k (x k) ((M : ℤ) + 1) fun t ht1 ht2 => ⟨k, ?_⟩
      simp only [setCoord_self]
      omega
    by_cases hk0 : k = axis0 hd
    · subst hk0
      exact h1.trans h2
    · exact (h1.trans h2).trans (extBox_pivot hk0 (by omega))
  · have h2 : ConnectedIn (ExtBox d M) (setCoord 0 k (x k)) (setCoord 0 k (-((M : ℤ) + 1))) := by
      refine connectedIn_line 0 k (x k) (-((M : ℤ) + 1)) fun t ht1 ht2 => ⟨k, ?_⟩
      simp only [setCoord_self]
      omega
    by_cases hk0 : k = axis0 hd
    · subst hk0
      have h3 := extBox_pivot (M := M) (axis0_ne_axis1 hd) (s := -((M : ℤ) + 1)) (by omega)
      have h4 := extBox_pivot (M := M) (axis0_ne_axis1 hd).symm (s := (M : ℤ) + 1) (by omega)
      exact ((h1.trans h2).trans h3).trans h4
    · exact (h1.trans h2).trans (extBox_pivot hk0 (by omega))

/-- Unbounded component of `Kᶜ`: sites reachable from `pInf d (boundOf K) hd` in `Kᶜ`. -/
def UnboundedComp {d : ℕ} (K : Finset (Site d)) (hd : 2 ≤ d) : Set (Site d) :=
  {x : Site d | ConnectedIn (K : Set (Site d))ᶜ x (pInf d (boundOf K) hd)}

/-- Filled finite set `K̂`: complement of the unbounded component of `Kᶜ`,
realized as a `Finset`. -/
noncomputable def filledK {d : ℕ} (K : Finset (Site d)) (hd : 2 ≤ d) : Finset (Site d) := by
  classical
  exact (box d (boundOf K)).filter (fun x => ¬ x ∈ UnboundedComp K hd)

lemma extBox_subset_compl {d : ℕ} (K : Finset (Site d)) :
    ExtBox d (boundOf K) ⊆ (K : Set (Site d))ᶜ := by
  intro x hx hxK
  rcases hx with ⟨i, hi⟩
  have := coord_natAbs_le_boundOf hxK i
  omega

lemma extBox_subset_unboundedComp {d : ℕ} (K : Finset (Site d)) (hd : 2 ≤ d) :
    ExtBox d (boundOf K) ⊆ UnboundedComp K hd := fun _ hx =>
  (exterior_connected_to_pInf hd hx).mono (extBox_subset_compl K)

/-- `x ∈ K̂` if and only if `x` does not belong to the unbounded component of `Kᶜ`. -/
theorem mem_filledK_iff {d : ℕ} (K : Finset (Site d)) (hd : 2 ≤ d) (x : Site d) :
    x ∈ filledK K hd ↔ x ∉ UnboundedComp K hd := by
  classical
  simp only [filledK, Finset.mem_filter, and_iff_right_iff_imp]
  intro hnot
  by_contra hbox
  rw [mem_box_iff] at hbox
  push Not at hbox
  exact hnot (extBox_subset_unboundedComp K hd hbox)

/-- A site lies in the distinguished exterior precisely when its component in
the complement of the original set is infinite. This also handles sites of
the original set, which have no admissible path even to themselves. -/
theorem mem_unboundedComp_iff {d : ℕ} (K : Finset (Site d)) (hd : 2 ≤ d) (x : Site d) :
    x ∈ UnboundedComp K hd ↔
      {y : Site d | ConnectedIn (K : Set (Site d))ᶜ x y}.Infinite := by
  constructor
  · intro hx hfin
    let H := hfin.toFinset
    let z := pInf d (boundOf K + boundOf H) hd
    have hz : z ∈ UnboundedComp K hd := by
      refine extBox_subset_unboundedComp K hd ⟨axis0 hd, ?_⟩
      simp only [z, pInf, setCoord_self]
      omega
    have hzH : z ∈ H :=
      (Set.Finite.mem_toFinset hfin).mpr (ConnectedIn.trans hx (ConnectedIn.symm hz))
    have h := coord_natAbs_le_boundOf hzH (axis0 hd)
    simp only [z, pInf, setCoord_self] at h
    omega
  · intro hinf
    by_contra hx
    apply hinf
    refine (filledK K hd).finite_toSet.subset ?_
    intro z hz
    rw [Finset.mem_coe, mem_filledK_iff]
    exact fun hu => hx (ConnectedIn.trans hz hu)

/-- The fill consists of the original set and all finite components of its complement.
For a site of the original set, the set of sites reachable in the complement is empty. -/
theorem mem_filledK_iff_finite {d : ℕ} (K : Finset (Site d)) (hd : 2 ≤ d) (x : Site d) :
    x ∈ filledK K hd ↔
      {y : Site d | ConnectedIn (K : Set (Site d))ᶜ x y}.Finite := by
  rw [mem_filledK_iff, mem_unboundedComp_iff]
  exact not_not

lemma subset_filledK {d : ℕ} (K : Finset (Site d)) (hd : 2 ≤ d) : K ⊆ filledK K hd := by
  intro x hx
  rw [mem_filledK_iff]
  intro hU
  exact hU.mem_left hx

/-- The complement `(K̂)ᶜ` is connected. -/
theorem compl_filledK_connected {d : ℕ} (K : Finset (Site d)) (hd : 2 ≤ d)
    {x y : Site d} (hx : x ∉ filledK K hd) (hy : y ∉ filledK K hd) :
    ConnectedIn (filledK K hd : Set (Site d))ᶜ x y := by
  have to_pInf : ∀ z, z ∉ filledK K hd →
      ConnectedIn (filledK K hd : Set (Site d))ᶜ z (pInf d (boundOf K) hd) := by
    intro z hz
    have hzU : z ∈ UnboundedComp K hd := by
      by_contra h; exact hz ((mem_filledK_iff K hd z).mpr h)
    have hstep : ∀ a b, ConnectedIn (K : Set (Site d))ᶜ a b →
        b ∈ UnboundedComp K hd → ConnectedIn (filledK K hd : Set (Site d))ᶜ a b := by
      intro a b hab hb
      obtain ⟨_, hpath⟩ := hab
      induction hpath with
      | refl =>
        exact ConnectedIn.refl (by
          change a ∉ filledK K hd
          rw [mem_filledK_iff]; push Not; exact hb)
      | @tail u v h1 huv ih =>
        have huU : u ∈ UnboundedComp K hd :=
          (ConnectedIn.step huv.1 huv.2.1 huv.2.2).trans hb
        have huC : u ∈ (filledK K hd : Set (Site d))ᶜ := by
          change u ∉ filledK K hd
          rw [mem_filledK_iff]; push Not; exact huU
        have hvC : v ∈ (filledK K hd : Set (Site d))ᶜ := by
          change v ∉ filledK K hd
          rw [mem_filledK_iff]; push Not; exact hb
        exact (ih huU).trans (ConnectedIn.step huC hvC huv.2.2)
    exact hstep z _ hzU (ConnectedIn.refl (extBox_subset_compl K (pInf_mem_extBox hd)))
  exact (to_pInf x hx).trans (to_pInf y hy).symm

/-- Every boundary site of `K̂` (adjacent to `(K̂)ᶜ`) must belong to `K`. -/
theorem mem_K_of_mem_filledK_adj_compl {d : ℕ} {K : Finset (Site d)} {hd : 2 ≤ d}
    {u v : Site d} (hu : u ∈ filledK K hd) (hv : v ∉ filledK K hd) (huv : LatticeAdj u v) :
    u ∈ K := by
  by_contra huK
  have hvU : v ∈ UnboundedComp K hd := by
    by_contra h; exact hv ((mem_filledK_iff K hd v).mpr h)
  have huU : u ∈ UnboundedComp K hd :=
    (ConnectedIn.step huK hvU.mem_left huv).trans hvU
  exact ((mem_filledK_iff K hd u).mp hu) huU

/-- If `K` is connected and nonempty, then `K̂` is connected. -/
theorem filledK_connected {d : ℕ} {K : Finset (Site d)} (hd : 2 ≤ d)
    (hKconn : ∀ a ∈ K, ∀ b ∈ K, ConnectedIn (K : Set (Site d)) a b)
    {x y : Site d} (hx : x ∈ filledK K hd) (hy : y ∈ filledK K hd) :
    ConnectedIn (filledK K hd : Set (Site d)) x y := by
  have to_K : ∀ z ∈ filledK K hd, ∃ w ∈ K, ConnectedIn (filledK K hd : Set (Site d)) z w := by
    intro z hz
    classical
    let i0 := axis0 hd
    let ray (t : ℕ) : Site d := setCoord z i0 (z i0 + t)
    have hbox : (z i0).natAbs ≤ boundOf K := by
      have : z ∈ box d (boundOf K) := (Finset.mem_filter.mp hz).1
      exact (mem_box_iff z).mp this i0
    have hex : ∃ t : ℕ, ray t ∉ filledK K hd := by
      refine ⟨2 * boundOf K + 1, ?_⟩
      rw [mem_filledK_iff]
      push Not
      refine extBox_subset_unboundedComp K hd ⟨i0, ?_⟩
      simp only [ray, setCoord_self]
      omega
    let tStar := Nat.find hex
    have hray0 : ray 0 = z := by
      funext j
      by_cases h : j = i0 <;> simp [ray, setCoord, h]
    have htPos : 0 < tStar := by
      by_contra h0
      have ht0 : tStar = 0 := by omega
      have hspec : ray tStar ∉ filledK K hd := Nat.find_spec hex
      rw [ht0, hray0] at hspec
      exact hspec hz
    let t0 := tStar - 1
    have hall : ∀ t ≤ t0, ray t ∈ filledK K hd := by
      intro t ht
      by_contra hnot
      have hmin := Nat.find_min hex (show t < tStar by omega)
      exact hmin hnot
    have hout : ray (t0 + 1) ∉ filledK K hd := by
      have hEq : t0 + 1 = tStar := by omega
      rw [hEq]
      exact Nat.find_spec hex
    have hadj : LatticeAdj (ray t0) (ray (t0 + 1)) := by
      refine ⟨(i0, true), ?_⟩
      simp only [stepSite, stepDelta, ↓reduceIte, ray, setCoord_add_unitVec]
      congr 1
      omega
    have hwK : ray t0 ∈ K := mem_K_of_mem_filledK_adj_compl (hall t0 le_rfl) hout hadj
    have hconn : ConnectedIn (filledK K hd : Set (Site d)) (ray 0) (ray t0) := by
      have h0 : ray 0 = setCoord z i0 (z i0) := by simp [ray]
      rw [h0]
      refine connectedIn_line_le z i0 (a := z i0) (b := z i0 + t0) (by omega) ?_
      intro s hs1 hs2
      have hsEq : s = z i0 + (s - z i0).toNat := by omega
      rw [hsEq]
      exact hall (s - z i0).toNat (by omega)
    rw [hray0] at hconn
    exact ⟨ray t0, hwK, hconn⟩
  rcases to_K x hx with ⟨wx, hwxK, hcx⟩
  rcases to_K y hy with ⟨wy, hwyK, hcy⟩
  have hmid : ConnectedIn (filledK K hd : Set (Site d)) wx wy :=
    (hKconn wx hwxK wy hwyK).mono (fun _ ha => subset_filledK K hd ha)
  exact (hcx.trans hmid).trans hcy.symm

/-- Boolean indicator of boundary bonds of a finite set `K ⊆ ℤ^d`. -/
def isBoundary {d : ℕ} (K : Finset (Site d)) (e : Bond d) : Bool :=
  xor (decide (bondLo e ∈ K)) (decide (bondHi e ∈ K))

/-- Finite set `Π = ∂K` of lattice bonds with exactly one endpoint in `K`. -/
def boundaryBonds {d : ℕ} (K : Finset (Site d)) : Finset (Bond d) :=
  (K.biUnion incidentBonds).filter (fun e => isBoundary K e = true)

lemma mem_boundaryBonds_iff {d : ℕ} (K : Finset (Site d)) (e : Bond d) :
    e ∈ boundaryBonds K ↔
      (bondLo e ∈ K ∧ bondHi e ∉ K) ∨ (bondLo e ∉ K ∧ bondHi e ∈ K) := by
  simp only [boundaryBonds, Finset.mem_filter, Finset.mem_biUnion, mem_incidentBonds_iff]
  constructor
  · rintro ⟨_, hb⟩
    by_cases h1 : bondLo e ∈ K <;> by_cases h2 : bondHi e ∈ K <;>
      simp [isBoundary, h1, h2] at hb ⊢
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨bondLo e, h1, Or.inl rfl⟩, by simp [isBoundary, h1, h2]⟩
    · exact ⟨⟨bondHi e, h2, Or.inr rfl⟩, by simp [isBoundary, h1, h2]⟩

lemma isBoundary_eq_true_iff {d : ℕ} (K : Finset (Site d)) (e : Bond d) :
    isBoundary K e = true ↔ e ∈ boundaryBonds K := by
  rw [mem_boundaryBonds_iff]
  by_cases h1 : bondLo e ∈ K <;> by_cases h2 : bondHi e ∈ K <;> simp [isBoundary, h1, h2]

/-- If `K` is the open cluster of `0` in `ω`, then every bond in `∂K̂` is closed in `ω`. -/
theorem boundary_filledK_closed {d : ℕ} (hd : 2 ≤ d) {ω : Config d} {K : Finset (Site d)}
    (hK : OpenCluster ω = (K : Set (Site d))) {e : Bond d}
    (he : e ∈ boundaryBonds (filledK K hd)) : ω e = false := by
  cases hval : ω e
  · rfl
  · rcases (mem_boundaryBonds_iff _ _).mp he with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · have hadj : LatticeAdj (bondLo e) (bondHi e) :=
        ⟨(e.2, true), by simp [stepSite, stepDelta, bondLo, bondHi]⟩
      have hloK : bondLo e ∈ K := mem_K_of_mem_filledK_adj_compl hlo hhi hadj
      have hloC : bondLo e ∈ OpenCluster ω := by rw [hK]; exact hloK
      have hhiC : bondHi e ∈ OpenCluster ω :=
        hloC.tail ⟨(e.2, true), by simp [stepSite, stepDelta, bondLo, bondHi],
          by simpa [stepBond, bondLo] using hval⟩
      have hhiK : bondHi e ∈ K := by rwa [hK] at hhiC
      exact absurd (subset_filledK K hd hhiK) hhi
    · have hadj : LatticeAdj (bondHi e) (bondLo e) :=
        ⟨(e.2, false), by simp [stepSite, stepDelta, bondLo, bondHi]⟩
      have hhiK : bondHi e ∈ K := mem_K_of_mem_filledK_adj_compl hhi hlo hadj
      have hhiC : bondHi e ∈ OpenCluster ω := by rw [hK]; exact hhiK
      have hloC : bondLo e ∈ OpenCluster ω :=
        hhiC.tail ⟨(e.2, false), by simp [stepSite, stepDelta, bondLo, bondHi],
          by simpa [stepBond, bondLo, bondHi] using hval⟩
      have hloK : bondLo e ∈ K := by rwa [hK] at hloC
      exact absurd (subset_filledK K hd hloK) hlo

end HoleFilling

end Sandpile.ClusterExpansion

end

end Papers.sandpile_density
