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

public import Papers.sandpile_density.PortShellIndex
public import Papers.sandpile_density.PortClusterProof

/-!
# Enumerating rooted attachments

The finite index set splits into three parts. For each square orientation
we choose a root and, for the decorated square, one of the exterior
neighbours of the opposite corner. For a ladder the order of the axes
specifies the long axis.
-/

namespace Papers.sandpile_density

@[expose] public section

namespace Sandpile.Density.Shell.AttachmentIndex

variable {d : ℕ}

noncomputable section

/-- Index type for bare-square orientations and roots. -/
abbrev BareCodes (d : ℕ) :=
  Σ u : ↥(squareAxes d), ↥(sq u.val.1 u.val.2)

/-- Index type for leaf-square orientations, leaf labels, and roots. -/
abbrev LeafCodes (d : ℕ) :=
  Σ u : ↥(squareAxes d), Fin (2 * d - 2) × ↥(sq u.val.1 u.val.2)

/-- Index type for ladder orientations and roots. -/
abbrev LadderCodes (d : ℕ) :=
  Σ u : ↥(ladderAxes d), ↥(lad u.val.1 u.val.2)

/-- Equivalence enumerating all rooted attachment types as a finite sum type. -/
def enumerate (d : ℕ) :
    BareCodes d ⊕ LeafCodes d ⊕ LadderCodes d ≃ AttachmentIndex d where
  toFun
    | .inl ⟨u, r⟩ => .bare u.val.1 u.val.2 ((mem_squareAxes _).mp u.property) r.val r.property
    | .inr (.inl ⟨u, j, r⟩) =>
      .leaf u.val.1 u.val.2 ((mem_squareAxes _).mp u.property) r.val r.property j
    | .inr (.inr ⟨u, r⟩) =>
      .ladder u.val.1 u.val.2 ((mem_ladderAxes _).mp u.property) r.val r.property
  invFun
    | .bare a b hab r hr => .inl ⟨⟨(a,b), (mem_squareAxes _).mpr hab⟩, ⟨r,hr⟩⟩
    | .leaf a b hab r hr j => .inr (.inl ⟨⟨(a,b), (mem_squareAxes _).mpr hab⟩, j, ⟨r,hr⟩⟩)
    | .ladder a b hab r hr => .inr (.inr ⟨⟨(a,b), (mem_ladderAxes _).mpr hab⟩, ⟨r,hr⟩⟩)
  left_inv := by
    rintro (⟨u,r⟩ | ⟨u,j,r⟩ | ⟨u,r⟩) <;> rfl
  right_inv := by
    intro i
    cases i <;> rfl

instance instFintype (d : ℕ) : Fintype (AttachmentIndex d) :=
  Fintype.ofEquiv _ (enumerate d)

variable {M : Type*} [AddCommMonoid M]

/-- Every square has four root choices. Every ladder has eight.
The leaf label ranges independently of the square root. -/
theorem sum_all (f : AttachmentIndex d → M) :
    ∑ i, f i =
      (∑ u : ↥(squareAxes d), ∑ r : ↥(sq u.val.1 u.val.2),
        f (.bare u.val.1 u.val.2 ((mem_squareAxes _).mp u.property) r.val r.property)) +
      (∑ u : ↥(squareAxes d), ∑ j : Fin (2 * d - 2), ∑ r : ↥(sq u.val.1 u.val.2),
        f (.leaf u.val.1 u.val.2 ((mem_squareAxes _).mp u.property) r.val r.property j)) +
      (∑ u : ↥(ladderAxes d), ∑ r : ↥(lad u.val.1 u.val.2),
        f (.ladder u.val.1 u.val.2 ((mem_ladderAxes _).mp u.property) r.val r.property)) := by
  rw [← Equiv.sum_comp (enumerate d) f, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [BareCodes, LeafCodes, LadderCodes, Fintype.sum_sigma, Fintype.sum_prod_type, add_assoc]
  rfl

/-- A version using sums over the coordinate finsets, convenient when
the summands are specified without the proofs in the index. -/
theorem sum_all_of_cases (f : AttachmentIndex d → M)
    (B : Fin d → Fin d → Vertex d → M)
    (L : Fin d → Fin d → Fin (2 * d - 2) → Vertex d → M)
    (A : Fin d → Fin d → Vertex d → M)
    (hb : ∀ a b h r hr, f (.bare a b h r hr) = B a b r)
    (hl : ∀ a b h r hr j, f (.leaf a b h r hr j) = L a b j r)
    (ha : ∀ a b h r hr, f (.ladder a b h r hr) = A a b r) :
    ∑ i, f i =
      (∑ u ∈ squareAxes d, ∑ r ∈ sq u.1 u.2, B u.1 u.2 r) +
      (∑ u ∈ squareAxes d, ∑ j : Fin (2 * d - 2), ∑ r ∈ sq u.1 u.2, L u.1 u.2 j r) +
      (∑ u ∈ ladderAxes d, ∑ r ∈ lad u.1 u.2, A u.1 u.2 r) := by
  rw [sum_all]
  simp only [hb, hl, ha, Finset.sum_coe_sort]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Finset.sum_coe_sort (squareAxes d) (fun u => ∑ r ∈ sq u.1 u.2, B u.1 u.2 r)
  · exact Finset.sum_coe_sort (squareAxes d)
      (fun u => ∑ j : Fin (2 * d - 2), ∑ r ∈ sq u.1 u.2, L u.1 u.2 j r)
  · exact Finset.sum_coe_sort (ladderAxes d) (fun u => ∑ r ∈ lad u.1 u.2, A u.1 u.2 r)

private theorem split_root (p : unitInterval) (K J : ℝ) (a b : Fin d) :
    ∑ r ∈ lad a b, (if r a = 1 ∨ r a = 4 then K else J) * ladderProb p a b r =
      K * cornerSum p a b + J * interiorSum p a b := by
  unfold cornerSum interiorSum
  rw [← Finset.sum_filter_add_sum_filter_not (lad a b) (fun r => r a = 1 ∨ r a = 4),
    Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (fun x y : ℝ => x + y) ?_ ?_
  · exact Finset.sum_congr rfl fun r hr => by rw [ite_eq_left (Finset.mem_filter.mp hr).2]
  · exact Finset.sum_congr rfl fun r hr => by rw [ite_eq_right (Finset.mem_filter.mp hr).2]

/-- For each of the four root classes, multiply the attachment probability by
its weight. The sum over all rooted shapes gives the four intensities. -/
theorem sum_weight_probability (p : unitInterval) (w : AttachmentIndex d → ℝ)
    (B L K J : ℝ)
    (hb : ∀ a b h r hr, w (.bare a b h r hr) = B)
    (hl : ∀ a b h r hr j, w (.leaf a b h r hr j) = L)
    (ha : ∀ a b h r hr, w (.ladder a b h r hr) = if r a = 1 ∨ r a = 4 then K else J) :
    ∑ i : AttachmentIndex d,
        w i * (iidBonds (Bond d) p).real (inducedAttachment i.root i.nonroots) =
      B * bareIntensity d p + L * leafIntensity d p +
        (K * cornerIntensity d p + J * interiorIntensity d p) := by
  rw [sum_all_of_cases
        (fun i : AttachmentIndex d =>
          w i * (iidBonds (Bond d) p).real (inducedAttachment i.root i.nonroots))
        (fun a b r => B * bareProb p a b r)
        (fun a b j r => L * leafProb p a b j r)
        (fun a b r => (if r a = 1 ∨ r a = 4 then K else J) * ladderProb p a b r)
        (by intros; rw [hb]; rfl) (by intros; rw [hl]; rfl) (by intros; rw [ha]; rfl)]
  simp only [split_root, bareIntensity, leafIntensity, cornerIntensity, interiorIntensity,
    bareSum, leafSum, Finset.mul_sum, Finset.sum_add_distrib]

/-- Expected excess per lattice site, before conditioning on the cluster. -/
theorem sum_excess_probability (d : ℕ) (p : unitInterval) :
    ∑ i : AttachmentIndex d, (i.excess : ℝ) *
      (iidBonds (Bond d) p).real (inducedAttachment i.root i.nonroots) =
      leafIntensity d p + (2 * cornerIntensity d p + interiorIntensity d p) := by
  have h := sum_weight_probability p (fun i : AttachmentIndex d => (i.excess : ℝ))
    0 1 2 1 (by intros; simp [excess]) (by intros; simp [excess])
    (by intros; simp only [excess]; split <;> norm_num)
  simpa only [zero_mul, zero_add, one_mul] using h

/-- Expected deficit per lattice site, before conditioning on the cluster. -/
theorem sum_deficit_probability (d : ℕ) (p : unitInterval) :
    ∑ i : AttachmentIndex d, (i.deficit : ℝ) *
      (iidBonds (Bond d) p).real (inducedAttachment i.root i.nonroots) =
      bareIntensity d p + (cornerIntensity d p + 2 * interiorIntensity d p) := by
  have h := sum_weight_probability p (fun i : AttachmentIndex d => (i.deficit : ℝ))
    1 0 1 2 (by intros; simp [deficit]) (by intros; simp [deficit])
    (by intros; simp only [deficit]; split <;> norm_num)
  simpa only [zero_mul, add_zero, one_mul] using h

end

end Sandpile.Density.Shell.AttachmentIndex

end

end Papers.sandpile_density
