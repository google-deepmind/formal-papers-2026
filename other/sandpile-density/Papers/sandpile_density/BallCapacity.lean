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

public import Papers.sandpile_density.PortClusterMeans
public import Papers.sandpile_density.BallMean
public import Papers.sandpile_density.BallWindow

/-!
# Stable capacity in a cluster window

Every site in the infinite cluster has an open neighbour. Subtracting
one from its open degree therefore gives the same capacity over the
natural numbers and the reals. At the boundary, edges leaving the box
still contribute to the degree.
-/

namespace Papers.sandpile_density

@[expose] public section

open SandpileBall Sandpile.Density
open Sandpile.ClusterExpansion (readShell readShell_apply incidentBonds shellBond
  shellBond_surjective shellBond_injective mem_incidentBonds_iff bondLo bondHi)

namespace SandpileIntegration

variable {d : ℕ}

/-- The unordered open bonds meeting a site are counted by the two signs
of each coordinate direction in the percolation model. -/
theorem ball_site_degree (ω : Config d) (x : Site d) :
    {e : Shell.Bond d | x ∈ e.val ∧ (readShell d).symm ω e = true}.ncard = degree ω x := by
  classical
  let F := (incidentBonds x).filter (fun b => ω b = true)
  have read_back (b : Bond d) : (readShell d).symm ω (shellBond b) = ω b :=
    (readShell_apply ((readShell d).symm ω) b).symm.trans
      (congrFun ((readShell d).apply_symm_apply ω) b)
  have heq : {e : Shell.Bond d | x ∈ e.val ∧ (readShell d).symm ω e = true} =
      (F.image shellBond : Set (Shell.Bond d)) := by
    ext e
    obtain ⟨b, rfl⟩ := shellBond_surjective e
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
      shellBond_injective.eq_iff, exists_eq_right, read_back]
    change (x ∈ s(bondLo b, bondHi b) ∧ _) ↔ b ∈ F
    simp only [F, Finset.mem_filter, mem_incidentBonds_iff, Sym2.mem_iff]
    exact and_congr (or_congr eq_comm eq_comm) Iff.rfl
  have hcount : F.card = ∑ b ∈ incidentBonds x, if ω b then (1 : ℕ) else 0 := by
    simp [Finset.sum_boole, F]
  rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ shellBond_injective,
    hcount, incidentBonds, Finset.sum_image (Sandpile.ClusterExpansion.stepBond_injective _).injOn,
    Fintype.sum_prod_type, degree]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp [bondIndicator, Sandpile.ClusterExpansion.stepBond, ball_unitVec]

/-- The finite capacity sum agrees with the infinite-cluster sum in the
spatial ergodic theorem. -/
theorem boxCluster_capacity (ω : Config d) (a b : Fin d → ℝ) (o : Site d) {n : ℕ}
    (hn : 0 < n) :
    ((∑ x ∈ boxCluster ω a b o n,
      ({e : Shell.Bond d | x ∈ e.val ∧ (readShell d).symm ω e = true}.ncard - 1) : ℕ) : ℝ) =
    ∑ᶠ x ∈ {x : Site d | x ∈ infiniteCluster ω ∧ scaledPosition d o n x ∈ axisBox a b},
      ((degree ω x : ℝ) - 1) := by
  rw [Nat.cast_sum, ← sum_boxCluster ω a b o hn (fun x => (degree ω x : ℝ) - 1)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hdeg := one_le_degree ((mem_boxCluster hn).mp hx).1
  rw [ball_site_degree, Nat.cast_sub hdeg, Nat.cast_one]

end SandpileIntegration

end

end Papers.sandpile_density
