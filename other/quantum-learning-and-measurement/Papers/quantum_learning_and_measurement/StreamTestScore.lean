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

public import Papers.quantum_learning_and_measurement.StreamBase

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The phase score for a list of binary experiments

The sites may have unrelated dimensions and process spaces. The denominator
uses one constant for the whole list. The absolute value in the numerator
is taken after summation, so the local complex contrasts can cancel.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace Phase.Stream

variable {ι : Type} {n : ι → Type} [∀ i, Fintype (n i)]
  {X Y Z : ∀ i, Mat (n i)}

section
variable [Fintype ι]

/-- `binaryContrast` is given by `∑ i, ((Y i - X i) * Z i).trace`. -/
def binaryContrast (X Y Z : ∀ i, Mat (n i)) : ℂ :=
  ∑ i, ((Y i - X i) * Z i).trace

/-- `binaryCharge` is given by `11/32 + ∑ i, (1 - rp (mid (X i) (Y i)) (Z i))`. -/
def binaryCharge (X Y Z : ∀ i, Mat (n i)) : ℝ :=
  11/32 + ∑ i, (1 - rp (mid (X i) (Y i)) (Z i))

/-- `binaryScore` is given by `‖binaryContrast X Y Z‖ / binaryCharge X Y Z`. -/
def binaryScore (X Y Z : ∀ i, Mat (n i)) : ℝ :=
  ‖binaryContrast X Y Z‖ / binaryCharge X Y Z

theorem binaryContrast_continuous (X Y : ∀ i, Mat (n i)) :
    Continuous (binaryContrast X Y) :=
  continuous_finsetSum _ fun i _ =>
    (continuous_trace_mul (Y i - X i)).comp (continuous_apply i)

theorem binaryCharge_continuous (X Y : ∀ i, Mat (n i)) :
    Continuous (binaryCharge X Y) :=
  continuous_const.add (continuous_finsetSum _ fun i _ =>
    continuous_const.sub ((continuous_rp (mid (X i) (Y i))).comp (continuous_apply i)))

end

variable [∀ i, DecidableEq (n i)] {V : Spaces n}

/-- Feasibility is local, with no alignment restriction at the midpoint. -/
def binarySet (V : Spaces n) : Set (∀ i, Mat (n i)) :=
  {Z | ∀ i, cross (V i) (Z i)}

theorem binarySet_compact [∀ i, Nonempty (n i)] (V : Spaces n) :
    IsCompact (binarySet V) :=
  isCompact_pi_infinite (s := fun i => {Z | cross (V i) Z}) fun i => cross_compact (V i)

theorem binarySet_nonempty [∀ i, Nonempty (n i)] (hv : ∀ i, traceless (V i)) :
    (binarySet V).Nonempty := by
  choose Z hZ using fun i => cross_nonempty (hv i)
  exact ⟨Z,hZ⟩

variable [Fintype ι]

/-- The unrestricted complex score in the list discrimination problem. -/
def kappa (V : Spaces n) (X Y : ∀ i, Mat (n i)) : ℝ :=
  sSup (binaryScore X Y '' binarySet V)

lemma binaryCharge_pos (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hz : ∀ i, cross (V i) (Z i)) : 0 < binaryCharge X Y Z :=
  add_pos_of_pos_of_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => (hz i).loss_nonneg ((hx i).mid (hy i)))

theorem binaryScore_continuous (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    ContinuousOn (binaryScore X Y) (binarySet V) :=
  (binaryContrast_continuous X Y).norm.continuousOn.div₀
    (binaryCharge_continuous X Y).continuousOn (fun _ hz => (binaryCharge_pos hx hy hz).ne')

variable [∀ i, Nonempty (n i)]

theorem kappa_greatest (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    IsGreatest (binaryScore X Y '' binarySet V) (kappa V X Y) := by
  obtain ⟨Z,hz,hmax⟩ := (binarySet_compact V).exists_isMaxOn
    (binarySet_nonempty hv) (binaryScore_continuous hx hy)
  have hg : IsGreatest (binaryScore X Y '' binarySet V) (binaryScore X Y Z) := by
    refine ⟨⟨Z,hz,rfl⟩,?_⟩
    rintro _ ⟨W,hw,rfl⟩
    exact isMaxOn_iff.mp hmax W hw
  rwa [kappa, hg.csSup_eq]

theorem kappa_attained (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    ∃ Z, (∀ i, cross (V i) (Z i)) ∧ binaryScore X Y Z = kappa V X Y :=
  (kappa_greatest hv hx hy).1

theorem binaryScore_le_kappa (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hz : ∀ i, cross (V i) (Z i)) : binaryScore X Y Z ≤ kappa V X Y :=
  (kappa_greatest hv hx hy).2 ⟨Z,hz,rfl⟩

theorem kappa_nonneg (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i)) :
    0 ≤ kappa V X Y := by
  obtain ⟨Z,hz,he⟩ := kappa_attained hv hx hy
  exact (div_nonneg (norm_nonneg _) (binaryCharge_pos hx hy hz).le).trans_eq he


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
