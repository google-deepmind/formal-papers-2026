module

/-
Formalization of Lemma 4.12 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.InterpolationPotts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Unconditional upper bound on the Potts free energy

The interpolation bound at the point mass on the uniform message gives the Bethe
upper bound. Both normalized cavity factors are identically one under this law.
-/

public section
namespace Papers.arxiv_2610_40510.PottsEntropy

open MeasureTheory Filter Topology
open scoped Papers.arxiv_2610_40510

/-- Expected free energy per vertex on the uniform random regular graph. -/
@[expose] noncomputable def freeEnergy (d n q : ℕ) (β : ℝ) : ℝ :=
  1 / (n : ℝ) * ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n

theorem freeEnergy_upper {d q : ℕ} {β : ℝ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    (hb : 0 < β) (hb1 : β < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in admissibleFilter d, freeEnergy d n q β ≤ (pottsPhi d q (β : ℂ)).re + ε := by
  obtain ⟨hPr, _, hπ, hs, _⟩ := Interpolation.pottsKernel_real_props d hq hb.le
  let π : Simplex (Fin q) :=
    ⟨fun a => ((pottsKernel d q).π (β : ℂ) a).re, fun a => (hπ a).le, hs⟩
  have hν : diracMessageDist π ∈ CavityMessageDist
      (fun a => ((pottsKernel d q).π (β : ℂ) a).re) := diracMessageDist_mem π
  have hV := integral_cavityVertexFactor_eq_one (pottsKernel d q) d hPr hπ hs hν
  have hE := integral_cavityEdgeFactor_eq_one (pottsKernel d q) hPr hπ hs hν
  have h := potts_fractional_moment_bound d q hd hq β hb hb1 _ hν (1 / 2)
    (by norm_num) (by norm_num) ε hε
  have hu : pottsFracUpper d q β (1 / 2) (diracMessageDist π) = (pottsPhi d q (β : ℂ)).re := by
    simp only [pottsFracUpper, diracMessageDist, ProbabilityMeasure.coe_mk] at hV hE ⊢
    rw [pi_diracMessage (fun _ : Fin d => π), integral_dirac] at hV
    rw [Measure.dirac_prod_dirac, integral_dirac] at hE
    rw [pi_diracMessage (fun _ : Fin d => π), Measure.dirac_prod_dirac, integral_dirac,
      integral_dirac, hV, hE, Real.one_rpow, Real.log_one, mul_zero, mul_zero, add_zero, sub_zero]
  rw [hu] at h
  exact h

end Papers.arxiv_2610_40510.PottsEntropy
