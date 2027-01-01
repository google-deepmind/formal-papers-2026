module

/-
Formalization of Appendix A.3 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.PottsEdgeTV
public import Papers.arxiv_2610_40510.PottsCavity
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# The Bethe-state decomposition and cavity formula in Appendix A.3

Under the replica-symmetry assumption of Lemma 4.12 the whole configuration
space is a single Bethe state. Its cavity messages are the one-site laws in
the graph with the indicated edge removed. The quantitative edge estimate
comes from the switch argument of `PottsEdgeTV`. The independent entropy proof
of the mean limit and the evaluation of the cavity functional then yield
the iterated-limit formula, for every diverging budget of states.
-/

public section
namespace Papers.arxiv_2610_40510

open Finset Filter Topology MeasureTheory
open scoped Finset Papers.arxiv_2610_40510

variable {q n d L : ℕ} {β : ℝ}

namespace PottsEntropy

/-- A single nonexceptional state with all assignments. -/
@[expose] noncomputable def oneClass (hq : 2 ≤ q) (n : ℕ) (hL : 1 ≤ L) :
    PottsBetheStateDecomp q n L where
  numStates := 1
  numStates_le := hL
  stateOf _ := (0 : Fin 1).succ
  cavityMsg _ _ _ := uniform hq

/-- One state of full mass as soon as the budget permits it. -/
@[expose] noncomputable def rsStates (hq : 2 ≤ q) (n L : ℕ) : PottsBetheStateDecomp q n L :=
  if hL : 1 ≤ L then oneClass hq n hL else
    { numStates := 0
      numStates_le := Nat.zero_le _
      stateOf := fun _ => 0
      cavityMsg := Fin.elim0 }

private lemma class_all (hq : 2 ≤ q) (n : ℕ) (hL : 1 ≤ L)
    (h : Fin (oneClass hq n hL).numStates) :
    (oneClass hq n hL).stateEvent h.succ = univ := by
  change Fin 1 at h
  rw [Subsingleton.elim h 0]
  simp [PottsBetheStateDecomp.stateEvent, oneClass]

private lemma class_exception (hq : 2 ≤ q) (n : ℕ) (hL : 1 ≤ L) :
    (oneClass hq n hL).stateEvent 0 = ∅ := by
  exact filter_eq_empty_iff.mpr fun _ _ => Fin.succ_ne_zero (0 : Fin 1)

/-- Every message is a conditional Gibbs marginal in the graph obtained by deleting
the corresponding edge. This holds even before any limit in the graph size. -/
theorem rsStates_msg (d : ℕ) (hq : 2 ≤ q) (G : SimpleGraph (Fin n)) (β : ℝ)
    (u v : Fin n) (a : Fin q) (h : Fin (rsStates hq n L).numStates) :
    ((rsStates hq n L).cavityMsg h u v).1 a =
      condMarginal1 (gibbsProb (pottsKernel d q) (G.deleteEdges {s(u, v)}) β)
        ((rsStates hq n L).stateEvent h.succ) u a := by
  have : NeZero q := ⟨by omega⟩
  revert h
  by_cases hL : 1 ≤ L
  · rw [rsStates, dite_eq_left hL]
    intro h
    rw [class_all, condMarginal1, sum_gibbsProb, ite_eq_right one_ne_zero, div_one]
    exact (marginal1_gibbsProb_potts d (by omega) (G.deleteEdges {s(u, v)}) β u a).symm
  · rw [rsStates, dite_eq_right hL]
    exact fun h => Fin.elim0 h

lemma rsStates_ex (d : ℕ) (hq : 2 ≤ q) (G : SimpleGraph (Fin n)) (β : ℝ) (hL : 1 ≤ L) :
    pottsCPExceptionalMass d G (rsStates hq n L) β = 0 := by
  rw [rsStates, dite_eq_left hL, pottsCPExceptionalMass, PottsBetheStateDecomp.stateMass,
    class_exception, sum_empty]

lemma rsStates_msg_avg (d : ℕ) (hq : 2 ≤ q) (G : SimpleGraph (Fin n)) (β : ℝ) (hL : 1 ≤ L) :
    pottsCPDirEdgeMsgAvg d G (rsStates hq n L) β = 0 := by
  rw [rsStates, dite_eq_left hL]
  simp [pottsCPDirEdgeMsgAvg, oneClass, uniform]

lemma rsStates_edge (d : ℕ) (hq : 2 ≤ q) (G : SimpleGraph (Fin n)) (β : ℝ) (hL : 1 ≤ L) :
    pottsCPEdgeApproxErr d G (rsStates hq n L) β = edgeTV d hq β G := by
  have : NeZero q := ⟨by omega⟩
  let : Unique (Fin (oneClass hq n hL).numStates) := inferInstanceAs (Unique (Fin 1))
  rw [rsStates, dite_eq_left hL]
  unfold pottsCPEdgeApproxErr
  dsimp only
  rw [Fintype.sum_unique]
  simp only [PottsBetheStateDecomp.stateMass, class_all, sum_gibbsProb, one_mul]
  have hc (u v : Fin n) :
      condMarginal2 (gibbsProb (pottsKernel d q) G β) univ u v =
        fun x => marginal2 (gibbsProb (pottsKernel d q) G β) u v x.1 x.2 := by
    ext x
    rw [condMarginal2, sum_gibbsProb, ite_eq_right one_ne_zero, div_one]
    rfl
  simp only [hc]
  rfl

end PottsEntropy

open PottsEntropy

/-- Bethe-state decomposition and cavity free-energy formula used in Appendix A.3.
For every diverging budget, the witnessing decomposition has literal conditional
one-site messages after edge deletion. The exceptional mass, edge error and mean
message deviation have limit zero, in the same admissible filter as the free energy. -/
theorem potts_bethe_state_formula (hd : 3 ≤ d) (hq : 2 ≤ q) (hb : 0 < β) (hb1 : β < 1)
    (hrs : IsReplicaSymmetric (pottsKernel d q) d β)
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    ∃ D : ∀ n, SimpleGraph (Fin n) → PottsBetheStateDecomp q n (L n),
      (∀ n (G : SimpleGraph (Fin n)) (u v : Fin n) (a : Fin q) (h : Fin (D n G).numStates),
        ((D n G).cavityMsg h u v).1 a =
          condMarginal1 (gibbsProb (pottsKernel d q) (G.deleteEdges {s(u, v)}) β)
            ((D n G).stateEvent h.succ) u a) ∧
      Tendsto (fun n => ∫ G, pottsCPExceptionalMass d G (D n G) β ∂rrgMeasure d n)
        (admissibleFilter d) (𝓝 0) ∧
      Tendsto (fun n => ∫ G, pottsCPEdgeApproxErr d G (D n G) β ∂rrgMeasure d n)
        (admissibleFilter d) (𝓝 0) ∧
      Tendsto (fun n => ∫ G, pottsCPDirEdgeMsgAvg d G (D n G) β ∂rrgMeasure d n)
        (admissibleFilter d) (𝓝 0) ∧
      Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
          ∫ G, Real.log (pottsPartitionFn G q (β : ℂ)).re ∂rrgMeasure d n)
        (admissibleFilter d)
        (𝓝 (Filter.liminf (fun ω : ℝ =>
          Filter.liminf (fun n : ℕ =>
            ∫ G, pottsCPBetheFunctional d G (D n G) β ω ∂rrgMeasure d n)
            (admissibleFilter d)) atTop)) := by
  let D := fun (n : ℕ) (_ : SimpleGraph (Fin n)) => rsStates hq n (L n)
  have hl : ∀ᶠ n in admissibleFilter d, 1 ≤ L n :=
    (hL.eventually (eventually_ge_atTop 1)).filter_mono inf_le_left
  have he : Tendsto (fun n => ∫ G, pottsCPExceptionalMass d G (D n G) β ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl] with n hn
    simp [D, rsStates_ex d hq _ β hn]
  have hm : Tendsto (fun n => ∫ G, pottsCPDirEdgeMsgAvg d G (D n G) β ∂rrgMeasure d n)
      (admissibleFilter d) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl] with n hn
    simp [D, rsStates_msg_avg d hq _ β hn]
  refine ⟨D, fun _ G => rsStates_msg d hq G β, he, ?_, hm, ?_⟩
  · refine (edgeTV_limit (by omega) hq hb hb1 hrs).congr' ?_
    filter_upwards [hl] with n hn
    simp only [D, rsStates_edge d hq _ β hn]
  · rw [pottsCPBetheFunctional_liminf_eq_phi hd hq hb hb1 D he hm]
    exact freeEnergy_limit hd hq hb hb1 hrs

end Papers.arxiv_2610_40510
