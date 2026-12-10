import VIIIEuclideanChart
import VIIINeighborhood
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

/-! The ordered affine simplex is an embedded neighborhood of its barycentre;
its induced map on local singular homology is an isomorphism. -/
noncomputable section
open CategoryTheory Topology Function Set Convexity
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.LocalOrientation
open ChartLocalization

def center (d : ℕ) : Simplex d := StdSimplex.barycenter

def coordinate (d : ℕ) : C(Simplex d,Fin d→ℝ) :=
  ⟨simplexCoordinates,continuous_pi fun _ => (StdSimplex.continuous_weights_apply ℝ _).sub continuous_const⟩

@[simp] theorem coordinate_center (d : ℕ) : coordinate d (center d)=0 := by
  ext i
  simp [coordinate,center,simplexCoordinates,StdSimplex.weights_barycenter_apply,one_div]

theorem coordinate_embedding (d : ℕ) : IsEmbedding (coordinate d) := by
  apply ((coordinate d).continuous.isClosedEmbedding _).isEmbedding
  intro a b h
  have eqn (i : Fin d) : a.weights i.succ = b.weights i.succ :=
    sub_left_inj.mp (congrFun h i)
  apply StdSimplex.weights_inj.mp
  ext i
  refine Fin.cases ?_ eqn i
  have ha := a.total_of_fintype
  have hb := b.total_of_fintype
  rw [Fin.sum_univ_succ] at ha hb
  simp only [eqn] at ha
  exact add_right_cancel (ha.trans hb.symm)

private def weights {d : ℕ} (v : Fin d→ℝ) : Fin (d+1)→ℝ :=
  Fin.cons (1-∑ i, (v i+1/((d:ℝ)+1))) (fun i=>v i+1/((d:ℝ)+1))

private theorem weight_cont {d : ℕ} (i : Fin (d+1)) :
    Continuous (fun v : Fin d→ℝ => weights v i) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change Continuous (fun v : Fin d→ℝ => 1-∑ i, (v i+1/((d:ℝ)+1)))
    fun_prop
  · change Continuous (fun v : Fin d→ℝ => v j+1/((d:ℝ)+1))
    fun_prop

private def ofWeights {d : ℕ} (v : Fin d→ℝ) (h : ∀ i,0 < weights v i) : Simplex d where
  weights := Finsupp.equivFunOnFinite.symm (weights v)
  nonneg i := (h i).le
  total := by
    rw [Finsupp.equivFunOnFinite_symm_sum,Fin.sum_univ_succ]
    change 1 - (∑ i, (v i+1/((d:ℝ)+1))) + (∑ i, (v i+1/((d:ℝ)+1))) = 1
    abel

theorem coordinate_interior (d : ℕ) : (0 : Fin d→ℝ) ∈ interior (range (coordinate d)) := by
  let W : Set (Fin d→ℝ) := {v | ∀ i, 0 < weights v i}
  have openW : IsOpen W := by
    change IsOpen {v | ∀ i, 0 < weights v i}
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (weight_cont i)
  have zeroW : (0 : Fin d→ℝ) ∈ W := by
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · change 0 < 1 - ∑ i : Fin d, ((0:Fin d→ℝ) i+1/((d:ℝ)+1))
      simp only [Pi.zero_apply,zero_add,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have pos : 0 < (d:ℝ)+1 := by positivity
      field_simp
      linarith
    · change 0 < (0:ℝ)+1/((d:ℝ)+1)
      positivity
  apply (interior_maximal (t:=W) (s:=range (coordinate d)) ?_ openW) zeroW
  intro v hv
  refine ⟨ofWeights v hv,?_⟩
  ext i
  change (v i + 1/((d:ℝ)+1))-1/((d:ℝ)+1) = v i
  abel

theorem simplex_local_iso (d n : ℕ) :
    IsIso (TopPair.singularHomologyMap (punctureMap (coordinate d) (coordinate_embedding d).injective
      (center d)) R n) :=
  punctureMap_iso_of_interior _ (coordinate_embedding d) _ (by simpa using coordinate_interior d) _

end EmbeddedSurfaces.Geometry.LocalOrientation
#print axioms EmbeddedSurfaces.Geometry.LocalOrientation.simplex_local_iso
#print axioms EmbeddedSurfaces.Geometry.LocalOrientation.coordinate_embedding
#print axioms EmbeddedSurfaces.Geometry.LocalOrientation.coordinate_interior
