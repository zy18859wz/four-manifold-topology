import SurfaceConcordance.SevenInterior
import SurfaceConcordance.ImageAppend
import SurfaceConcordance.JetNormal

/-! Changing the spatial target by a diffeomorphism preserves generic
image tracks with their clock functions and all crossed circles.
Specialize to the smooth interior of a boundaryless manifold. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Set Topology Geometric SmoothInterior Manifold
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 570000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {E F H K P X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P]
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace H P] [ChartedSpace K X] [ChartedSpace K Y]
    {J : ModelWithCorners ℝ E H} {L : ModelWithCorners ℝ F K}

/-- The two derivatives are postcomposed with the same linear
isomorphism because the branches have the same value. -/
theorem change_target_normal {a b : P → X} {z : P} (d : Diffeomorph L L X Y ∞)
    (eq : a z = b z) (ha : ContMDiff J L ∞ a) (hb : ContMDiff J L ∞ b)
    (reg : NormalSurjective J L a b z) :
    NormalSurjective J L (d ∘ a) (d ∘ b) z := by
  have onto := Jet.surjective_section (d.contMDiff (a z))
    (d.symm.contMDiff (d (a z))) (d.symm_apply_apply _)
    (Filter.Eventually.of_forall (fun y => d.apply_symm_apply y))
  intro w
  obtain ⟨r,hr⟩ := onto w
  obtain ⟨v,hv⟩ := reg r
  have da := mfderiv_comp_apply z (d.mdifferentiable (by simp) (a z))
    (ha.mdifferentiable (by simp) z) v
  have db := mfderiv_comp_apply_of_eq z (d.mdifferentiable (by simp) (a z))
    (hb.mdifferentiable (by simp) z) eq.symm v
  have e : (show F from mfderiv L L d (a z)
      (mfderiv J L a z v - (show TangentSpace L (a z) from mfderiv J L b z v))) = w :=
    (congrArg (fun t : F => (show F from mfderiv L L d (a z) t)) hv).trans hr
  erw [map_sub,← da,← db] at e
  exact ⟨v,e⟩
end

variable {S W X Y : Type*} [TopologicalSpace S] [TopologicalSpace W]
    [TopologicalSpace X] [TopologicalSpace Y]

def changeMap (h : X ≃ₜ Y) : C(X,Y) := ⟨h,h.continuous⟩

section
variable {f g : C(S,X)} (i : C(X,Y)) (hi : Function.Injective i) (A : Track f g)

/-- The homeomorphism on ordered doubles keeps the actual pair in the source. -/
def change_target_pairs : Sphere.Inclusion A.map (A.intoAmbient i).map where
  pair := orderedIntoAmbient i hi A
  embedding := (orderedIntoAmbient i hi A).isEmbedding
  clopen := by rw [(orderedIntoAmbient i hi A).surjective.range_eq]; exact isClopen_univ
  swap _ := rfl

include hi in
theorem change_target_count [T2Space S] :
    totalCrossings (A.intoAmbient i) = totalCrossings A :=
  (ENat.card_congr ((change_target_pairs i hi A).allEquiv
    (orderedIntoAmbient i hi A).surjective)).symm

include hi in
theorem change_target_injective (emb : Function.Injective A.map) :
    Function.Injective (A.intoAmbient i).map :=
  fun x y e => emb ((intoAmbient_eq_iff i hi A x y).mp e)
end

section
variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) Y]
    (d : Diffeomorph (𝓡 4) (𝓡 4) X Y ∞)

theorem change_target_generic {f g : C(S,X)} (A : Track f g) (reg : Generic A) :
    Generic (A.intoAmbient (changeMap d.toHomeomorph)) := by
  let e := d.prodCongr (Diffeomorph.refl (𝓡∂ 1) I ∞)
  refine ⟨e.contMDiff.comp reg.1,?_⟩
  intro z
  have h : A.map z.val.1 = A.map z.val.2 := e.injective z.property.2
  exact change_target_normal e (a:=A.map ∘ Prod.fst) (b:=A.map ∘ Prod.snd) (z:=z.val)
    h (reg.1.comp contMDiff_fst) (reg.1.comp contMDiff_snd) (reg.2 ⟨z.val,z.property.1,h⟩)

variable [T2Space S]
theorem change_target_subset (f g : C(S,X)) :
    imageCounts f g ⊆ imageCounts ((changeMap d.toHomeomorph).comp f)
      ((changeMap d.toHomeomorph).comp g) := by
  rintro n ⟨φ,A,ha,hn⟩
  exact ⟨φ,A.intoAmbient (changeMap d.toHomeomorph),change_target_generic d A ha,
    (change_target_count (changeMap d.toHomeomorph) d.injective A).trans hn⟩

theorem change_target_counts (f g : C(S,X)) :
    imageCounts ((changeMap d.toHomeomorph).comp f) ((changeMap d.toHomeomorph).comp g) =
      imageCounts f g := by
  apply Set.Subset.antisymm _ (change_target_subset d f g)
  have cancel (a : C(S,X)) : (changeMap d.symm.toHomeomorph).comp
      ((changeMap d.toHomeomorph).comp a) = a :=
    ContinuousMap.ext fun x => d.symm_apply_apply (a x)
  have rev := change_target_subset d.symm ((changeMap d.toHomeomorph).comp f)
    ((changeMap d.toHomeomorph).comp g)
  rwa [cancel,cancel] at rev
end

variable [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]

def placeMap (W : Type*) [TopologicalSpace W] [ChartedSpace (Euc 4) W]
    [IsManifold (𝓡 4) ∞ W] : C(W,space (𝓡 4) W) :=
  ⟨place,continuous_id.subtype_mk _⟩

section
variable [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    (f g : C(S,space (𝓡 4) W))

theorem whole_counts :
    letI := euclidean (𝓡 4) W
    imageCounts ((SmoothInterior.inclusion (𝓡 4) W).comp f) ((SmoothInterior.inclusion (𝓡 4) W).comp g) =
      imageCounts f g := by
  letI := euclidean (𝓡 4) W
  exact change_target_counts (fullInterior W).symm f g

theorem whole_minimum :
    cW ((SmoothInterior.inclusion (𝓡 4) W).comp f) ((SmoothInterior.inclusion (𝓡 4) W).comp g) =
      interiorMinimum (𝓡 4) f g :=
  congrArg sInf (whole_counts f g)

theorem whole_least (n : ℕ∞) :
    letI := euclidean (𝓡 4) W
    IsLeast (imageCounts ((SmoothInterior.inclusion (𝓡 4) W).comp f) ((SmoothInterior.inclusion (𝓡 4) W).comp g)) n ↔
      IsLeast (imageCounts f g) n := by
  letI := euclidean (𝓡 4) W
  rw [whole_counts f g]

theorem whole_minimum_place (u v : C(S,W)) :
    cW u v = interiorMinimum (𝓡 4) ((placeMap W).comp u) ((placeMap W).comp v) :=
  whole_minimum ((placeMap W).comp u) ((placeMap W).comp v)

theorem whole_least_place (u v : C(S,W)) (n : ℕ∞) :
    letI := euclidean (𝓡 4) W
    IsLeast (imageCounts u v) n ↔
      IsLeast (imageCounts ((placeMap W).comp u) ((placeMap W).comp v)) n :=
  whole_least ((placeMap W).comp u) ((placeMap W).comp v) n
end

end SurfaceConcordance.Sum.Glue.Six
