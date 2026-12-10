import EmbeddedSurfaces.Geometry.RimOrientedCapLongitude

/-! Literal core, torus projection, and signed generators in the complement
of a classical knot in the standard three-sphere. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.OrientedCap
open RimIncidence FramedTube DisjointMeridian
variable {k : LongArc} {s : Cutoff k} {T : FramedTube s} (b : Box T)
variable (K : ClassicalKnot) (p : StandardSphere 1) (L : Euclid 1 ≃L[ℝ] ℝ) (J : Euclid 3 ≃L[ℝ] Slice)
variable (presented : range k.arc=range (puncturedKnot K p L J))

def solid : C(Circle × Disk,StandardSphere 3) :=
  (ambient (K.val p) J : C(_, _)).comp ⟨_,continuous_assemble b⟩

theorem solid_embedding : IsEmbedding (solid b K p J) :=
  (ambient (K.val p) J).isEmbedding.comp (embedding b)

private theorem core_embedding : IsEmbedding (ambient (K.val p) J ∘ core b) := by
  apply (solid_embedding b K p J).comp
  exact (continuous_id.prodMk (continuous_const (y:=origin))).isClosedEmbedding (fun _ _ h => congrArg Prod.fst h) |>.isEmbedding

/-- The homeomorphism from the increasing long-arc core orientation to the
actual knot's parameter circle. Its orientation may depend on the input presentation. -/
def parameter : Circle ≃ₜ StandardSphere 1 :=
  (core_embedding b K p J).toHomeomorph.trans ((Homeomorph.setCongr
    (classical_range b K p L J presented)).trans K.property.isEmbedding.toHomeomorph.symm)

theorem core_parameter (z : Circle) :
    K.val (parameter b K p L J presented z)=solid b K p J (z,origin) := by
  let q := K.property.isEmbedding.toHomeomorph
  let y : range K.val := ⟨solid b K p J (z,origin),
    (classical_range b K p L J presented) ▸ ⟨z,rfl⟩⟩
  exact congrArg Subtype.val (q.apply_symm_apply y)

/-- With parametrized puncture data, increasing axial parameter on the lower
semicircle is precisely the supplied knot's inverse stereographic parameter. -/
theorem parameter_lower (agrees : ∀ t, k.arc t=puncturedKnot K p L J t)
    (z : Circle) (lower : (z:ℂ).im≤0) :
    parameter b K p L J presented z = (puncture p L).symm (axial b z) := by
  apply K.property.isEmbedding.injective
  rw [core_parameter]
  change ambient (K.val p) J (core b z)=_
  rw [core_lower b z lower,agrees]
  let d := puncture p L
  let a := puncture (K.val p) J
  change a.symm (a (K.val (d.symm (axial b z))))=_
  apply a.left_inv
  have h := d.map_target (show axial b z∈d.target by simp [d])
  simpa [d,a] using (fun e : K.val (d.symm (axial b z))=K.val p =>
    (show d.symm (axial b z)≠p by simpa [d] using h) (K.property.isEmbedding.injective e))

def coordinate : C(range (solid b K p J),Circle) :=
  ContinuousMap.fst.comp ((solid_embedding b K p J).toHomeomorph.symm : C(range (solid b K p J),Circle × Disk))

theorem coordinate_at (z : Circle) (w : Disk) :
    coordinate b K p J ⟨solid b K p J (z,w),mem_range_self _⟩=z := by
  change ((solid_embedding b K p J).toHomeomorph.symm ⟨_,_⟩).1=_
  rw [Topology.IsEmbedding.toHomeomorph_symm_apply]

def torus : C(Circle × Circle,OpenComplement K.val) :=
  (presentedComplement k K p L J presented : C(_,_)).comp (boundary T ⟨b.R,b.large.le⟩)

theorem torus_embedding : IsEmbedding (torus b K p L J presented) :=
  (presentedComplement k K p L J presented).isEmbedding.comp (embedded_boundary T b)

theorem torus_on_solid (z w : Circle) :
    (torus b K p L J presented (z,w)).val=solid b K p J (z,fiberDisk w) :=
  congrArg (ambient (K.val p) J) (attach T b z w)

def onSolid (z w : Circle) : range (solid b K p J) :=
  ⟨(torus b K p L J presented (z,w)).val,(torus_on_solid b K p L J presented z w).symm ▸ mem_range_self _⟩

/-- The physical torus projection is the identity on its first coordinate,
at every normal angle, and is constant on the normal meridian. -/
theorem degree_one (z w : Circle) :
    coordinate b K p J (onSolid b K p L J presented z w)=z := by
  have h : onSolid b K p L J presented z w=⟨solid b K p J (z,fiberDisk w),mem_range_self _⟩ :=
    Subtype.ext (torus_on_solid b K p L J presented z w)
  rw [h,coordinate_at]

local notation "E" => (presentedComplement k K p L J presented : C(OpenComplement k.arc,OpenComplement K.val))
local notation "r" => (⟨b.R,b.large.le⟩ : Width s)

/-- The theta and meridian generators of one actual boundary torus with
the same physical basepoint track into the classical knot complement. -/
theorem marked :
    let h := (track T r 1).map (E).continuous
    let lon := (torus b K p L J presented).comp ((ContinuousMap.id Circle).prodMk (.const _ (1:Circle)))
    let μ := (torus b K p L J presented).comp ((ContinuousMap.const Circle (1:Circle)).prodMk (.id Circle))
    atStart h (meridian lon 1) = onLoops E _ (T.framedLongitude 1) ∧
      atStart h (meridian μ 1) = onLoops E _ (meridian (endCircle s) 1) := by
  dsimp only
  constructor
  · have h := congrArg (onLoops E _) (boundary_longitude T r 1)
    rw [atStart_map] at h
    change atStart _ (meridian ((E).comp (parallel T r 1)) 1) = _
    simp only [meridian,onLoops_comp] at h ⊢
    exact h
  · have h := congrArg (onLoops E _) (boundary_meridian T r)
    rw [atStart_map] at h
    change atStart _ (meridian ((E).comp (fiber T r)) 1) = _
    simp only [meridian,onLoops_comp] at h ⊢
    exact h

/-- Reframing a presented long knot gives an embedded peripheral torus in
the actual sphere whose once-longitudinal section has zero specified linking
character. Both signs use the same right-hand normal coordinate. -/
theorem preferred (U : FramedTube s) (χ : Loops (OpenComplement K.val) (E (endCircle s 1)) →* Zc)
    (pos : χ (onLoops E _ (meridian (endCircle s) 1))=.ofAdd 1) :
    let N := U.normalizedTube (χ.comp (onLoops E (endCircle s 1)))
    ∃ b' : Box N,
      let t := torus b' K p L J presented
      let w : Width s := ⟨b'.R,b'.large.le⟩
      let h := (track N w 1).map (E).continuous
      let lon := t.comp ((ContinuousMap.id Circle).prodMk (.const _ (1:Circle)))
      let μ := t.comp ((ContinuousMap.const Circle (1:Circle)).prodMk (.id Circle))
      IsEmbedding t ∧ (∀ z u, coordinate b' K p J (onSolid b' K p L J presented z u)=z) ∧
        χ (atStart h (meridian lon 1))=1 ∧ χ (atStart h (meridian μ 1))=.ofAdd 1 := by
  intro N
  obtain ⟨b'⟩ := exists_box N
  refine ⟨b',torus_embedding b' K p L J presented,degree_one b' K p L J presented,?_,?_⟩
  · rw [(marked b' K p L J presented).1]
    exact U.normalized_longitude (χ.comp (onLoops E (endCircle s 1))) pos
  · rw [(marked b' K p L J presented).2]
    exact pos

end EmbeddedSurfaces.Geometry.Rim.OrientedCap
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.parameter_lower
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.degree_one
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.marked
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.preferred
