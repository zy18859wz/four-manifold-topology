import EmbeddedSurfaces.Geometry.SeedBoundaryCircles
import EmbeddedSurfaces.Geometry.SeedOddAccess
/-! All vertical annuli, their core circles, and the two based fibers are
realized at once on the actual polynomial smooth surface. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.VerticalAnnuli
open ProductMarking PageGaps PagePerimeter PerimeterArcs CircuitIndex BoundaryCircles

def boundary (g : ℕ) (hg : 0<g) : (Color g × Clock) ≃ₜ Side g :=
  (equivalence g hg).symm.trans (sideEquiv g).symm

def annuli (g : ℕ) (hg : 0<g) : C((Color g × Clock) × unitInterval,surface g) :=
  vertical.comp ((boundary g hg : C(_,_)).prodMap (.id _))

theorem embedded (g : ℕ) (hg : 0<g) : IsEmbedding (annuli g hg) := by
  refine ((annuli g hg).continuous.isClosedEmbedding ?_).isEmbedding
  intro x y e
  have H:=vertical_injective e
  exact Prod.ext ((boundary g hg).injective (congrArg Prod.fst H))
    (congrArg (fun z : Side g × unitInterval => z.2) H)

def cores (g : ℕ) (hg : 0<g) : C(Color g × Clock,surface g) :=
  (annuli g hg).comp ((ContinuousMap.id _).prodMk (.const _ OddAccess.half))

theorem cores_embedded (g : ℕ) (hg : 0<g) : IsEmbedding (cores g hg) :=
  (embedded g hg).comp (isEmbedding_prodMkLeft OddAccess.half)

theorem image_iff (g : ℕ) (hg : 0<g) (z : surface g) :
    z∈range (annuli g hg) ↔ (actual g (⟨z.val,z.property.le⟩:body g)).1 ∈ PageBoundary.perimeter g := by
  constructor
  · rintro ⟨⟨y,s⟩,rfl⟩
    let q := boundary g hg y
    change (actual g ((actual g).symm (q.val,s))).1 ∈ _
    rw [Homeomorph.apply_symm_apply]; exact (sideEquiv g q).property
  · let w := actual g (⟨z.val,z.property.le⟩:body g)
    intro h
    let q : PageBoundary.perimeter g := ⟨w.1,h⟩
    refine ⟨(equivalence g hg q,w.2),Subtype.ext ?_⟩
    change ((actual g).symm (((sideEquiv g).symm ((equivalence g hg).symm ((equivalence g hg) q))).val,w.2)).val = _
    rw [Homeomorph.symm_apply_apply]
    exact congrArg Subtype.val ((actual g).symm_apply_apply (⟨z.val,z.property.le⟩:body g))

theorem disk_gap (g : ℕ) (hg : 0<g) (i : ArcFibers.Index g) (t s : unitInterval) :
    (annuli g hg ((color g i,(phase g i t : Clock)),s)).val =
      ((actual g).symm ((arc g hg i t).val,s)).val := by
  rw [← equivalence_arc g hg i t]
  change ((actual g).symm (((sideEquiv g).symm ((equivalence g hg).symm ((equivalence g hg) _))).val,s)).val=_
  rw [Homeomorph.symm_apply_apply]; rfl

theorem first_fiber (g : ℕ) (hg : 0<g) (s : unitInterval) :
    (annuli g hg ((0,0),s)).val=((actual g).symm (PageBoundary.south g,s)).val := by
  have e := disk_gap g hg 0 0 s
  have ne : ¬(g%2=1 ∧ 0+1=2*g) := by omega
  have c : color g 0=0 := by simp [color,ne]
  have k : rank g 0=0 := by simp [rank,special,ne,hg.ne',PageOrder.first]
  have x : phase g 0 0=0 := by simp [phase,k]
  rw [c,x] at e
  have f : (arc g hg 0 0).val=PageBoundary.south g := by
    apply congrArg (Quotient.mk _); apply Subtype.ext
    change (rim (Edge.slide (lo g 0) (hi g 0) 0)).val=(0,-1)
    simpa [Edge.slide,lo] using rim_south
  simpa only [f,AddCircle.coe_zero] using e

def second (r : ℕ) : Color (2*r+1) := ⟨1,by omega⟩

theorem second_fiber (r : ℕ) (s : unitInterval) :
    (annuli (2*r+1) (by omega) ((second r,((1/2:ℝ):Clock)),s)).val =
      ((actual (2*r+1)).symm ((OddAccess.q₂ r).val,s)).val := by
  let i : ArcFibers.Index (2*r+1) := ⟨4*r+1,by omega⟩
  have sp : (2*r+1)%2=1 ∧ i.val+1=2*(2*r+1) := by dsimp [i]; omega
  have C : color (2*r+1) i=second r := by simp [color,sp,second]
  have P : phase (2*r+1) i OddAccess.half=1/2 := by
    simp [phase,rank,special,sp,C,length,second,OddAccess.half]
  have eqn := disk_gap (2*r+1) (by omega) i OddAccess.half s
  rw [C,P] at eqn
  rw [show arc (2*r+1) (by omega) i OddAccess.half=sideEquiv (2*r+1) (OddAccess.q₂ r) from
    PerimeterComponents.exceptional r OddAccess.half] at eqn
  exact eqn

end EmbeddedSurfaces.Geometry.Seed.VerticalAnnuli
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalAnnuli.embedded
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalAnnuli.cores_embedded
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalAnnuli.image_iff
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalAnnuli.first_fiber
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalAnnuli.second_fiber
