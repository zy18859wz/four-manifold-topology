import EmbeddedSurfaces.Geometry.SeedOddAccess
import EmbeddedSurfaces.Geometry.SeedHorizontal

/-! The product disk of the marked arc β₂ in the odd handlebody. Its
boundary is parametrized by the ordinary complex unit circle and traversed
by the four based sides on the physical surface. -/
noncomputable section
open Set Function Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace EmbeddedSurfaces.Geometry.Seed.OddProductDisk
open ProductMarking PageBoundary
attribute [local irreducible] ProductMarking.actual Seed.level Seed.surface
variable (r : ℕ)
local notation "g" => (2*r+1)

def rectangle : C(unitInterval × unitInterval,body g) :=
  (⟨(actual g).symm,(actual g).symm.continuous⟩ : C(_,body g)).comp
    ⟨fun z => (OddAccess.beta r z.1,z.2), ((OddAccess.beta r).continuous.comp continuous_fst).prodMk continuous_snd⟩

private theorem rectangle_injective : Injective (rectangle r) := by
  intro x y h
  have e := (actual g).symm.injective h
  change (OddAccess.beta r x.1,x.2)=(OddAccess.beta r y.1,y.2) at e
  exact Prod.ext (OddAccess.injective _ (congrArg Prod.fst e)) (congrArg (fun z : Page g × unitInterval => z.2) e)

theorem rectangle_meets (u v : unitInterval) :
    (rectangle r (u,v)).val ∈ surface g ↔ (u=0 ∨ u=1) ∨ (v=0 ∨ v=1) := by
  change ((actual g).symm (OddAccess.beta r u,v)).val ∈ surface g ↔ _
  rw [← wall_iff]
  constructor
  · rintro (hv|hu)
    · exact Or.inr hv
    · apply Or.inl; by_contra! h
      exact OddAccess.interior_avoids r u
        ⟨lt_of_le_of_ne u.property.1 (fun e => h.1 (Subtype.ext e.symm)),
         lt_of_le_of_ne u.property.2 (fun e => h.2 (Subtype.ext e))⟩ hu
  · rintro ((rfl|rfl)|hv)
    · apply (wall_iff _).mpr; rw [Path.source]; exact south_mem _ _
    · apply (wall_iff _).mpr; rw [Path.target]; exact (OddAccess.q₂ r).property v
    · exact Or.inl hv

/-- The disk as an embedding of the closed Euclidean two-disk. -/
def disk : C(closedDisk,body g) := (rectangle r).comp ⟨diskParameter,diskParameter.continuous⟩

theorem disk_embedded : IsClosedEmbedding (disk r) :=
  (disk r).continuous.isClosedEmbedding ((rectangle_injective r).comp diskParameter.injective)

private theorem parameter_boundary (w : closedDisk) :
    ((diskParameter w).1=0 ∨ (diskParameter w).1=1) ∨
    ((diskParameter w).2=0 ∨ (diskParameter w).2=1) ↔ w.val ∈ boundaryCircle := by
  let i : Fin 1 := 0
  rw [← VerticalDisk.meets_surface_iff i,← port_iff i false,← actual_disk i false w,Homeomorph.symm_apply_apply]

theorem disk_meets (w : closedDisk) :
    (disk r w).val ∈ surface g ↔ w.val ∈ boundaryCircle :=
  (rectangle_meets r _ _).trans (parameter_boundary w)

private theorem radius_sq (z : ℂ) : z.re^2+z.im^2=‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]; ring

private def onRim (z : Circle) : closedDisk :=
  ⟨((z:ℂ).re,(z:ℂ).im),by
    change (z:ℂ).re^2+(z:ℂ).im^2≤1
    rw [radius_sq,Circle.norm_coe]; norm_num⟩

private theorem onRim_mem (z : Circle) : (onRim z).val ∈ boundaryCircle := by
  change (z:ℂ).re^2+(z:ℂ).im^2=1
  rw [radius_sq,Circle.norm_coe]; norm_num

private theorem onRim_covers (w : closedDisk) (h : w.val∈boundaryCircle) : ∃ z, onRim z=w := by
  let z : ℂ := ⟨w.val.1,w.val.2⟩
  have e : ‖z‖^2=1 := (radius_sq z).symm.trans h
  refine ⟨⟨z,mem_sphere_zero_iff_norm.mpr (by nlinarith only [e,norm_nonneg z])⟩,Subtype.ext rfl⟩

def circle : C(Circle,surface g) where
  toFun z := ⟨(disk r (onRim z)).val,(disk_meets r _).mpr (onRim_mem z)⟩
  continuous_toFun := by
    have cont : Continuous onRim := Continuous.subtype_mk
      ((Complex.continuous_re.comp continuous_subtype_val).prodMk (Complex.continuous_im.comp continuous_subtype_val)) _
    exact (continuous_subtype_val.comp ((disk r).continuous.comp cont)).subtype_mk _

theorem circle_embedded : IsClosedEmbedding (circle r) := by
  apply (circle r).continuous.isClosedEmbedding
  intro z w e
  have h : onRim z=onRim w := (disk_embedded r).injective (Subtype.ext (congrArg (fun p : surface g => p.val) e))
  exact Subtype.ext (Complex.ext (congrArg (fun x : closedDisk => x.val.1) h) (congrArg (fun x : closedDisk => x.val.2) h))

theorem circle_range (y : surface g) : y ∈ range (circle r) ↔
    ∃ u v : unitInterval, (rectangle r (u,v)).val=y.val := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,_,rfl⟩
  · rintro ⟨u,v,e⟩
    let w := diskParameter.symm (u,v)
    have he : (disk r w).val=y.val := by
      change (rectangle r (diskParameter (diskParameter.symm (u,v)))).val=y.val
      rwa [Homeomorph.apply_symm_apply]
    obtain ⟨z,hz⟩ := onRim_covers w ((disk_meets r w).mp (he ▸ y.property))
    refine ⟨z,Subtype.ext ?_⟩
    change (disk r (onRim z)).val=y.val
    rwa [hz]

/-- Upper β₂, down at its tip, lower β₂ in reverse, up at the south basepoint. -/
def circuit : Path (Horizontal.upper g (south g)) (Horizontal.upper g (south g)) :=
  (OddAccess.lambda₂ r).trans (Horizontal.lambda g).symm

/-- The image of the four oriented sides is exactly the embedded circle. -/
theorem circuit_range : range (circuit r)=range (circle r) := by
  ext y
  rw [circle_range]
  simp only [circuit,OddAccess.lambda₂,Path.trans_range,Path.symm_range,Set.mem_union]
  constructor
  · rintro ((⟨v,rfl⟩|(⟨v,rfl⟩|⟨v,rfl⟩))|⟨v,rfl⟩)
    · exact ⟨v,1,rfl⟩
    · refine ⟨1,unitInterval.symm v,?_⟩
      change ((actual g).symm (OddAccess.beta r 1,_)).val=_
      rw [Path.target]; rfl
    · exact ⟨v,0,rfl⟩
    · refine ⟨0,unitInterval.symm v,?_⟩
      change ((actual g).symm (OddAccess.beta r 0,_)).val=_
      rw [Path.source]; rfl
  · rintro ⟨u,v,e⟩
    rcases (rectangle_meets r u v).mp (e ▸ y.property) with (rfl|rfl)|(rfl|rfl)
    · right; refine ⟨unitInterval.symm v,Subtype.ext ?_⟩
      change ((actual g).symm (south g,unitInterval.symm (unitInterval.symm v))).val=y.val
      change ((actual g).symm (OddAccess.beta r 0,v)).val=y.val at e
      rwa [unitInterval.symm_symm,← (OddAccess.beta r).source]
    · left; right; left; refine ⟨unitInterval.symm v,Subtype.ext ?_⟩
      change ((actual g).symm ((OddAccess.q₂ r).val,unitInterval.symm (unitInterval.symm v))).val=y.val
      change ((actual g).symm (OddAccess.beta r 1,v)).val=y.val at e
      rwa [unitInterval.symm_symm,← (OddAccess.beta r).target]
    · exact Or.inl (Or.inr (Or.inr ⟨u,Subtype.ext e⟩))
    · exact Or.inl (Or.inl ⟨u,Subtype.ext e⟩)

end EmbeddedSurfaces.Geometry.Seed.OddProductDisk
#print axioms EmbeddedSurfaces.Geometry.Seed.OddProductDisk.disk_embedded
#print axioms EmbeddedSurfaces.Geometry.Seed.OddProductDisk.disk_meets
#print axioms EmbeddedSurfaces.Geometry.Seed.OddProductDisk.circle_embedded
#print axioms EmbeddedSurfaces.Geometry.Seed.OddProductDisk.circle_range
#print axioms EmbeddedSurfaces.Geometry.Seed.OddProductDisk.circuit_range
