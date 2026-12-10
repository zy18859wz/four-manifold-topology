import EmbeddedSurfaces.Geometry.SeedFirstOddCut
import EmbeddedSurfaces.Geometry.SeedEvenFirstCircuit

/-! Nonseparation of the based odd product-disk circle on the actual
polynomial surface. A page cut along the projected disk arc is connected,
and one uncut vertical fiber joins its two copies. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
namespace EmbeddedSurfaces.Geometry.Seed.FirstOddCut
open ProductMarking PageBoundary HeightBall FirstChords PolygonTransport
attribute [local irreducible] ProductMarking.actual Seed.surface Seed.level

private def side (g : ℕ) (t : unitInterval) (ht : t=0 ∨ t=1) : C(Page g,wall g) :=
  ⟨fun q => ⟨(q,t), Or.inl ht⟩,(continuous_id.prodMk continuous_const).subtype_mk _⟩
private def fiber {g : ℕ} (q : Page g) (h : q ∈ perimeter g) : C(unitInterval,wall g) :=
  ⟨fun t => ⟨(q,t),Or.inr h⟩,(continuous_const.prodMk continuous_id).subtype_mk _⟩

/-- The part of the wall above a path-connected page subset is connected
when that subset contains at least one unpaired perimeter point. -/
theorem wall_connected {g : ℕ} {A : Set (Page g)} (hA : IsPathConnected A)
    (q : Page g) (hq : q ∈ A) (hp : q ∈ perimeter g) :
    IsPathConnected {w : wall g | w.val.1 ∈ A} := by
  let C : Set (wall g) := {w | w.val.1∈A}
  have horiz (t : unitInterval) (ht : t=0 ∨ t=1) (y : Page g) (hy : y∈A) :
      JoinedIn C (side g t ht q) (side g t ht y) :=
    ((hA.joinedIn q hq y hy).map (side g t ht).continuous.continuousOn).mono
      (by rintro _ ⟨p,hp,rfl⟩; exact hp)
  have vert (y : Page g) (hy : y∈A) (hp : y∈perimeter g) (t v : unitInterval) :
      JoinedIn C (fiber y hp t) (fiber y hp v) :=
    ⟨((EvenFirstCircuit.along t).symm.trans (EvenFirstCircuit.along v)).map (fiber y hp).continuous, fun _ => hy⟩
  refine ⟨side g 1 (Or.inr rfl) q,hq,?_⟩
  rintro ⟨⟨y,t⟩,ht⟩ hy
  change y∈A at hy
  change (t=0 ∨ t=1) ∨ y∈perimeter g at ht
  rcases ht with (h0|h1)|hh
  · subst t; exact (vert q hq hp 1 0).trans (horiz 0 (Or.inl rfl) y hy)
  · subst t; exact horiz 1 (Or.inr rfl) y hy
  · exact (horiz 1 (Or.inr rfl) y hy).trans (vert y hy hh 1 t)

variable (r : ℕ)
local notation "g" => (2*r+1)
theorem on_surface (y : surface g) :
    y ∈ range (OddDiskTurn.boundary r) ↔ (surfaceEquiv g y).val.1 ∈ range (OddAccess.beta r) := by
  rw [(OddDiskTurn.exact_boundary r).2, OddProductDisk.circle_range]
  let w : body g := ⟨y.val,(show level g y.val=0 by simpa only [Seed.surface,Set.mem_setOf_eq] using y.property).le⟩
  change (∃ u v : unitInterval,((actual g).symm (OddAccess.beta r u,v)).val=y.val) ↔
    (actual g w).1 ∈ range (OddAccess.beta r)
  constructor
  · rintro ⟨u,v,h⟩
    have he : (actual g).symm (OddAccess.beta r u,v)=w := Subtype.ext h
    exact ⟨u,congrArg Prod.fst ((actual g).apply_symm_apply _ |>.symm.trans (congrArg (actual g) he))⟩
  · rintro ⟨u,hu⟩
    have he : (OddAccess.beta r u,(actual g w).2)=actual g w := Prod.ext hu rfl
    exact ⟨u,(actual g w).2,congrArg Subtype.val ((congrArg (actual g).symm he).trans ((actual g).symm_apply_apply w))⟩

theorem surface_connected : IsPathConnected (range (OddDiskTurn.boundary r))ᶜ := by
  let q := quotient g (southAt half)
  have hq : q∈(range (OddAccess.beta r))ᶜ := by
    intro h
    have bad := (on_line r (southAt half)).mp h
    change (1/2:ℝ)-((-1+1)/2)*(OddAccess.tip r).val.1=0 at bad
    norm_num at bad
  have hp : q ∈ perimeter g := by
    have h:=(wall_iff (q,half)).mpr (south_boundary half half)
    exact h.resolve_left (by rintro (e|e) <;> norm_num [half,Subtype.ext_iff] at e)
  have hwall:=wall_connected (page_connected r) q hq hp
  have result:=hwall.image (surfaceEquiv g).symm.continuous
  convert result using 1
  ext y
  rw [mem_compl_iff,on_surface]
  constructor
  · intro hy
    exact ⟨surfaceEquiv g y,hy,(surfaceEquiv g).symm_apply_apply _⟩
  · rintro ⟨x,hx,rfl⟩
    rwa [Homeomorph.apply_symm_apply]
end EmbeddedSurfaces.Geometry.Seed.FirstOddCut
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstOddCut.wall_connected
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstOddCut.on_surface
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstOddCut.surface_connected
