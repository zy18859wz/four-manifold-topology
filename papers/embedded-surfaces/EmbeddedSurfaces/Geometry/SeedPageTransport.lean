import EmbeddedSurfaces.Geometry.SeedPageWords
import EmbeddedSurfaces.Geometry.SeedPageProjection
import EmbeddedSurfaces.Geometry.SeedSurfaceFactor
import EmbeddedSurfaces.Geometry.SeedLongitudeSubgroups

/-! Compare two horizontal surface maps using the actual vertical basepoint
path. All fundamental groups use traversal order. The endpoint membership
lemmas are specialized to the constructed pages in the application. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.PageTransport
open Rim RimIncidence ProductMarking
variable {g : ℕ}
variable (e : body g ≃ₜ Page g × unitInterval)

def boundaryPage (t : unitInterval) (h : ∀ x : Page g, (e.symm (x,t)).val ∈ surface g) :
    C(Page g,surface g) :=
  ⟨fun x => ⟨(e.symm (x,t)).val,h x⟩,((continuous_subtype_val (p:=fun x : Space => x ∈ body g)).comp (PageWords.slice e t).continuous).subtype_mk _⟩

theorem page_embedding (t : unitInterval) (h : ∀ x : Page g, (e.symm (x,t)).val ∈ surface g) :
    IsEmbedding (boundaryPage e t h) := by
  apply IsEmbedding.of_comp (boundaryPage e t h).continuous BoundaryDual.inclusion.continuous
  exact e.symm.isEmbedding.comp (isEmbedding_prodMkLeft t)

variable (top : ∀ x : Page g, (e.symm (x,1)).val ∈ surface g)
    (bottom : ∀ x : Page g, (e.symm (x,0)).val ∈ surface g)
    (x : Page g) (edge : ∀ t, (e.symm (x,t)).val ∈ surface g)

/-- The vertical interval from the upper point down to the lower one,
lifted into the boundary surface itself. -/
def down : Path ((boundaryPage e 1 top) x) ((boundaryPage e 0 bottom) x) := Path.symm {
  toFun := fun t => ⟨(e.symm (x,t)).val,edge t⟩
  continuous_toFun := (continuous_subtype_val.comp (e.symm.continuous.comp
    (continuous_const.prodMk continuous_id))).subtype_mk _
  source' := rfl
  target' := rfl }

private theorem down_map : (Path.Homotopic.Quotient.mk (down e top bottom x edge)).map BoundaryDual.inclusion =
    (Path.Homotopic.Quotient.mk ((PageWords.vertical e).evalAt x)).symm := rfl

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (arcs : Fin g → LongArc) (s : ∀ i, Cutoff (arcs i)) (T : ∀ i, FramedTube (s i))
    (q : DiskAccess.outside p L (SectionTracks.widths arcs s)) (a : Arrow q.val ((boundaryPage e 1 top) x))

def upperHom : Loops (Page g) x →* Loops (surface g) q.val := mapBasedLoops (boundaryPage e 1 top) a
def lowerHom : Loops (Page g) x →* Loops (surface g) q.val := mapBasedLoops (boundaryPage e 0 bottom) ((a ▷ Path.Homotopic.Quotient.mk (down e top bottom x edge)))

private theorem follow_map {A : Type*} [TopologicalSpace A] (f : C(A,surface g))
    {a₀ : A} {q₀ : surface g} (a₁ : Arrow q₀ (f a₀)) (w : Loops A a₀) :
    onLoops BoundaryDual.inclusion q₀ (mapBasedLoops f a₁ w) =
      mapBasedLoops (BoundaryDual.inclusion.comp f) (a₁.map BoundaryDual.inclusion) w := by
  rw [←Based.based_refl,Based.compose]; simp

theorem both_images (w : Loops (Page g) x) :
    let ρ := DiskPush.based p L arcs s T q
    let W := FreeGroup.lift fun i => DiskWhiskers.knotMap p L arcs s i 1 (s i).d ((T i).constantLongitude 1)
    ρ (upperHom e top x p L arcs s q a w) = W ((PageWords.basis e x (DiskItinerary.toCut p L (SectionTracks.widths arcs s) (fun i => (s i).hd) q) (a.map BoundaryDual.inclusion)) w) ∧
      ρ (lowerHom e top bottom x edge p L arcs s q a w) = W ((PageWords.basis e x (DiskItinerary.toCut p L (SectionTracks.widths arcs s) (fun i => (s i).hd) q) (a.map BoundaryDual.inclusion)) w) := by
  dsimp only
  have h := PageWords.both_pages e x (DiskItinerary.toCut p L (SectionTracks.widths arcs s) (fun i => (s i).hd) q) (a.map BoundaryDual.inclusion) w
  rw [SurfaceFactor.factor]
  simp only [MonoidHom.comp_apply,upperHom,lowerHom]
  have h₁ := follow_map (boundaryPage e 1 top) (a₀:=x) a w
  let d := Path.Homotopic.Quotient.mk (down e top bottom x edge)
  have h₂ := follow_map (boundaryPage e 0 bottom) (a₀:=x) (a ▷ d) w
  have eqd : (a ▷ d).map BoundaryDual.inclusion = a.map BoundaryDual.inclusion ▷
      (Path.Homotopic.Quotient.mk ((PageWords.vertical e).evalAt x)).symm :=
    map_trans BoundaryDual.inclusion a d
  rw [eqd] at h₂
  let D := DiskDual.diskWord (DiskItinerary.toCut p L (SectionTracks.widths arcs s) (fun i => (s i).hd) q)
  let W := FreeGroup.lift (fun i => DiskWhiskers.knotMap p L arcs s i 1 (s i).d ((T i).constantLongitude 1))
  exact ⟨congrArg W ((congrArg D h₁).trans h.1),congrArg W ((congrArg D h₂).trans h.2)⟩

end EmbeddedSurfaces.Geometry.Seed.PageTransport
