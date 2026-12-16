module

public import Brunnian.Satellite.Cut
public import Brunnian.Topological.Exterior
public import Brunnian.Links.Comparison

/-!
# A homeomorphism retaining all pattern coordinates

The homeomorphism is written from the unlink to the satellite, the
inverse of the convention for Φ in the paper. It carries the entire
axis tube to the companion exterior and agrees with the prescribed
identification at every point outside the open axis tube.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Satellite
open Function Set KnotUnits

variable {ι : Type} {M : Four} {K : Tubed M} {w : FreeGroup ι}
    {U D : LinkData ι} (S : Satellite K w U D) {g : V → V}

/-- The three properties needed for transport of peripheral data. -/
structure Matches (S : Satellite K w U D) (g : V → V) : Prop where
  top : TopIso g (sphere 4) (sphere 4)
  outside : EqOn g S.f (sphere 4 \ S.t '' int4 handle)
  companion : g '' (S.t '' handle) = K.ext.pts

theorem top_map (P : AxisInputs) (F : TopologicalInputs)
    (h : Nonempty (K.ext.π ≃* Zed)) :
    ∃ g, Matches S g := by
  obtain ⟨φ,hφ,hl,_⟩ := (S.seam_diff P).inverse_exists
  obtain ⟨a,ha,hb⟩ := K.topological_exterior F S.round h hφ
  obtain ⟨u,hu,hua,_⟩ := ha.inverse_exists
  obtain ⟨v,hv,hvt,_⟩ := S.solid.onto_image.inverse_exists
  let k := u ∘ v
  have hk : TopIso k (S.t '' handle) K.ext.pts := hu.comp hv.top
  have eq : EqOn k S.f (S.t '' handle ∩ (sphere 4 \ S.t '' int4 handle)) := by
    rw [S.overlap P]
    rintro _ ⟨z,hz,rfl⟩
    have hx := (S.seam_diff P).maps hz
    have he := (hb hx).trans (hl hz)
    exact (congrArg u ((hvt (seam_subset_handle hz)).trans he.symm)).trans (hua (edge_subset hx))
  have meet : k '' (S.t '' handle ∩ (sphere 4 \ S.t '' int4 handle)) =
      K.ext.pts ∩ K.tube '' cap := by
    rw [image_congr eq,S.overlap P,S.seam_image P,K.decomposition.2,P.shapes.capFace,K.boundary]
  have c := P.std.compact.image_of_continuousOn S.solid.smooth.continuousOn
  obtain ⟨d,hd⟩ := (axis_exterior P S.solid).symm
  have cd : IsCompact (sphere 4 \ S.t '' int4 handle) := by
    rw [← hd.image]
    exact P.shapes.capCompact.image_of_continuousOn hd.smooth.continuousOn
  obtain ⟨p,hp,pk,pf⟩ := hk.join S.identify.top c cd eq meet S.exterior_cover
    (K.decomposition.1.trans S.round)
  exact ⟨p,hp,pf,(image_congr pk).trans hk.image⟩

namespace Matches

variable {S} (h : Matches S g)
include h

theorem tube (face : bd4 cap = seam) (i : ι) : EqOn (g ∘ U.u i) (D.u i) cap := by
  rw [S.coordinates]
  exact fun z hz => h.outside (S.pattern_sub face i ⟨z,hz,rfl⟩)

theorem tubes (face : bd4 cap = seam) (A : Region) (ha : A ⊆ cap) (i : ι) :
    g '' (U.u i '' A) = D.u i '' A := by
  rw [← image_comp]
  exact image_congr ((h.tube face i).mono ha)

theorem components (face : bd4 cap = seam) (i : ι) : g '' U.L i = D.L i :=
  h.tubes face belt belt_subset_cap i

theorem faces (face : bd4 cap = seam) : OnFaces U D g :=
  fun i => ⟨id,.id _,(h.tube face i).mono seam_subset_cap⟩

theorem exterior (face : bd4 cap = seam) : TopIso g U.X.pts D.X.pts := by
  rw [U.Xpts,D.Xpts]
  exact h.top.sdiff
    (iUnion_subset fun i => (image_mono inside_subset).trans (U.tubes.maps i).image_subset)
    ((image_iUnion ..).trans (iUnion_congr (h.tubes face (int4 cap) inside_subset)))

theorem complement (face : bd4 cap = seam) : TopIso g U.O.pts D.O.pts := by
  rw [U.open_eq,D.open_eq]
  exact h.top.sdiff U.union_sub ((image_iUnion ..).trans (iUnion_congr (h.components face)))

theorem homeomorphisms [Finite ι] (P : AxisInputs) (sur : SurgeryInputs) (lp : HandleExtension) :
    Homeomorphic U.X.pts D.X.pts ∧ Homeomorphic U.O.pts D.O.pts ∧ Homeomorphic U.Y.pts D.Y.pts :=
  ⟨(h.exterior P.shapes.capFace).homeomorphic,(h.complement P.shapes.capFace).homeomorphic,
    (h.faces P.shapes.capFace).surgery_top sur P.std lp (h.exterior P.shapes.capFace)⟩

end Matches
end Brunnian.Satellite
