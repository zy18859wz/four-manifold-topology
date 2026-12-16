module

public import Brunnian.Branched.FaceGerms

/-!
# Two-sided smooth coordinates at one face

The analytic extension input concerns arbitrary full-dimensional
submanifolds. The exterior map is extended first, independently of the
map on the inward piece. Its germ on the inward side and the prescribed
map are then matched by a boundary-fixing change of coordinates.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Set Function Filter Topology

/-- Smooth extension across a boundary and the inverse function
theorem. Near a compact set a local diffeomorphism of full-dimensional
submanifolds extends to a local diffeomorphism of the ambient manifolds.
The ambient manifolds have no boundary. -/
def AcrossBoundary : Prop :=
  ∀ {n : ℕ} {X Y : Body n}, X.Closed → Y.Closed →
  ∀ {A B C : Region}, A ⊆ X.pts → B ⊆ Y.pts →
  ManifoldDim n A → ManifoldDim n B → IsCompact C → C ⊆ A →
  ∀ {f : V → V}, (∀ x ∈ C, NearDiff f A B x) →
  ∃ F, ∀ x ∈ C, NearDiff F X.pts Y.pts x ∧ F =ᶠ[𝓝[A] x] f

variable {H K : Region} {X Y : Four} {u v F g f : V → V}

theorem puncture (c : Basis.CutInterior) (hm : ManifoldDim 4 H) (hc : IsCompact H)
    (hu : IsEmb u H (int4 X.pts)) : ManifoldDim 4 (X.pts \ u '' int4 H) := by
  have ht : Tubes H X.pts (fun _ : Unit => u) :=
    ⟨fun _ => hu,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  rw [← drill_single]
  exact (c X.manifold hm hc ht).1

theorem straighten (c : Basis.CutInterior) (a : AcrossBoundary) (b : BoundaryGerm)
    (hx : X.Closed) (hy : Y.Closed)
    (hm : ManifoldDim 4 H) (hc : IsCompact H) (hK : IsCompact K) (hk : K ⊆ int4 H)
    (hu : IsEmb u H (int4 X.pts)) (hv : IsEmb v H (int4 Y.pts))
    (hg : PieceMap H K g)
    (hf : ∀ z ∈ bd4 H, NearDiff f (X.pts \ u '' int4 H) (Y.pts \ v '' int4 H) (u z))
    (he : ∀ z ∈ bd4 H, f (u z) = v (g z)) :
    ∃ e F, IsDiff e H H ∧ EqOn e id (bd4 H) ∧
      ∀ z ∈ bd4 H, NearDiff F X.pts Y.pts (u z) ∧
        F =ᶠ[𝓝[X.pts \ u '' int4 H] (u z)] f ∧ F ∘ u ∘ e =ᶠ[𝓝[H] z] v ∘ g := by
  let A := X.pts \ u '' int4 H
  let B := Y.pts \ v '' int4 H
  have hC : IsCompact (u '' bd4 H) :=
    (closed_face hm hc).image_of_continuousOn (hu.smooth.continuousOn.mono edge_subset)
  have hf' : ∀ x ∈ u '' bd4 H, NearDiff f A B x := by
    rintro _ ⟨z,hz,rfl⟩
    exact hf z hz
  obtain ⟨F,hF⟩ := a hx hy sdiff_subset sdiff_subset (puncture c hm hc hu)
    (puncture c hm hc hv) hC (fun x hx => (hf' x hx).mem.1) hf'
  have h' (z) (hz : z ∈ bd4 H) := hF (u z) (mem_image_of_mem u hz)
  have he' (z) (hz : z ∈ bd4 H) : F (u z) = v (g z) :=
    (show F (u z) = f (u z) from
      mem_of_mem_nhdsWithin (hf z hz).mem.1 (h' z hz).2).trans (he z hz)
  have hu' : IsEmb u H X.pts := hu.restrict Subset.rfl
    (fun _ hz => inside_subset (hu.maps hz))
  have hv' : IsEmb v H Y.pts := hv.restrict Subset.rfl
    (fun _ hz => inside_subset (hv.maps hz))
  have hi (z) (hz : z ∈ bd4 H) : NearDiff F (u '' H) (v '' H) (u z) :=
    inward_restriction hu' hv' (h' z hz).1 ((hf z hz).congr (h' z hz).2)
      (face_restriction hu' hv' (hg.on_face hK hk hz) he') hz.1
  obtain ⟨l,hl,hlv,hvl⟩ := hv.onto_image.inverse_exists
  let k := l ∘ F ∘ u
  have hki (z) (hz : z ∈ bd4 H) : NearDiff k H H z :=
    (NearDiff.of_diff hl (hi z hz).mem.2).comp (f := F ∘ u) (x := z)
      ((hi z hz).comp (.of_diff hu.onto_image hz.1))
  have hke : EqOn k g (bd4 H) := fun z hz =>
    (congrArg l (he' z hz)).trans (hlv (hg.maps hz.1))
  obtain ⟨e,hd,hfix,hmatch⟩ := collar_lift b hm hc hki
    (fun _ hz => hg.near_face hK hk hz) hke
  refine ⟨e,F,hd,hfix,fun z hz => ⟨(h' z hz).1,(h' z hz).2,?_⟩⟩
  have hfe : NearDiff (F ∘ u ∘ e) H (v '' H) z := by
    have hh : NearDiff F (u '' H) (v '' H) (u (e z)) := by
      rw [show e z = z from hfix hz]
      exact hi z hz
    exact hh.comp (f := u ∘ e) (x := z) (.of_diff (hu.onto_image.comp hd) hz.1)
  filter_upwards [hmatch z hz,hfe.tendsto self_mem_nhdsWithin] with x hx' hfx
  exact (hvl hfx).symm.trans (congrArg v hx')

end Brunnian.Branched
