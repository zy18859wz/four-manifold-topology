module

public import Brunnian.CoveringLink.Axes

/-!
# Replacement of the lifted solid tubes

The comparison identifies the complements of the interiors of the lifted
pieces by a diffeomorphism. Each retained spanning system can therefore be
carried across, including at the seams.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits CoverGroups

variable {M : Four} {K : Tubed M} {d : ℕ} [NeZero d]
section
variable {m : ℕ}
    {w : FreeGroup (Fin m)} {U D : LinkData (Fin m)} {g : V → V} {S : Satellite K w U D}
    {b : FreeGroup (Fin m) ≃* U.X.π} {c : FreeGroup (Fin m) ≃* D.X.π} {i : Fin m}

theorem Satellite.Matches.inside (h : S.Matches g) (face : bd4 cap = seam) :
    g '' (S.t '' int4 handle) = int4 K.ext.pts := by
  have sub : S.t '' int4 handle ⊆ sphere 4 :=
    (image_mono inside_subset).trans S.solid.maps.image_subset
  have he := h.top.inj.image_sdiff_subset (show sphere 4 \ S.t '' int4 handle ⊆ sphere 4
    from sdiff_subset)
  rw [sdiff_sdiff_cancel_left sub,image_congr h.outside,S.identify.image,h.top.image] at he
  rw [K.interior_eq face,S.round]
  exact he

namespace LiftComparison

variable {C : BranchedLink U b i d} {B : BranchedLink D c i d} (F : LiftComparison C B g)
    {l r : ZMod d → V → V}

theorem exterior_embed (P : Branched.Inputs) (h : S.Matches g)
    (hl : Branched.Lifts d C.q handle C.F.X.pts S.t l) :
    IsEmb F.G (drill handle (sphere 4) l) (sphere 4) := by
  have hp : MapsTo C.q (drill handle (sphere 4) l) (sphere 4 \ S.t '' int4 handle) := by
    intro x hx
    refine ⟨C.model.maps hx.1,fun he => ?_⟩
    obtain ⟨j,hj⟩ := (C.lifts_full hl (Partner.emb_region S.tube) inside_subset hx.1).mp he
    exact (mem_drill.mp hx).2 j hj
  exact C.model.embed_of_projection P.links P.shapes B.model F.top F.branch
    drill_subset hp S.to_sphere (fun x hx =>
      (F.project hx.1).trans (h.outside (hp hx)))

theorem exterior_diff (P : Branched.Inputs) (h : S.Matches g)
    (hl : Branched.Lifts d C.q handle C.F.X.pts S.t l)
    (hr : Branched.Lifts d B.q K.ext.pts B.F.X.pts id r)
    (ha : K.ext.pts ⊆ D.X.pts) :
    IsDiff F.G (drill handle (sphere 4) l) (drill K.ext.pts (sphere 4) r) := by
  have sub : ⋃ j, l j '' int4 handle ⊆ sphere 4 := iUnion_subset fun j =>
    (image_mono inside_subset).trans ((hl.emb j).maps.image_subset.trans C.F.exterior_sub)
  have eq : F.G '' (⋃ j, l j '' int4 handle) = ⋃ j, r j '' int4 K.ext.pts := by
    have eq' (x : V) (hx : x ∈ sphere 4) :
        x ∈ (⋃ j, l j '' int4 handle) ↔ F.G x ∈ ⋃ j, r j '' int4 K.ext.pts := by
      rw [mem_iUnion,mem_iUnion,
        ← C.lifts_full hl (Partner.emb_region S.tube) inside_subset hx,
        ← B.lifts_full hr (IsEmb.incl ha) inside_subset (F.top.maps hx),image_id]
      change C.q x ∈ S.t '' int4 handle ↔ (B.q ∘ F.G) x ∈ int4 K.ext.pts
      rw [F.project hx,← h.inside P.shapes.capFace]
      exact (h.top.inj.mem_image_iff
        ((image_mono inside_subset).trans S.solid.maps.image_subset) (C.model.maps hx)).symm
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (eq' x (sub hx)).mp hx
    · intro y hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      have hs := B.F.exterior_sub ((hr.emb j).maps.image_subset (image_mono inside_subset hj))
      obtain ⟨x,hx,rfl⟩ := F.top.onto hs
      exact ⟨x,(eq' x hx).mpr hy,rfl⟩
  exact (F.exterior_embed P h hl).on_image Subset.rfl (F.top.sdiff sub eq).image

end LiftComparison
end

namespace Satellite
variable {m : ℕ} {p : Fin m → ℕ} {U D : LinkData (Fin m)} {i : Fin m}
    {c : FreeGroup (Fin m) ≃* D.X.π} (S : Satellite K (axisWord p) U D)

include S in
theorem lifted_unlink (P : Branched.Inputs) (R : RecognitionInputs)
    (Q : SatelliteInputs) (A : AvoidanceInputs) (hc : Nonempty (K.ext.π ≃* Zed))
    (hm : 2 ≤ m) (hp : ∀ j, 0 < p j) (B : BranchedLink D c i d)
    (h : d ∣ p i) : Spanned B.Λ.L (sphere 4) := by
  obtain ⟨C⟩ := branched_exists P S.b S.basis (S.unlink.handle R i) B.model.order
  obtain ⟨g,hg,⟨F⟩⟩ := S.lift_comparison P R Q hc C B
  obtain ⟨l,hl,hs⟩ := C.null_tubes P A hm hp h S.tube S.axis S.unlink
  exact F.transport hs (F.exterior_embed P hg hl)

end Satellite
end Brunnian
