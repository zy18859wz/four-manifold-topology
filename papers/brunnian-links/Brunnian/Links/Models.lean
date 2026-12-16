module

public import Brunnian.Geometry.Isotopy
public import Brunnian.Geometry.SurgeryGroup
public import Brunnian.Units.Round

/-!
# Three manifolds of a sphere link

The compact exterior is a literal drilled subset. The open complement
removes the zero sections only. In the closed manifold obtained by ordinary
surgery we keep the reverse surgery diagram, including all of its framings.
Existence of a free basis of meridians is a separate property.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

variable {ι κ : Type} {X Y : Four} {u v f : V → V} {x : X.π}

/-- A generator of π₁ of the indicated product boundary, mapped into the
ambient group with any basing. Orientations and paths are independent
for the different components. -/
def Meridian (X : Four) (u : V → V) (x : X.π) : Prop :=
  ∃ (D : Body 3) (i : Emb D X) (e : Zed ≃* D.π), D.pts = seam ∧
    EqOn i.f u seam ∧ i.π (e zGen) = x

def MeridianBasis (X : Four) (u : ι → V → V) (b : FreeGroup ι ≃* X.π) : Prop :=
  ∀ i, Meridian X (u i) (b (FreeGroup.of i))

theorem Meridian.congr (h : Meridian X u x) (he : EqOn u v seam) : Meridian X v x := by
  obtain ⟨D,i,e,hD,hi,hx⟩ := h
  exact ⟨D,i,e,hD,hi.trans he,hx⟩

theorem Meridian.map (h : Meridian X u x) (j : Emb X Y) :
    Meridian Y (j.f ∘ u) (j.π x) := by
  obtain ⟨D,i,e,hD,hi,rfl⟩ := h
  exact ⟨D,j.comp i,e,hD,fun _ hz => congrArg j.f (hi hz),rfl⟩

/-- Smoothness is only needed on the indicated boundary component.
This is useful when transporting meridians by a homeomorphism of pairs. -/
theorem Meridian.transport {φ : X.π →* Y.π} (h : Meridian X u x)
    (hf : Induces X Y f φ) (he : EqOn (f ∘ u) v seam) (hv : IsEmb v seam Y.pts) :
    Meridian Y v (φ x) := by
  obtain ⟨D,i,e,hD,hi,rfl⟩ := h
  have pe : EqOn (f ∘ i.f) v D.pts := by
    rw [hD]
    exact fun _ hz => (congrArg f (hi hz)).trans (he hz)
  let j : Emb D Y := ⟨v,φ.comp i.π,by rw [hD]; exact hv,(hf.comp i.induced).congr pe⟩
  exact ⟨D,j,e,hD,fun _ _ => rfl,rfl⟩

/-- Disjoint product tubular neighborhoods, including the choice of ordinary
surgery, in the standard smooth four-sphere. -/
structure LinkData (ι : Type) where
  u : ι → V → V
  X : Four
  O : Four
  Y : Four
  v : ι → V → V
  p : V → V
  Xpts : X.pts = drill cap (sphere 4) u
  Opts : O.pts = sphere 4 \ ⋃ i, u i '' belt
  surgery : CircleSurgery Y.pts (sphere 4) v u p
  compact : X.Compact
  closed : Y.Closed
  boundary : bd4 X.pts = ⋃ i, u i '' seam

namespace LinkData

variable (D : LinkData ι)

def L (i : ι) : Region := D.u i '' belt
def HasBasis : Prop := ∃ b : FreeGroup ι ≃* D.X.π, MeridianBasis D.X D.u b

theorem tubes : Tubes cap (sphere 4) D.u := D.surgery.new

theorem subset (i : ι) : D.L i ⊆ sphere 4 :=
  (image_mono belt_subset_cap).trans (D.tubes.maps i).image_subset

theorem exterior_sub : D.X.pts ⊆ sphere 4 := D.Xpts ▸ drill_subset

theorem union_sub : (⋃ i, D.L i) ⊆ sphere 4 := iUnion_subset D.subset

theorem system (hb : Diffeomorphic (sphere 2) belt) : SphereSystem D.L (sphere 4) :=
  ⟨D.subset,fun i => hb.trans ⟨_,(D.tubes.emb i).onto_image.restrict_image belt_subset_cap⟩,
    fun _ _ h => (D.tubes.disjoint h).mono (image_mono belt_subset_cap)
      (image_mono belt_subset_cap)⟩

theorem open_eq : D.O.pts = sphere 4 \ ⋃ i, D.L i := D.Opts

theorem exterior_open (face : bd4 cap = seam) : D.X.pts ⊆ D.O.pts := by
  rw [D.Opts,D.Xpts]
  exact sdiff_subset_sdiff_right (iUnion_mono fun _ => image_mono (Round.belt_inside face))

theorem peripheral (i : ι) : IsEmb (D.u i) seam D.X.pts :=
  (D.tubes.emb i).restrict seam_subset_cap (fun z hz =>
    edge_subset (D.boundary.ge (mem_iUnion.mpr ⟨i,z,hz,rfl⟩)))

theorem tube_outside (face : bd4 cap = seam) (i : ι) : Disjoint (D.u i '' cap) (int4 D.X.pts) := by
  rw [disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ h
  have hn := (mem_drill.mp (D.Xpts.le (inside_subset h))).2 i
  have hs : z ∈ bd4 cap := ⟨hz, fun hc => hn ⟨z,hc,rfl⟩⟩
  exact (D.boundary.ge (mem_iUnion.mpr ⟨i,z,face.le hs,rfl⟩)).2 h

theorem interior_eq (face : bd4 cap = seam) :
    int4 D.X.pts = sphere 4 \ ⋃ i, D.u i '' cap := by
  ext x
  constructor
  · intro hx
    refine ⟨D.exterior_sub (inside_subset hx),?_⟩
    rintro hc
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hc
    have hn := (mem_drill.mp (D.Xpts.le (inside_subset hx))).2 i
    have hs : z ∈ bd4 cap := ⟨hz, fun hu => hn ⟨z,hu,rfl⟩⟩
    exact (D.boundary.ge (mem_iUnion.mpr ⟨i,z,face.le hs,rfl⟩)).2 hx
  · rintro ⟨hx,hn⟩
    have he : x ∈ D.X.pts :=
      D.Xpts.ge (mem_drill.mpr ⟨hx,fun i hi =>
        hn (mem_iUnion.mpr ⟨i,image_mono inside_subset hi⟩)⟩)
    by_contra h
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp (D.boundary.le ⟨he,h⟩)
    exact hn (mem_iUnion.mpr ⟨i,z,seam_subset_cap hz,rfl⟩)

theorem pair_complement (C : LinkData κ) (e : PairDiff (sphere 4) D.L C.L) :
    Diffeomorphic D.O.pts C.O.pts := by
  rw [D.open_eq,C.open_eq]
  exact e.complement D.subset

theorem outside : IsDiff D.p (drill handle D.Y.pts D.v) D.X.pts := by
  rw [D.Xpts]
  exact D.surgery.outside

/-- The specified inclusion in the closed surgery, with exact agreement
on each parametrized boundary. -/
theorem in_surgery [Finite ι] (P : SurgeryInputs) (std : HandleFacts) :
    ∃ i : Emb D.X D.Y, Bijective i.π ∧
      (∀ j, EqOn (i.f ∘ D.u j) (D.v j) seam) ∧
      IsDiff i.f D.X.pts (drill handle D.Y.pts D.v) ∧
      LeftInvOn D.p i.f D.X.pts := by
  obtain ⟨A,k,hA,hk,bk⟩ := P.drillIso D.Y D.surgery.old
  obtain ⟨q,hq,hl,hr⟩ := D.outside.inverse_exists
  have hd : IsDiff q D.X.pts A.pts := by rw [hA]; exact hq
  let e := Emb.ofMap D.X A hd.toIsEmb
  have eq : (k.comp e).f = q := by change k.f ∘ q = _; rw [hk,id_comp]
  refine ⟨k.comp e,Partner.iso_comp _ _ bk (e.bijective hd),?_,eq.symm ▸ hq,?_⟩
  · rw [eq]
    intro j z hz
    change q (D.u j z) = D.v j z
    have hx : D.v j z ∈ drill handle D.Y.pts D.v := by
      refine mem_drill.mpr ⟨D.surgery.old.maps j (seam_subset_handle hz),fun l ht => ?_⟩
      by_cases h : j = l
      · subst l
        obtain ⟨w,hw,he⟩ := ht
        have hwz := (D.surgery.old.emb j).inj (inside_subset hw) (seam_subset_handle hz) he
        exact (show z ∈ bd4 handle from by rw [std.boundary]; exact hz).2 (hwz ▸ hw)
      exact disjoint_left.mp (D.surgery.old.disjoint h) ⟨z,seam_subset_handle hz,rfl⟩
        (image_mono inside_subset ht)
    rw [← D.surgery.seamEq j z hz,hl hx]
  · rw [eq]
    exact hr

end LinkData
end Brunnian
