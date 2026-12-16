module

public import Brunnian.Pairs.Continuation
public import Brunnian.Pairs.Disk
public import Brunnian.Units.FixedGluing

/-!
# Transport of marked half-space charts through one-sided embeddings

Only the cutting equation in the given closed ball is used. First extend
the ball chart, using the surface in the original manifold. Next exchange
the two sides and extend the prescribed embedding of the KnotUnits.punctured piece.
This proves neatness of the surface on the far side of the actual seam.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Filter Topology Branched Partner KnotUnits

namespace KnotUnits.SmoothCore
variable {J Y : Region}

theorem subset (s : SmoothCore J Y) : J ⊆ Y := by
  obtain ⟨_,d,rfl⟩ := s
  exact d.maps.image_subset

theorem model (s : SmoothCore J Y) : ∃ f, IsDiff f (sphere 2) J := by
  obtain ⟨_,d,rfl⟩ := s
  obtain ⟨_,h,e⟩ := Stereo.belt_bounds
  have sub : sphere 2 ⊆ disk 3 := fun _ hx => ⟨hx.1,hx.2.le⟩
  exact ⟨_,d.onto_image.comp (h.on_image sub e)⟩

theorem compact (s : SmoothCore J Y) : IsCompact J := by
  obtain ⟨f,h⟩ := s.model
  rw [← h.image]
  exact (Relative.compact_sphere 2).image_of_continuousOn h.smooth.continuousOn

theorem interior (s : SmoothCore J Y) : inside 2 J = J := by
  obtain ⟨f,h⟩ := s.model
  rw [← h.image_inside 2,SphericalCharts.interior_sphere (by decide),h.image]

end KnotUnits.SmoothCore

namespace Pairs
variable {X A B T J Y : Region} {x : V} {f : V → V}

theorem Straight.along (s : Straight X A T x)
    (ma : ManifoldDim 4 A) (ax : A ⊆ X) (tx : T ⊆ X) (ct : IsClosed T)
    (by' : B ⊆ Y) (j : SmoothCore J Y) (hx : x ∈ int4 X) (hy : f x ∈ int4 Y)
    (d : NearDiff f A B x) (m : ∀ᶠ z in 𝓝[A ∩ T] x, f z ∈ J) :
    Straight Y B J (f x) := by
  have a := d.mem.1
  have t : x ∈ T := by obtain ⟨_,_,_,h,_⟩ := s; exact h.mem.1
  have m₀ := mem_of_mem_nhdsWithin (show x ∈ A ∩ T from ⟨a,t⟩) m
  have b : f x ∈ inside 2 J := j.interior.ge m₀
  have e : ∃ U : Region, IsOpen U ∧ x ∈ U ∧ IsEmb f (A ∩ U) Y := by
    obtain ⟨U,_,hu,_,hxU,k⟩ := d
    exact ⟨_,hu,hxU.2,k.toIsEmb.restrict Subset.rfl (fun _ hz => by' (k.maps hz).1)⟩
  obtain ⟨F,k⟩ := continue_pair ma ax (isCompact_singleton (x := x))
    (singleton_subset_iff.mpr a) (singleton_subset_iff.mpr hx)
    (f := f) (by rintro _ rfl; exact hy) (by rintro _ rfl; exact e)
    ct tx j.subset (by rintro _ ⟨rfl,_⟩; exact s)
    (by rintro _ ⟨rfl,_⟩; exact b) (by rintro _ ⟨rfl,_⟩; exact m)
  obtain ⟨u,v,w⟩ := k x rfl
  rw [← mem_of_mem_nhdsWithin a v]
  exact s.transport ax tx u (d.congr v) (w t)

theorem Straight.standard {u : V} (hu : u ∈ plane 2) (h : u 0 = 0) :
    Straight (plane 4) (half 4) (plane 2) u := by
  have p : u ∈ plane 4 := fun i hi => hu i (by omega)
  exact ⟨id,.of_diff (.id _) p,.of_diff (.id _) ⟨p,h.ge⟩,.of_diff (.id _) hu,h⟩

theorem transverse_ball {M : Four} {b : V → V}
    (cm : M.Closed) (t : SmoothCore T M.pts) (hb : IsEmb b (disk 4) M.pts)
    (eq : ∀ z ∈ disk 4, b z ∈ T ↔ z 0 = 0 ∧ z 1 = 0)
    (hx : x ∈ sphere 3) (e : b x ∈ T) :
    Straight M.pts (b '' disk 4) T (b x) := by
  obtain ⟨h₀,h₁⟩ := (eq x ⟨hx.1,hx.2.le⟩).mp e
  obtain ⟨u,k,hu,h,ku,d,m⟩ := disk_chart hx h₀ h₁
  have a := (NearDiff.of_diff hb.onto_image d.mem.2).comp d
  have ma : ManifoldDim 4 (half 4) := by
    refine ⟨by decide,by decide,fun y _ => ⟨univ,univ,isOpen_univ,isOpen_univ,trivial,?_⟩⟩
    exact .refl _
  have hp : u ∈ int4 (plane 4) :=
    ⟨d.mem.1.1,univ,univ,isOpen_univ,isOpen_univ,trivial,.refl _⟩
  rw [← ku]
  apply (Straight.standard hu h).along (f := b ∘ k) ma (fun _ hz => hz.1)
    (fun _ hz i hi => hz i (by omega)) (Relative.closed_plane 2)
    hb.maps.image_subset t hp ((Body.int_eq_of_closed cm).ge (hb.maps d.mem.2)) a
  filter_upwards [self_mem_nhdsWithin,
    (d.tendsto.eventually eventually_mem_nhdsWithin).filter_mono
      (nhdsWithin_mono _ inter_subset_left)] with z hz zd using (eq _ zd).mpr (m _ hz.2)

theorem transverse_cut {P : Four} {a : V → V}
    (c : NeatCut A T) (ma : ManifoldDim 4 A) (cp : P.Closed)
    (ha : IsEmb a A P.pts) (j : SmoothCore J P.pts) (mark : a '' T = J ∩ a '' A)
    (hx : x ∈ a '' bd4 A ∩ J) :
    Straight P.pts (a '' A) J x := by
  obtain ⟨M,N,b,cm,n,hb,eq,rfl,rfl⟩ := c
  obtain ⟨⟨z,hz,rfl⟩,h⟩ := hx
  have sub : b '' disk 4 ⊆ int4 M.pts :=
    hb.maps.image_subset.trans (Body.int_eq_of_closed cm).ge
  have cb := (Relative.compact_disk 4).image_of_continuousOn hb.smooth.continuousOn
  have face : bd4 (KnotUnits.punctured M.pts b) = b '' sphere 3 := by
    unfold KnotUnits.punctured bd4 int4
    rw [hb.onto_image.image_inside,complement_edge M.manifold
      (hb.onto_image.manifoldDim (manifold_disk (by decide) (by decide))) cb.isClosed sub,
      cm.2,empty_union,← hb.onto_image.image_edge,edge_disk 3]
  have hN : z ∈ N := by
    obtain ⟨y,hy,k⟩ := mark.ge ⟨h,mem_image_of_mem a hz.1⟩
    exact ha.inj ⟨n.subset hy.1,hy.2⟩ hz.1 k ▸ hy.1
  obtain ⟨w,hw,rfl⟩ := face.le hz
  have s := (transverse_ball cm n hb eq hw hN).opposite hb.maps.image_subset
  rw [← show b '' int4 (disk 4) = int4 (b '' disk 4) from hb.onto_image.image_inside 4] at s
  apply s.along ma sdiff_subset n.subset n.compact.isClosed ha.maps.image_subset j
    ((Body.int_eq_of_closed cm).ge hz.1.1) ((Body.int_eq_of_closed cp).ge (ha.maps hz.1))
    (NearDiff.of_diff ha.onto_image hz.1)
  filter_upwards [self_mem_nhdsWithin] with y hy using
    (mark.le (mem_image_of_mem a ⟨hy.2,hy.1.2⟩)).1

end Pairs
end Brunnian
