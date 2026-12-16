module

public import Brunnian.Relative.DiskLink

/-!
# The disk exterior group after the satellite replacement

The matched ambient homeomorphism preserves both hemispheres. Its square
of inclusions on open complements induces a commuting square on groups
up to conjugation. This gives the required isomorphism independently
of the choice of normal coordinates for the new disks.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits

variable {ι : Type} {Δ : ι → Region} {M : Four} {K : Tubed M} {w : FreeGroup ι}
    {U D : LinkData ι} {c : StandardChart Δ} {S : Satellite K w U D} {g : V → V}

theorem top_equiv {A B : Four} (h : TopIso g A.pts B.pts) :
    ∃ e : A.π ≃* B.π, Induces A B g e.toMonoidHom := by
  obtain ⟨k,hk,hc,hl,hr⟩ := h.inverse
  let d : A.pts ≃ₜ B.pts :=
    ⟨⟨h.maps.restrict g A.pts B.pts, hk.restrict k B.pts A.pts,
      fun x => Subtype.ext (hl x.property), fun y => Subtype.ext (hr y.property)⟩,
      h.continuous.domRestrict.subtype_mk _,hc.domRestrict.subtype_mk _⟩
  exact Induces.homeo A B d (fun _ => rfl)

theorem compare_inclusions {A B X Y : Four} (i : Emb A X) (j : Emb B Y)
    (hi : i.f = id) (hj : j.f = id) (bi : Bijective i.π)
    (outside : TopIso g X.pts Y.pts) (inside : TopIso g A.pts B.pts) :
    Bijective j.π := by
  obtain ⟨a,ha⟩ := top_equiv outside
  obtain ⟨b,hb⟩ := top_equiv inside
  have f := ha.comp i.induced
  have e := j.induced.comp hb
  rw [hi, comp_id] at f
  rw [hj, id_comp] at e
  obtain ⟨u,hu⟩ := f.conjugate e
  have eq : (j.π : B.π → Y.π) ∘ b = (MulAut.conj u) ∘ a ∘ i.π := funext hu
  apply (Bijective.of_comp_iff j.π b.bijective).mp
  rw [eq]
  exact (MulAut.conj u).bijective.comp (a.bijective.comp bi)

theorem interior_removed {B : Four} {N : ι → Region} (P : DiskFacts)
    (hB : B.pts = plus \ ⋃ i, N i) (hb : bd4 B.pts = equator \ ⋃ i, N i) :
    int4 B.pts = int4 plus \ ⋃ i, N i := by
  ext x
  constructor
  · intro h
    have hp := hB.le (inside_subset h)
    refine ⟨?_, hp.2⟩
    by_contra hn
    exact (hb.ge ⟨(boundary_plus P).le ⟨hp.1,hn⟩,hp.2⟩).2 h
  · rintro ⟨hx,hn⟩
    by_contra h
    exact ((boundary_plus P).ge (hb.le ⟨hB.ge ⟨inside_subset hx,hn⟩,h⟩).1).2 hx

theorem upper_complement (D : LinkData ι) :
    plus \ ⋃ i, upper D i = plus ∩ D.O.pts := by
  rw [D.open_eq]
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    refine ⟨hx,hx.1,?_⟩
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact hn (mem_iUnion.mpr ⟨i,hi,hx⟩)
  · rintro ⟨hx,_,hn⟩
    exact ⟨hx,fun h => hn (iUnion_mono (fun i => inter_subset_left) h)⟩

namespace InFront

variable (h : InFront c S)
include h

theorem companion_inside (P : AxisChoice) (m : S.Matches g) :
    K.ext.pts ⊆ int4 plus \ ⋃ i, upper D i := by
  have neg : g '' minus = minus := (image_congr (h.matches_fix m)).trans (image_id _)
  have pos := m.top.sdiff minus_sub neg
  have face := P.recognition.shapes.capFace
  rw [← m.companion, inside_plus P.disk]
  rintro _ ⟨x,hx,rfl⟩
  have ho : x ∈ U.O.pts := by
    rw [U.open_eq]
    refine ⟨(h.north hx).1,?_⟩
    intro hn
    obtain ⟨i,hi⟩ := mem_iUnion.mp hn
    exact (S.pattern face i (image_mono belt_subset_cap hi)).2 hx
  have hm := D.open_eq.le ((m.complement face).maps ho)
  exact ⟨pos.maps (h.north hx), fun hn => hm.2
    (iUnion_mono (fun i => inter_subset_left) hn)⟩

/-- Restrict the explicit standard tubes before applying the satellite
identification. A neighborhood disjoint from the entire closed solid
axis lies in the domain of the smooth identification. -/
theorem local_tubes (P : AxisChoice) : LocalTubes (upper D) := by
  intro i W hw ws
  have face := P.recognition.shapes.capFace
  have hc := P.recognition.std.compact.image_of_continuousOn S.tube.smooth.continuousOn
  obtain ⟨O,hO,e⟩ := continuousOn_iff'.mp h.upper_placement.emb.smooth.continuousOn W hw
  have sub : front (c.t i) ⊆ O \ S.t '' handle := by
    intro x hx
    have a : S.f x ∈ W := ws ((h.front_image face i).le (mem_image_of_mem _ hx))
    have b : x ∈ U.L i := by rw [h.source]; exact hx.1
    exact ⟨(e.le ⟨a,h.front_sub face i hx⟩).1,
      (S.pattern face i (image_mono belt_subset_cap b)).2⟩
  obtain ⟨u,hu,b,k,m⟩ := local_front c.small i _ (hO.sdiff hc.isClosed) sub
  have t : MapsTo u block (retained S.t) := fun _ hx =>
    ⟨hu.maps hx,fun p => (m hx).2 (image_mono inside_subset p)⟩
  refine ⟨S.f ∘ u,h.upper_placement.emb.comp (hu.restrict Subset.rfl t),?_,?_,?_⟩
  · rw [image_comp,b,h.front_image face]
  · intro x hx
    exact (h.upper_placement.face _ (t hx)).trans (k x hx)
  · exact fun _ hx => (e.ge ⟨(m hx).1,t hx⟩).1

theorem positive_group [Finite ι] (P : AxisChoice) (m : S.Matches g) :
    ∃ (B : Four) (j : Emb B D.O), B.pts = plus \ ⋃ i, upper D i ∧
      int4 B.pts = int4 plus \ ⋃ i, upper D i ∧ j.f = id ∧ Bijective j.π ∧
      K.ext.pts ⊆ int4 B.pts := by
  have face := P.recognition.shapes.capFace
  obtain ⟨A,i,hA,_,hi,bi⟩ := front_group P c.positive h.source
  obtain ⟨B,_,hB,hE,he⟩ := P.models (h.positive face) (h.local_tubes P)
  have hb := interior_removed P.disk hB (he.trans hE)
  have hm : TopIso g A.pts B.pts := by
    rw [hA,← removed_front,hB]
    apply (h.matches_upper m).sdiff (iUnion_subset c.positive.subset)
    rw [image_iUnion]
    exact iUnion_congr (h.matches_front face m)
  let j := Emb.incl B D.O (hB.le.trans ((upper_complement D).le.trans inter_subset_right))
  exact ⟨B,j,hB,hb,rfl,compare_inclusions i j hi rfl bi (m.complement face) hm,
    (h.companion_inside P m).trans hb.ge⟩

end InFront
end Brunnian.Relative

