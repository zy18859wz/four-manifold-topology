module

public import Brunnian.Disk.Inward

/-!
# From local continuation to an embedding on a neighborhood

This compactness argument is independent of dimension. It uses the tube
lemma on pairs of source points and works with ambient neighborhoods
relative to arbitrary subsets.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube

open Set Function Filter Topology Partner Branched

variable {X Y A C U W : Region} {f : V → V}

theorem near_injective (hc : IsCompact C) (inj : InjOn f C)
    (hf : ∀ x ∈ C, NearDiff f X Y x) :
    ∃ U : Region, IsOpen U ∧ C ⊆ U ∧ InjOn f (X ∩ U) := by
  let R := {z : V × V | z.1 ∈ X → z.2 ∈ X → f z.1 = f z.2 → z.1 = z.2}
  have n : C ×ˢ C ⊆ interior R := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x ∈ C at hx
    change y ∈ C at hy
    by_cases e : f x = f y
    · obtain rfl := inj hx hy e
      obtain ⟨O,P,ho,_,a,d⟩ := hf x hx
      have u : O ×ˢ O ⊆ R := fun z hz b c => d.inj ⟨b,hz.1⟩ ⟨c,hz.2⟩
      exact interior_maximal u (ho.prod ho) ⟨a.2,a.2⟩
    obtain ⟨P,Q,hp,hq,xp,yq,dis⟩ := t2_separation e
    obtain ⟨O,ho,xo,o⟩ := open_near
      (((hf x hx).tendsto.mono_right nhdsWithin_le_nhds) (hp.mem_nhds xp))
    obtain ⟨S,hs,ys,s⟩ := open_near
      (((hf y hy).tendsto.mono_right nhdsWithin_le_nhds) (hq.mem_nhds yq))
    have u : O ×ˢ S ⊆ R := by
      intro z hz a b p
      exact (disjoint_left.mp dis (o _ ⟨a,hz.1⟩) (p.symm ▸ show f z.2 ∈ Q from
        s _ ⟨b,hz.2⟩)).elim
    exact interior_maximal u (ho.prod hs) ⟨xo,ys⟩
  obtain ⟨O,P,ho,hp,co,cp,t⟩ := generalized_tube_lemma hc hc isOpen_interior n
  exact ⟨O ∩ P,ho.inter hp,subset_inter co cp,fun x hx y hy =>
    (show (x,y) ∈ R from interior_subset (t ⟨hx.2.1,hy.2.2⟩)) hx.1 hy.1⟩

theorem near_open (ho : IsOpen U) (h : ∀ x ∈ X ∩ U, NearDiff f X Y x) :
    LocalDiffOn f (X ∩ U) Y := by
  refine NearDiff.localDiff fun x hx => (h x hx).change ?_ (Eventually.of_forall fun _ => Iff.rfl)
  filter_upwards [ho.mem_nhds hx.2] with y hy using and_iff_left hy

theorem local_embedding (h : LocalDiffOn f X Y) (i : InjOn f X) : IsEmb f X Y := by
  have l := i.leftInvOn_invFunOn
  refine ⟨h.maps,h.smooth,_,l,SmoothOn.of_local ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨U,W,_,hw,hxU,d⟩ := h x hx
  obtain ⟨g,hg,lg,_⟩ := d.inverse_exists
  have a : (f '' X) ∩ W ⊆ Y ∩ W := inter_subset_inter h.maps.image_subset Subset.rfl
  refine ⟨_,hw,(d.maps ⟨hx,hxU⟩).2,(hg.smooth.mono a).congr ?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := d.onto (a hy)
  exact (l hz.1).trans (lg hz).symm

theorem near_embedding (hc : IsCompact C) (inj : InjOn f C)
    (hf : ∀ x ∈ C, NearDiff f X Y x) :
    ∃ U : Region, IsOpen U ∧ C ⊆ U ∧ IsEmb f (X ∩ U) Y := by
  obtain ⟨U,hu,cu,i⟩ := near_injective hc inj hf
  let P := {x | x ∈ X → NearDiff f X Y x}
  have sub : C ⊆ interior P := by
    intro x hx
    obtain ⟨O,W,ho,hw,ox,d⟩ := hf x hx
    have inc : O ⊆ P := fun y hy h => ⟨_,_,ho,hw,⟨h,hy⟩,d⟩
    exact interior_maximal inc ho ox.2
  refine ⟨U ∩ interior P,hu.inter isOpen_interior,subset_inter cu sub,local_embedding ?_ ?_⟩
  · exact near_open (hu.inter isOpen_interior) fun _ h => interior_subset h.2.2 h.1
  · exact fun _ hx _ hy => i ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩

theorem near_all {p : V → Prop} (h : ∀ x ∈ C, ∀ᶠ y in 𝓝[X] x, p y) :
    ∃ U : Region, IsOpen U ∧ C ⊆ U ∧ ∀ y ∈ X ∩ U, p y := by
  let P := {x | x ∈ X → p x}
  exact ⟨interior P,isOpen_interior,fun x hx => mem_interior_iff_mem_nhds.mpr
    (eventually_nhdsWithin_iff.mp (h x hx)),fun _ hy => interior_subset hy.2 hy.1⟩

end Brunnian.Relative.Tube
