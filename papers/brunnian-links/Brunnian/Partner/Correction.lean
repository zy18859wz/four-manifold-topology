module

public import Brunnian.Partner.Faces
public import Brunnian.Partner.Continuation

/-!
# Correcting the map on one side of a compact separating face

Extend the first embedding smoothly across the face. Its local image on
the opposite side is determined by local surjectivity on the first side
and on the face. Compare the resulting map with the inverse of the given
second embedding near the face. This gives the boundary-fixing germ to
which we apply the relative collar theorem.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function Filter Topology Branched

variable {X A B S Y A' B' S' C D : Region} {f g k l F : V → V} {x : V}

theorem inverse_near (h : NearDiff g B B' x)
    (e : ∀ᶠ z in 𝓝[B] x, l (g z) = z) :
    NearDiff l B' B (g x) ∧ ∀ᶠ y in 𝓝[B'] (g x), g (l y) = y := by
  obtain ⟨U,W,hu,hw,hx,d⟩ := h
  obtain ⟨V',hv,hxV,q⟩ := open_near e
  obtain ⟨P,hp,d'⟩ := d.post_open hv
  rw [inter_assoc,inter_assoc] at d'
  have a := d'.maps ⟨hx.1,hx.2,hxV⟩
  obtain ⟨r,hr,_,gr⟩ := d'.inverse_exists
  have b : EqOn l r (B' ∩ (W ∩ P)) := by
    intro y hy
    have hy' := hr.maps hy
    exact (congrArg l (gr hy).symm).trans (q _ ⟨hy'.1,hy'.2.2⟩)
  refine ⟨⟨_,_,hw.inter hp,hu.inter hv,a,hr.congr b⟩,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((hw.inter hp).mem_nhds a.2)] with y hy hy'
  exact (congrArg g (b ⟨hy,hy'⟩)).trans (gr ⟨hy,hy'⟩)

namespace Decomposition

theorem continue_left (s : Decomposition X A B S) (t : Decomposition Y A' B' S')
    (hf : IsEmb f A A') (e : f '' S = S') :
    ∃ F, ∀ x ∈ S, NearDiff F X Y x ∧ F =ᶠ[𝓝[A] x] f ∧ NearDiff F B B' x := by
  have cy : MapsTo f S (int4 Y) := fun _ hx => t.interior (e.le (mem_image_of_mem f hx))
  have h : IsEmb f A Y := hf.restrict Subset.rfl (fun _ hx => t.subL (hf.maps hx))
  obtain ⟨F,d⟩ := continue_germs s.left s.subL s.compact s.inL s.interior cy
    (fun _ _ => ⟨univ,isOpen_univ,mem_univ _,by rw [inter_univ]; exact h⟩)
  refine ⟨F,fun x hx => ?_⟩
  obtain ⟨p,q⟩ := d x hx
  have da := (s.near_left t hf e hx).congr q
  have ds := (NearDiff.of_diff (hf.on_image s.inL e) hx).congr
    (q.filter_mono (nhdsWithin_mono x s.inL))
  refine ⟨p,q,p.restrict s.subR t.subR (s.inR hx) ?_⟩
  filter_upwards [p.saturates s.subL da,p.saturates (s.inL.trans s.subL) ds,
    eventually_mem_nhdsWithin,p.tendsto self_mem_nhdsWithin] with y ha hs hy hy'
  rw [s.right_iff hy,t.right_iff (show F y ∈ Y from hy'),ha,hs]

theorem avoid (c : IsCompact C)
    (sc : Disjoint S C) (hx : x ∈ S) : ∀ᶠ y in 𝓝[B] x, y ∉ C :=
  mem_nhdsWithin_of_mem_nhds (c.isClosed.isOpen_compl.mem_nhds (disjoint_left.mp sc hx))

/-- The required matching on B, keeping the image and all prescribed
coordinates away from the seam. D may be any subset of C. -/
theorem correct (b : SupportedBoundaryGerm) (s : Decomposition X A B S)
    (t : Decomposition Y A' B' S') (c : IsCompact C) (sc : Disjoint S C) (dc : D ⊆ C)
    (hg : IsEmb g (B \ D) B') (e : g '' S = S')
    (hF : ∀ x ∈ S, NearDiff F B B' x) (a : EqOn F g S) :
    ∃ k, IsEmb k (B \ D) B' ∧ k '' (B \ D) = g '' (B \ D) ∧ EqOn k g (B ∩ C) ∧
      ∀ x ∈ S, k =ᶠ[𝓝[B] x] F := by
  obtain ⟨l,lg,_⟩ := hg.inverse
  let r := l ∘ F
  have fixed : EqOn r id S := fun x hx =>
    (congrArg l (a hx)).trans (lg ⟨s.inR hx,fun k => disjoint_left.mp sc hx (dc k)⟩)
  have local_match (x) (hx : x ∈ S) : NearDiff r B B x ∧ g ∘ r =ᶠ[𝓝[B] x] F := by
    have eq : ∀ᶠ y in 𝓝[B] x, l (g y) = y := by
      filter_upwards [self_mem_nhdsWithin,avoid c sc hx] with y hy hyc
      exact lg ⟨hy,fun k => hyc (dc k)⟩
    have inv := inverse_near (s.near t c sc dc hg e hx) eq
    rw [← a hx] at inv
    exact ⟨inv.1.comp (hF x hx),(hF x hx).tendsto.eventually inv.2⟩
  obtain ⟨U,hu,su,bu,uc⟩ := s.isolate c sc
  obtain ⟨d,K,hd,_,ku,idk,ed⟩ := b s.right s.compact s.onR hu su bu fixed
    (fun x hx => (local_match x hx).1)
  have fix : EqOn d id (B ∩ C) := fun _ h =>
    idk ⟨h.1,fun k => disjoint_left.mp uc (ku k).2 h.2⟩
  have eq : d '' (B ∩ D) = B ∩ D :=
    (image_congr (fix.mono (inter_subset_inter Subset.rfl dc))).trans (image_id _)
  have dd := hd.sdiff inter_subset_left eq
  rw [sdiff_self_inter] at dd
  exact ⟨g ∘ d,hg.comp dd.toIsEmb,by rw [image_comp,dd.image],
    fun _ h => congrArg g (fix h),
    fun x hx => ((ed x hx).fun_comp g).trans (local_match x hx).2⟩

end Decomposition
end Brunnian.Partner
