module

public import Brunnian.Partner.Correction

/-!
# Pasting embeddings with matched germs

The two sides of the target can be larger than the images. The local
inverse is smooth on the image because the overlap is covered and the
map is already a local diffeomorphism of ambient manifolds there. This
also works after deleting an arbitrary set away from the seam.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Partner.Decomposition

open Set Function Filter Topology Branched

variable {X A B S Y A' B' S' Z C D : Region} {p : V → V}

theorem smooth_join (s : Decomposition X A B S) (zx : Z ⊆ X)
    (l : SmoothOn p (Z ∩ A)) (r : SmoothOn p (Z ∩ B))
    (h : ∀ x ∈ S, NearDiff p X Y x) : SmoothOn p Z := by
  apply SmoothOn.of_local
  intro x hx
  by_cases a : x ∈ A
  · by_cases b : x ∈ B
    · obtain ⟨U,_,hu,_,hxU,d⟩ := h x (s.meet.le ⟨a,b⟩)
      exact ⟨U,hu,hxU.2,d.smooth.mono (inter_subset_inter zx Subset.rfl)⟩
    obtain ⟨U,sub,hu,hxU⟩ := mem_nhds_iff.mp (s.closedR x ⟨zx hx,b⟩)
    exact ⟨U,hu,hxU,l.mono fun _ hy =>
      ⟨hy.1,(s.cover.ge (zx hy.1)).resolve_right (sub hy.2 (zx hy.1))⟩⟩
  obtain ⟨U,sub,hu,hxU⟩ := mem_nhds_iff.mp (s.closedL x ⟨zx hx,a⟩)
  exact ⟨U,hu,hxU,r.mono fun _ hy =>
    ⟨hy.1,(s.cover.ge (zx hy.1)).resolve_left (sub hy.2 (zx hy.1))⟩⟩

theorem image_left (s : Decomposition X A B S) (t : Decomposition Y A' B' S')
    (zx : Z ⊆ X) (sz : S ⊆ Z) (r : MapsTo p (Z ∩ B) B') (e : p '' S = S') :
    (p '' Z) ∩ A' ⊆ p '' (Z ∩ A) := by
  rintro _ ⟨⟨x,hx,rfl⟩,ha⟩
  rcases s.cover.ge (zx hx) with h | h
  · exact ⟨x,⟨hx,h⟩,rfl⟩
  exact image_mono (subset_inter sz s.inL) (e.ge (t.meet.le ⟨ha,r ⟨hx,h⟩⟩))

theorem embedding_join (s : Decomposition X A B S) (t : Decomposition Y A' B' S')
    (zx : Z ⊆ X) (sz : S ⊆ Z) (o : ∀ x ∈ S, ∀ᶠ y in 𝓝[X] x, y ∈ Z)
    (a : IsEmb p (Z ∩ A) A') (b : IsEmb p (Z ∩ B) B')
    (e : p '' S = S') (h : ∀ x ∈ S, NearDiff p X Y x) : IsEmb p Z Y := by
  have m : MapsTo p Z Y := by
    intro x hx
    exact (s.cover.ge (zx hx)).elim
      (fun l => t.subL (a.maps ⟨hx,l⟩)) (fun r => t.subR (b.maps ⟨hx,r⟩))
  obtain ⟨l,lp,sl⟩ := a.inverse
  obtain ⟨r,rp,sr⟩ := b.inverse
  have same : EqOn l r (A' ∩ B') := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := e.ge (t.meet.le hy)
    exact (lp ⟨sz hx,s.inL hx⟩).trans (rp ⟨sz hx,s.inR hx⟩).symm
  obtain ⟨q,ql,qr⟩ := paste_eqOn same
  have inv : LeftInvOn q p Z := by
    intro x hx
    rcases s.cover.ge (zx hx) with u | u
    · exact (ql (a.maps ⟨hx,u⟩)).trans (lp ⟨hx,u⟩)
    exact (qr (b.maps ⟨hx,u⟩)).trans (rp ⟨hx,u⟩)
  refine ⟨m,s.smooth_join zx a.smooth b.smooth h,q,inv,t.smooth_join (Y := X)
    m.image_subset ((sl.mono (s.image_left t zx sz b.maps e)).congr (ql.mono inter_subset_right))
    ((sr.mono (s.swap.image_left t.swap zx sz a.maps e)).congr (qr.mono inter_subset_right)) ?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := e.ge hy
  exact (inverse_near (l := q) (h x hx) ((o x hx).mono (fun _ hz => inv hz))).1

/-- Smoothly attach an embedding of the right side to the left side.
The map on A is retained, as are the image of the right side and the
values on C outside the omitted set. -/
theorem attach (b : SupportedBoundaryGerm) (s : Decomposition X A B S)
    (t : Decomposition Y A' B' S') (c : IsCompact C) (ac : Disjoint A C) (dc : D ⊆ C)
    {f g : V → V} (hf : IsEmb f A A') (hg : IsEmb g (B \ D) B')
    (e : f '' S = S') (a : EqOn f g S) :
    ∃ p, IsEmb p (X \ D) Y ∧ EqOn p f A ∧ EqOn p g ((C \ D) ∩ X) ∧
      p '' (B \ D) = g '' (B \ D) := by
  have sc := ac.mono_left s.inL
  obtain ⟨F,d⟩ := s.continue_left t hf e
  have fe : EqOn F f S := fun x hx => mem_of_mem_nhdsWithin (s.inL hx) (d x hx).2.1
  obtain ⟨k,hk,ek,fix,q⟩ := correct b s t c sc dc hg
    ((image_congr a.symm).trans e) (fun x hx => (d x hx).2.2) (fe.trans a)
  have fk : EqOn f k (A ∩ B) := by
    intro x hx
    have h := s.meet.le hx
    exact (fe h).symm.trans (mem_of_mem_nhdsWithin hx.2 (q x h)).symm
  obtain ⟨p,pa,pb⟩ := paste_eqOn fk
  refine ⟨p,?_,pa,?_,(image_congr (pb.mono sdiff_subset)).trans ek⟩
  · have near (x) (hx : x ∈ S) : NearDiff p X Y x := by
      refine (d x hx).1.congr ?_
      filter_upwards [eventually_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp (d x hx).2.1),
        mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp (q x hx))] with y hy left right
      rcases s.cover.ge hy with h | h
      · exact (pa h).trans (left h).symm
      exact (pb h).trans (right h)
    refine s.embedding_join t sdiff_subset
      (fun x hx => ⟨s.subL (s.inL hx),fun z => disjoint_left.mp sc hx (dc z)⟩) ?_ ?_ ?_
      ((image_congr (pa.mono s.inL)).trans e) near
    · intro x hx
      filter_upwards [eventually_mem_nhdsWithin,avoid c sc hx] with y hy hyc
      exact ⟨hy,fun z => hyc (dc z)⟩
    · exact (hf.congr pa).restrict inter_subset_right (fun _ z => (hf.congr pa).maps z.2)
    · have sb : (X \ D) ∩ B ⊆ B \ D := fun _ z => ⟨z.2,z.1.2⟩
      exact (hk.congr (pb.mono sdiff_subset)).restrict sb
        (fun _ z => (hk.congr (pb.mono sdiff_subset)).maps (sb z))
  · intro x hx
    have a := (s.cover.ge hx.2).resolve_left (disjoint_right.mp ac hx.1.1)
    exact (pb a).trans (fix ⟨a,hx.1.1⟩)

end Brunnian.Partner.Decomposition
