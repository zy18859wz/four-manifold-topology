module

public import Brunnian.Pairs.Correction
public import Brunnian.Pairs.Transverse
public import Brunnian.Partner.Seam

/-!
# Pointwise gluing of the marked pieces

The formula on the first side remains unchanged on its entire domain,
including the boundary. The second side acquires the corrected coordinates
and has the same marked and ambient images as before correction.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Pairs
open Set Function Filter Topology Branched Partner KnotUnits

variable {X A B S Y A' B' S' T J : Region} {f g F : V → V}

theorem join (s : Decomposition X A B S) (t : Decomposition Y A' B' S')
    (tx : T ⊆ X) (jy : J ⊆ Y)
    (hf : IsDiff f A A') (hg : IsDiff g B B') (e : f '' S = S')
    (l : f '' (T ∩ A) = J ∩ A') (r : g '' (T ∩ B) = J ∩ B')
    (d : ∀ x ∈ S, NearDiff F X Y x)
    (a : ∀ x ∈ S, F =ᶠ[𝓝[A] x] f) (b : ∀ x ∈ S, g =ᶠ[𝓝[B] x] F) :
    ∃ p, IsDiff p X Y ∧ EqOn p f A ∧ p '' T = J := by
  have eq : EqOn f g (A ∩ B) := by
    intro x hx
    have h := s.meet.le hx
    exact ((mem_of_mem_nhdsWithin hx.2 (b x h)).trans
      (mem_of_mem_nhdsWithin hx.1 (a x h))).symm
  obtain ⟨p,pa,pb⟩ := paste_eqOn eq
  have near (x) (hx : x ∈ S) : NearDiff p X Y x := by
    refine (d x hx).congr ?_
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp (a x hx)),
      mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp (b x hx))] with y hy h k
    rcases s.cover.ge hy with u | u
    · exact (pa u).trans (h u).symm
    exact (pb u).trans (k u)
  have emb : IsEmb p X Y := by
    apply s.embedding_join t Subset.rfl (s.inL.trans s.subL)
      (fun _ _ => eventually_mem_nhdsWithin) _ _ ((image_congr (pa.mono s.inL)).trans e) near
    · rw [inter_eq_self_of_subset_right s.subL]
      exact hf.toIsEmb.congr pa
    · rw [inter_eq_self_of_subset_right s.subR]
      exact hg.toIsEmb.congr pb
  have im : p '' X = Y := by
    rw [← s.cover,image_union,image_congr pa,image_congr pb,hf.image,hg.image,t.cover]
  refine ⟨p,⟨emb,im.ge⟩,pa,?_⟩
  rw [← inter_eq_self_of_subset_left tx,← s.cover,inter_union_distrib_left,
    image_union,image_congr (pa.mono inter_subset_right),
    image_congr (pb.mono inter_subset_right),l,r,← inter_union_distrib_left,t.cover,
    inter_eq_self_of_subset_left jy]

theorem glue (c : SupportedPairGerm) (s : Decomposition X A B S)
    (t : Decomposition Y A' B' S') (be : B = X \ int4 A)
    (u : SmoothCore T X) (v : SmoothCore J Y)
    (st : ∀ x ∈ S ∩ T, Straight X A T x)
    (hf : IsDiff f A A') (hg : IsDiff g B B') (e : f '' S = S') (ag : EqOn f g S)
    (l : f '' (T ∩ A) = J ∩ A') (r : g '' (T ∩ B) = J ∩ B') :
    ∃ p, IsDiff p X Y ∧ EqOn p f A ∧ p '' T = J := by
  have cy : MapsTo f S (int4 Y) := fun _ hx => t.interior (e.le (mem_image_of_mem f hx))
  have h : IsEmb f A Y :=
    hf.toIsEmb.restrict Subset.rfl (fun _ hx => t.subL (hf.maps hx))
  have m : MapsTo f (T ∩ A) J := fun _ b => (l.le (mem_image_of_mem f b)).1
  obtain ⟨F,z⟩ := continue_pair s.left s.subL s.compact s.inL s.interior cy
    (fun _ _ => ⟨univ,isOpen_univ,mem_univ _,by rw [inter_univ]; exact h⟩)
    u.compact.isClosed u.subset v.subset st
    (fun _ hx => v.interior.ge (m ⟨hx.2,s.inL hx.1⟩))
    (fun _ _ => eventually_mem_nhdsWithin.mono (fun _ hy => m ⟨hy.2,hy.1⟩))
  have fe : EqOn F f S := fun x hx => mem_of_mem_nhdsWithin (s.inL hx) (z x hx).2.1
  have b (x) (hx : x ∈ S) : NearDiff F B B' x := by
    obtain ⟨d,q,_⟩ := z x hx
    have da := (NearDiff.of_diff hf (s.inL hx)).congr q
    have ds := (NearDiff.of_diff (hf.toIsEmb.on_image s.inL e) hx).congr
      (q.filter_mono (nhdsWithin_mono x s.inL))
    refine d.restrict s.subR t.subR (s.inR hx) ?_
    filter_upwards [d.saturates s.subL da,d.saturates (s.inL.trans s.subL) ds,
      eventually_mem_nhdsWithin,d.tendsto self_mem_nhdsWithin] with y ha hs hy hy'
    rw [s.right_iff hy,t.right_iff (show F y ∈ Y from hy'),ha,hs]
  obtain ⟨k,hk,mark,a⟩ := correct c s be u.compact.isClosed u.subset st hg r (fe.trans ag)
    (fun x hx => (z x hx).1) b (fun x hx => (z x hx.1).2.2 hx.2)
  exact join s t u.subset v.subset hf hk e l mark
    (fun x hx => (z x hx).1) (fun x hx => (z x hx).2.1) a

end Brunnian.Pairs
