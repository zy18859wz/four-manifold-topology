module

public import Brunnian.AppendixTube.Attachment

/-!
# One radius for the whole family of attached cylinders

Intersections remain radial when the radius decreases. The finite
intersection of the resulting radius conditions contains an interval
to the right of zero, including when the family is empty.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube.Tubes
open Set Function Topology Filter Appendix Bouquet EdgeCover

variable {n m : ℕ} {L : Link n m} (T : Tubes L) {r s : ℝ}

theorem smallTube_mono (i : Fin m) (h : r ≤ s) : T.smallTube i r ⊆ T.smallTube i s :=
  image_mono (prod_mono Subset.rfl (Metric.closedBall_subset_closedBall h))

theorem initialRay_smaller (i : Fin m) (h : r ≤ s) {V : Set (S (n+2))}
    (a : V ∩ T.smallTube i s = T.initialRay i s) :
    V ∩ T.smallTube i r = T.initialRay i r := by
  ext y
  constructor
  · rintro ⟨e,u⟩
    obtain ⟨⟨v,t⟩,_,rfl⟩ := a.le ⟨e,T.smallTube_mono i h u⟩
    change T.map i (v,t.val • minus.val) ∈ T.smallTube i r at u
    rw [smallTube,(T.op i).injective.mem_set_image] at u
    exact ⟨(v,t),(radius minus t).ge.trans (mem_closedBall_zero_iff.mp u.2),rfl⟩
  rintro ⟨⟨v,t⟩,ht,rfl⟩
  have l : t.val ≤ r := ht
  exact ⟨(a.ge ⟨(v,t),l.trans h,rfl⟩).1,
    (v,t.val • minus.val),⟨mem_univ v,mem_closedBall_zero_iff.mpr ((radius minus t).le.trans l)⟩,
    rfl⟩

theorem uniform_attachment (sard : Level.ScalarSard) (level : Level.OrientedRegularLevel)
    (hn : 1 ≤ n) (ht : T.Smooth) (g : C(T.X,Rose m))
    (h : ∀ i, (g.comp (T.face i)).Homotopic ((Wedge.loop () i).comp ContinuousMap.snd)) :
    ∃ (V : Fin m → Seifert n) (r : ℝ), 0 < r ∧ r ≤ 1/2 ∧
      (Pairwise fun i j => Disjoint (V i).carrier (V j).carrier) ∧
      (∀ i, (V i).boundary = L.component i) ∧
      ∀ i, (V i).carrier ∩ T.smallTube i r = T.initialRay i r ∧
        ∀ j, j ≠ i → Disjoint (V j).carrier (T.smallTube i r) := by
  obtain ⟨V,d,b,e⟩ := T.attachment sard level hn ht g h
  choose s p _ a k using e
  have u : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, t < s i := eventually_all.mpr fun i =>
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (p i))
  have v : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1/2 :=
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨r,⟨w,l⟩,q⟩ := (v.and u).exists
  exact ⟨V,r,w,l.le,d,b,fun i => ⟨T.initialRay_smaller i (q i).le (a i),
    fun j ne => (k i j ne).mono_right (T.smallTube_mono i (q i).le)⟩⟩

end Brunnian.AppendixTube.Tubes
