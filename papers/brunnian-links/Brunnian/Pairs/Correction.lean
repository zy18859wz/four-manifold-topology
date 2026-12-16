module

public import Brunnian.Pairs.Chart

/-!
# Correcting a pair diffeomorphism on one side of a seam

The extended map F already has the desired behavior at the seam. Its
composition with the inverse of the outside diffeomorphism is a boundary
germ preserving the actual marked surface. Applying the supported collar
theorem to this self-germ keeps the entire marked image unchanged.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Pairs
open Set Function Filter Topology Branched Partner

variable {X A B S Y A' B' S' T J : Region} {F g : V → V} {x : V}

theorem near_surface (d : NearDiff F X Y x) (b : NearDiff F B B' x)
    (t : NearDiff F T J x) (bx : B ⊆ X) (tx : T ⊆ X) :
    NearDiff F (T ∩ B) (J ∩ B') x := by
  refine b.restrict inter_subset_right inter_subset_right ⟨t.mem.1,b.mem.1⟩ ?_
  filter_upwards [self_mem_nhdsWithin,(d.saturates tx t).filter_mono (nhdsWithin_mono x bx),
    b.tendsto self_mem_nhdsWithin] with y hy e k
  exact ⟨fun h => ⟨e.mp h.1,k⟩,fun h => ⟨e.mpr h.1,hy⟩⟩

theorem correct (c : SupportedPairGerm) (s : Decomposition X A B S)
    (be : B = X \ int4 A) (ct : IsClosed T) (tx : T ⊆ X)
    (st : ∀ x ∈ S ∩ T, Straight X A T x)
    (hg : IsDiff g B B') (core : g '' (T ∩ B) = J ∩ B')
    (e : EqOn F g S) (d : ∀ x ∈ S, NearDiff F X Y x)
    (b : ∀ x ∈ S, NearDiff F B B' x)
    (t : ∀ x ∈ S ∩ T, NearDiff F T J x) :
    ∃ k, IsDiff k B B' ∧ k '' (T ∩ B) = J ∩ B' ∧
      ∀ x ∈ S, k =ᶠ[𝓝[B] x] F := by
  have neat (x) (hx : x ∈ S ∩ (T ∩ B)) : NeatSurfaceAt B (T ∩ B) x := by
    rw [be]
    exact ((st x ⟨hx.1,hx.2.1⟩).opposite s.subL).neat sdiff_subset tx
  have closed : IsClosed (T ∩ B) := by
    obtain ⟨W,hw,q⟩ := relative_inside s.subL s.ambient
    have z : T ∩ B = T \ W := by
      rw [be,int4,q,sdiff_self_inter]
      exact Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,tx h.1,h.2⟩⟩
    rw [z]
    exact ct.sdiff hw
  obtain ⟨l,hl,lg,gl⟩ := hg.inverse_exists
  have i : IsDiff l (J ∩ B') (T ∩ B) := by
    apply hl.toIsEmb.on_image inter_subset_right
    rw [← core,← image_comp,image_congr
      (show EqOn (l ∘ g) id (T ∩ B) from fun _ h => lg h.2),image_id]
  let r := l ∘ F
  have fixed : EqOn r id S := fun _ hx => (congrArg l (e hx)).trans (lg (s.inR hx))
  have n (x) (hx : x ∈ S) : NearDiff r B B x :=
    (NearDiff.of_diff hl (b x hx).mem.2).comp (b x hx)
  have m (x) (hx : x ∈ S ∩ (T ∩ B)) : NearDiff r (T ∩ B) (T ∩ B) x := by
    have a := near_surface (d x hx.1) (b x hx.1) (t x ⟨hx.1,hx.2.1⟩) s.subR tx
    exact (NearDiff.of_diff i a.mem.2).comp a
  obtain ⟨U,hu,su,bu,_⟩ := s.isolate isCompact_empty (by simp)
  obtain ⟨z,_,hz,_,_,_,v,mark⟩ :=
    c s.right s.compact s.onR hu su bu closed inter_subset_right neat fixed n m
  refine ⟨g ∘ z,hg.comp hz,by rw [image_comp,mark,core],fun x hx => ?_⟩
  filter_upwards [v x hx,(b x hx).tendsto self_mem_nhdsWithin] with y hy ky using
    (congrArg g hy).trans (gl ky)

end Brunnian.Pairs
