module

public import Brunnian.Pairs.Input
public import Brunnian.Partner.Correction

/-!
# Charts for an ambient manifold, one side and a surface

All three local diffeomorphisms have the same underlying function. This
matters when passing to the opposite side and when taking intersections.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Pairs
open Set Function Filter Topology Branched Partner

variable {X Y A B T J : Region} {x : V} {f g : V → V}

def Straight (X A T : Region) (x : V) : Prop :=
  ∃ f, NearDiff f X (plane 4) x ∧ NearDiff f A (half 4) x ∧
    NearDiff f T (plane 2) x ∧ f x 0 = 0

theorem inverse_germ (h : NearDiff f X Y x) :
    ∃ g : V → V, NearDiff g Y X (f x) ∧ (∀ᶠ y in 𝓝[X] x, g (f y) = y) := by
  obtain ⟨U,W,hu,hw,hx,d⟩ := h
  obtain ⟨g,hg,lg,_⟩ := d.inverse_exists
  refine ⟨g,⟨W,U,hw,hu,d.maps hx,hg⟩,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hx.2)]
    with y hy hyU using lg ⟨hy,hyU⟩

theorem Straight.transport (s : Straight X A T x) (ax : A ⊆ X) (tx : T ⊆ X)
    (p : NearDiff g X Y x) (q : NearDiff g A B x) (r : NearDiff g T J x) :
    Straight Y B J (g x) := by
  obtain ⟨f,d,a,t,h⟩ := s
  obtain ⟨l,hl,lg⟩ := inverse_germ p
  have u := (inverse_near q (lg.filter_mono (nhdsWithin_mono x ax))).1
  have v := (inverse_near r (lg.filter_mono (nhdsWithin_mono x tx))).1
  have e : l (g x) = x := mem_of_mem_nhdsWithin p.mem.1 lg
  exact ⟨f ∘ l,(e.symm ▸ d : NearDiff f X (plane 4) (l (g x))).comp hl,
    (e.symm ▸ a : NearDiff f A (half 4) (l (g x))).comp u,
    (e.symm ▸ t : NearDiff f T (plane 2) (l (g x))).comp v,by rw [comp_apply,e,h]⟩

theorem Straight.neat (s : Straight X A T x) (ax : A ⊆ X) (tx : T ⊆ X) :
    NeatSurfaceAt A (T ∩ A) x := by
  obtain ⟨f,d,a,t,h⟩ := s
  refine ⟨f,a,a.restrict inter_subset_right
    (fun _ hz => ⟨fun i hi => hz.1 i (by omega),hz.2⟩) ⟨t.mem.1,a.mem.1⟩ ?_,h⟩
  filter_upwards [self_mem_nhdsWithin,(d.saturates tx t).filter_mono (nhdsWithin_mono x ax),
    a.tendsto self_mem_nhdsWithin] with y hy e k
  exact ⟨fun b => ⟨e.mp b.1,k.2⟩,fun b => ⟨e.mpr b.1,hy⟩⟩

theorem opposite_side (d : NearDiff f X (plane 4) x) (ax : A ⊆ X)
    (h : NearDiff f A (half 4) x) :
    ∀ᶠ y in 𝓝[X] x, y ∈ int4 A ↔ 0 < f y 0 := by
  have m := d.saturates ax h
  obtain ⟨U,W,hu,hw,hx,q⟩ := h
  have e := q.image_inside 4
  rw [inside_inter_open _ _ hu,inside_inter_open _ _ hw] at e
  filter_upwards [m,mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hx.2),
    d.tendsto self_mem_nhdsWithin] with y hy hyU hyP
  constructor
  · intro i
    exact ((inside_half_iff (by decide)).mp
      (e.le (mem_image_of_mem f ⟨i,hyU⟩)).1).2
  · intro i
    have a : y ∈ A ∩ U := ⟨hy.mpr ⟨hyP,i.le⟩,hyU⟩
    obtain ⟨z,hz,k⟩ := e.ge ⟨(inside_half_iff (by decide)).mpr ⟨hyP,i⟩,(q.maps a).2⟩
    exact q.inj ⟨hz.1.1,hz.2⟩ a k ▸ hz.1

theorem negate (n : ℕ) : IsDiff (-id : V → V) (plane n) (plane n) := by
  have m : MapsTo (-id : V → V) (plane n) (plane n) :=
    fun _ h i hi => by simp [h i hi]
  exact ⟨⟨m,.of_contDiff contDiff_id.neg,-id,fun x _ => neg_neg x,
    .of_contDiff contDiff_id.neg⟩,fun y hy => ⟨_,m hy,neg_neg y⟩⟩

theorem Straight.opposite (s : Straight X A T x) (ax : A ⊆ X) :
    Straight X (X \ int4 A) T x := by
  obtain ⟨f,d,a,t,h⟩ := s
  have p := (NearDiff.of_diff (negate 4) d.mem.2).comp d
  have q := (NearDiff.of_diff (negate 2) t.mem.2).comp t
  have m := opposite_side d ax a
  have e : x ∉ int4 A := fun hx =>
    (mem_of_mem_nhdsWithin d.mem.1 m).mp hx |>.ne' <| h
  refine ⟨_,p,p.restrict sdiff_subset (fun _ hz => hz.1) ⟨d.mem.1,e⟩ ?_,q,?_⟩
  · filter_upwards [self_mem_nhdsWithin,p.tendsto self_mem_nhdsWithin,m] with y hy hp he
    exact ⟨fun b => ⟨hp,neg_nonneg.mpr (le_of_not_gt (mt he.mpr b.2))⟩,
      fun b => ⟨hy,mt he.mp (not_lt.mpr (neg_nonneg.mp b.2))⟩⟩
  · change -(f x 0) = 0
    rw [h,neg_zero]

end Brunnian.Pairs
