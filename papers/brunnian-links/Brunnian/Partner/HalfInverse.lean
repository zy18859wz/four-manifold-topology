module

public import Brunnian.Partner.BoundaryOpen

/-! # A smooth continuation is locally invertible at the common face -/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function Filter Topology Branched
open scoped ContDiff

variable {n : ℕ} {X Y U A : Region} {x : V} {f : V → V}

theorem near_plane (hn : 1 ≤ n) (hu : IsOpen U) (hx : x ∈ half n ∩ U)
    (hf : IsEmb f (half n ∩ U) (plane n))
    (sm : SmoothOn f (plane n ∩ U)) (hm : MapsTo f (plane n ∩ U) (plane n)) :
    NearDiff f (plane n) (plane n) x := by
  obtain ⟨O,ho,hxO,g,hg,e⟩ := sm x ⟨hx.1.1,hx.2⟩
  have m : x ∈ selectPlane n ⁻¹' (half n ∩ U) := by
    rw [mem_preimage,selectPlane_eq hx.1.1]
    exact hx
  let T := U ∩ selectPlane n ⁻¹' O
  have ht : IsOpen T := hu.inter (ho.preimage (selectPlane_smooth n).continuous)
  have hxt : x ∈ T := ⟨hx.2,by rw [mem_preimage,selectPlane_eq hx.1.1]; exact hxO⟩
  have hs : ContDiffOn ℝ ∞ (extend n g) T := (extend_smooth hg n).mono inter_subset_right
  have ee (y) (hy : y ∈ selectPlane n ⁻¹' (plane n ∩ U)) (hyt : y ∈ T) :
      padded n f y = extend n g y := by
    rw [extend,padded,padded,comp_apply,← e ⟨hy,hyt.2⟩,selectPlane_eq (hm hy)]
  have hi := unit_derivative (padded_emb hf) m (unique_half hn hu x m)
    (hs.contDiffAt (ht.mem_nhds hxt)) (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ht.mem_nhds hxt)]
        with y hy hyt using ee y ⟨hy.1.1,hy.2⟩ hyt)
  obtain ⟨W,hw,hxW,ws,hz,hd⟩ := ambient_inverse ht hxt hs hi
  have p : NearDiff (extend n g) (plane n) (plane n) x := by
    refine ⟨W,_,hw,hz,⟨hx.1.1,hxW⟩,hd.toIsEmb.on_image inter_subset_right ?_⟩
    ext z
    exact ⟨fun ⟨y,hy,ey⟩ => ⟨ey ▸ (extend_plane _ _ _).mpr hy.1,⟨y,hy.2,ey⟩⟩,
      fun ⟨hz,y,hy,ey⟩ => ⟨y,⟨(extend_plane _ _ _).mp (ey.symm ▸ hz),hy⟩,ey⟩⟩
  refine p.congr ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ht.mem_nhds hxt)]
    with y hy hyt
  have a : y ∈ selectPlane n ⁻¹' (plane n ∩ U) := by
    rw [mem_preimage,selectPlane_eq hy]
    exact ⟨hy,hyt.1⟩
  rw [← ee y a hyt,padded,selectPlane_eq hy,sub_self,add_zero]

/-- A smooth map from a neighborhood in X into Y has an invertible germ
if its restriction to a full-dimensional half-space in X is an embedding.
Only the two points in the ambient manifolds must be interior points. -/
theorem near_continuation (hn : 1 ≤ n) (sub : A ⊆ X) (ha : x ∈ A)
    (m : ModeledAt A (half n) x) (hx : x ∈ inside n X) (hy : f x ∈ inside n Y)
    (hf : IsEmb f A Y) (sm : ContDiff ℝ ∞ f) (hm : ∀ᶠ z in 𝓝 x, f z ∈ Y) :
    NearDiff f X Y x := by
  obtain ⟨T,O,ht,ho,hxT,h,dh,e⟩ := flatten hn sub ha m hx
  obtain ⟨l,dl,lh,hl⟩ := dh.inverse_exists
  obtain ⟨_,D,P,hd,hp,hxD,k,dk⟩ := hy
  obtain ⟨r,dr,rk,_⟩ := dk.inverse_exists
  have hx' : x ∈ X ∩ T := ⟨hx.1,hxT⟩
  have a := dh.maps hx'
  have l0 := lh hx'
  have b : h x ∈ half n ∩ O := e.le ⟨x,⟨ha,hxT⟩,rfl⟩
  have hfl : ∀ᶠ z in 𝓝[plane n] (h x), f (l z) ∈ Y ∩ D := by
    have hld : NearDiff l (plane n) X (h x) := ⟨O,T,ho,ht,a,dl⟩
    have t := hld.tendsto.mono_right nhdsWithin_le_nhds
    rw [l0] at t
    exact t (inter_mem hm (sm.continuous.continuousAt.preimage_mem_nhds (hd.mem_nhds hxD)))
  obtain ⟨W,hw,hxW,subW⟩ := open_near hfl
  have sw : plane n ∩ (O ∩ W) ⊆ plane n ∩ O := fun _ z => ⟨z.1,z.2.1⟩
  have sa : half n ∩ (O ∩ W) ⊆ plane n ∩ (O ∩ W) := fun _ z => ⟨z.1.1,z.2⟩
  have fl : MapsTo (f ∘ l) (plane n ∩ (O ∩ W)) (Y ∩ D) :=
    fun _ z => subW _ ⟨z.1,z.2.2⟩
  have la : MapsTo l (half n ∩ (O ∩ W)) A := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := e.ge ⟨hy.1,hy.2.1⟩
    rw [lh ⟨sub hv.1,hv.2⟩]
    exact hv.1
  have q := hf.comp (dl.toIsEmb.restrict (sa.trans sw) la)
  have kfl := dk.toIsEmb.comp (q.restrict Subset.rfl (fun _ z => fl (sa z)))
  have s := (SmoothOn.of_contDiff sm).comp
    (dl.smooth.mono sw) (mapsTo_univ _ _)
  have d := near_plane hn (ho.inter hw) (show h x ∈ half n ∩ (O ∩ W) from
    ⟨b.1,b.2,hxW⟩) (kfl.restrict Subset.rfl (fun _ z => (kfl.maps z).1))
    (dk.smooth.comp s fl) (fun _ z => (dk.maps (fl z)).1)
  have g : NearDiff h X (plane n) x := ⟨T,O,ht,ho,hx',dh⟩
  have hr : NearDiff r (plane n) Y ((k ∘ f ∘ l) (h x)) := by
    rw [comp_apply,comp_apply,l0]
    exact ⟨P,D,hp,hd,dk.maps ⟨hf.maps ha,hxD⟩,dr⟩
  refine (hr.comp (f := (k ∘ f ∘ l) ∘ h) (x := x) (d.comp g)).congr ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ht.mem_nhds hxT),
    mem_nhdsWithin_of_mem_nhds hm,mem_nhdsWithin_of_mem_nhds
      (sm.continuous.continuousAt.preimage_mem_nhds (hd.mem_nhds hxD))]
    with y hy hyT hyY hyD
  simp only [comp_apply,lh ⟨hy,hyT⟩,rk ⟨hyY,hyD⟩]

end Brunnian.Partner
