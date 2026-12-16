module

public import Brunnian.Disk.Compact

/-!
# A simultaneous thickening theorem for prescribed disk tubes

The original coordinates are recovered exactly by restricting the new
ones to one smaller normal radius. No tubular uniqueness or isotopy
extension theorem is required here.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function Filter Topology KnotUnits Stereo SphericalCharts Packing Partner Fibers Branched
open scoped ContDiff

namespace Tube

variable {v : V → V} {Q : Region} {ι : Type}

theorem in_slab : block ⊆ slab :=
  fun _ h => ⟨h.1,(block_iff.mp h).2.2⟩

theorem at_equator {x : V} (hx : x ∈ disk 4) :
    Stereo.ball 1 x ∈ equator ↔ x ∈ sphere 3 := by
  have a : Stereo.ball 1 '' sphere 3 = equator := (Stereo.equator (by norm_num)).symm
  rw [← a]
  exact ⟨fun ⟨y,hy,e⟩ => chart_plus.inj (sphere_disk_subset 3 hy) hx e ▸ hy,
    fun h => ⟨_,h,rfl⟩⟩

theorem continuation (h : IsEmb v block plus)
    (e : ∀ x ∈ block, v x ∈ equator ↔ squareSum 2 4 x = 1)
    (ho : IsOpen Q) (sub : v '' block ⊆ Q) :
    ∃ (f : V → V) (U : Region), IsOpen U ∧ block ⊆ U ∧
      EqOn f v block ∧ IsEmb f (slab ∩ U) plus ∧ MapsTo f (slab ∩ U) Q ∧
      ∀ x ∈ slab ∩ U, f x ∈ equator ↔ sndSq x = 1 := by
  obtain ⟨k,hk,_,r⟩ := chart_plus.inverse_exists
  let p := k ∘ v
  have hp : IsEmb p block (disk 4) := hk.toIsEmb.comp h
  have q (x) (hx : x ∈ block) : p x ∈ sphere 3 ↔ sndSq x = 1 := by
    rw [← at_equator (hp.maps hx),show Stereo.ball 1 (p x) = v x from r (h.maps hx),
      e x hx,second_eq]
  obtain ⟨g,U,hu,bu,a,b,d⟩ := wall_extension hp
    (fun x hx => (q x hx.1).mpr hx.2.2)
  obtain ⟨W,hw,bw,emb⟩ := near_embedding compact_block (hp.congr a).inj d
  have inner (x) (hx : x ∈ block) (l : sndSq x < 1) : squareSum 0 4 (g x) < 1 := by
    rw [a hx]
    exact (hp.maps hx).2.lt_of_ne (fun m => l.ne ((q x hx).mp ⟨(hp.maps hx).1,m⟩))
  obtain ⟨O,co,bo,t⟩ := near_all (fun x hx => inward hx (d x hx) hu (bu hx) b inner)
  let f := Stereo.ball 1 ∘ g
  have hf : IsEmb f (slab ∩ (W ∩ O)) plus := chart_plus.toIsEmb.comp
    (emb.restrict (fun _ h => ⟨h.1.1,h.2.1⟩) (fun _ h => (t _ ⟨h.1,h.2.2⟩).1))
  have eq : EqOn f v block := by
    intro x hx
    rw [show f x = Stereo.ball 1 (g x) from rfl,a hx]
    exact r (h.maps hx)
  obtain ⟨P,hP,z⟩ := continuousOn_iff'.mp hf.smooth.continuousOn Q ho
  have bp : block ⊆ P := fun x hx => (z.le ⟨sub ⟨x,hx,eq hx |>.symm⟩,
    in_slab hx,bw hx,bo hx⟩).1
  have s : slab ∩ ((W ∩ O) ∩ P) ⊆ slab ∩ (W ∩ O) := fun _ h => ⟨h.1,h.2.1⟩
  refine ⟨f,_,(hw.inter co).inter hP,subset_inter (subset_inter bw bo) bp,eq,
    hf.restrict s (hf.maps.mono_left s),fun _ h => (z.ge ⟨h.2.2,s h⟩).1,?_⟩
  intro x hx
  have a := t x ⟨hx.1,hx.2.1.2⟩
  exact (at_equator a.1).trans a.2

theorem disjoint_patches [Finite ι] {F : ι → Region} (hc : ∀ i, IsClosed (F i))
    (dis : Pairwise (fun i j => Disjoint (F i) (F j))) :
    ∃ Q : ι → Region, (∀ i, IsOpen (Q i)) ∧ (∀ i, F i ⊆ Q i) ∧
      Pairwise (fun i j => Disjoint (Q i) (Q j)) := by
  have aux (i j : ι) : ∃ A B : Region, IsOpen A ∧ IsOpen B ∧ F i ⊆ A ∧ F j ⊆ B ∧
      (i ≠ j → Disjoint A B) := by
    by_cases h : i = j
    · exact ⟨_,_,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,fun g => (g h).elim⟩
    obtain ⟨A,B,ha,hb,a,b,c⟩ := normal_separation (hc i) (hc j) (dis h)
    exact ⟨_,_,ha,hb,a,b,fun _ => c⟩
  choose A B ha hb a b c using aux
  refine ⟨fun i => ⋂ j, A i j ∩ B j i,
    fun i => isOpen_iInter_of_finite (fun j => (ha i j).inter (hb j i)),
    fun i => subset_iInter (fun j => subset_inter (a i j) (b j i)),?_⟩
  intro i j h
  exact (c i j h).mono ((iInter_subset _ j).trans inter_subset_left)
    ((iInter_subset _ i).trans inter_subset_right)

theorem uniform_scale {U : Region} (ho : IsOpen U) (s : block ⊆ U) :
    ∃ t : ℝ, 1 < t ∧ MapsTo (stretch t 1) block (slab ∩ U) := by
  let f := fun p : ℝ × V => stretch p.1 1 p.2
  have cf : Continuous f := stretch_smooth.continuous.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have a : {(1:ℝ)} ×ˢ block ⊆ f ⁻¹' U := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x = 1 at hx
    change stretch x 1 y ∈ U
    rw [hx,stretch_one hy.1]
    exact s hy
  obtain ⟨P,Q,hp,_,b,c,g⟩ := generalized_tube_lemma isCompact_singleton compact_block
    (ho.preimage cf) a
  obtain ⟨l,r,h,d⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hp.mem_nhds (b (mem_singleton _)))
  obtain ⟨t,ht,z⟩ := exists_between h.2
  refine ⟨t,ht,fun y hy => ⟨⟨stretch_plane _ _ _,?_⟩,g
    (show (t,y) ∈ P ×ˢ Q from ⟨d ⟨h.1.trans ht,z⟩,c hy⟩)⟩⟩
  rw [second_stretch,one_pow,one_mul]
  exact (block_iff.mp hy).2.2

theorem scales {t : ℝ} (ht : 0 < t) : IsEmb (stretch t 1) block slab := by
  have sm (a : ℝ) : ContDiff ℝ ∞ (stretch a 1) :=
    stretch_smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  refine ⟨?_,.of_contDiff (sm _),stretch t⁻¹ 1,
    fun _ h => stretch_cancel h.1 (inv_mul_cancel₀ ht.ne') (one_mul 1),.of_contDiff (sm _)⟩
  intro x hx
  refine ⟨stretch_plane _ _ _,?_⟩
  rw [second_stretch,one_pow,one_mul]
  exact (block_iff.mp hx).2.2

theorem fixes_core (t : ℝ) : EqOn (stretch t 1) id core := by
  intro x hx
  change stretch t 1 x = x
  have h := unpack4 hx.1.1
  simp only [stretch,hx.2.1,hx.2.2,mul_zero,one_mul] at h ⊢
  exact h

end Tube
open Tube

/-- Every given finite family of neat product tubes thickens in the
normal direction with one common radius and matching coordinates. -/
theorem DiskTubes.enlarge {ι : Type} [Finite ι] {L : ι → Region} {u : ι → V → V}
    (h : DiskTubes L u) :
    ∃ (w : ι → V → V) (a : ℝ), DiskTubes L w ∧ 0 < a ∧ a < 1 ∧
      ∀ i, EqOn (w i ∘ stretch a 1) (u i) block := by
  obtain ⟨Q,ho,sub,dis⟩ := disjoint_patches
    (fun i => (compact_block.image_of_continuousOn (h.emb i).smooth.continuousOn).isClosed)
    h.disjoint
  choose f U hu bu e emb m q using fun i => continuation (h.emb i) (h.proper i) (ho i) (sub i)
  obtain ⟨t,ht,b⟩ := uniform_scale (isOpen_iInter_of_finite hu) (subset_iInter bu)
  have pt : 0 < t := zero_lt_one.trans ht
  have hm (i) : MapsTo (stretch t 1) block (slab ∩ U i) :=
    fun _ hx => ⟨(b hx).1,mem_iInter.mp (b hx).2 i⟩
  let w := fun i => f i ∘ stretch t 1
  have z (i) : w i '' block ⊆ Q i := ((m i).comp (hm i)).image_subset
  refine ⟨w,t⁻¹,⟨fun i => (emb i).comp ((scales pt).restrict Subset.rfl (hm i)),
    fun i j g => (dis g).mono (z i) (z j),?_,?_⟩,
    inv_pos.mpr pt,inv_lt_one_of_one_lt₀ ht,?_⟩
  · intro i x hx
    rw [show w i x = f i (stretch t 1 x) from rfl,q i _ (hm i hx),second_stretch,one_pow,
      one_mul,second_eq]
  · intro i
    have k : EqOn (w i) (u i) core := fun _ hx =>
      (congrArg (f i) (fixes_core t hx)).trans (e i hx.1)
    exact (image_congr k).trans (h.center i)
  · intro i x hx
    exact (congrArg (f i) (stretch_cancel hx.1 (mul_inv_cancel₀ pt.ne') (one_mul 1))).trans (e i hx)

end Brunnian.Relative
