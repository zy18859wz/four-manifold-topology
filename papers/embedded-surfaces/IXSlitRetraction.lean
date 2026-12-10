import IXSurfaceSlitConnectivity

/-! Compact slices of an open product collar. This extends the annulus deformation
from ArcMarkedCompact to arbitrary compact slices, including proper intervals. -/
noncomputable section
open Set Function Topology ContinuousMap Filter
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
namespace EmbeddedSurfaces.Geometry.PhaseIX.SlitRetraction
variable {A X : Type} [TopologicalSpace A] [Nonempty A] [CompactSpace A] [TopologicalSpace X] [T2Space X]
def removed (j : C(A×ℝ,X)) (d : ℝ) := j '' (univ ×ˢ Icc (-d) d)
variable (j : C(A×ℝ,X)) (emb : IsOpenEmbedding j)
  (d : ℝ) (hd : 0≤d)

def body := (j '' (univ ×ˢ Ioo (-(d+1)) (d+1)))ᶜ
include emb in
theorem closed : IsClosed (body j d) := (emb.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl
include emb in
theorem compact [CompactSpace X] : IsCompact (body j d) := (closed j emb d).isCompact

theorem subset_open : body j d⊆(removed j d)ᶜ := by
  rintro x hx ⟨p,hp,e⟩
  exact hx ⟨p,⟨hp.1,lt_of_lt_of_le (by linarith) hp.2.1,lt_of_le_of_lt hp.2.2 (by linarith)⟩,e⟩

def inclusion : C(↥(body j d),↥((removed j d)ᶜ)) :=
  ⟨fun x=>⟨x.val,subset_open j d x.property⟩,continuous_subtype_val.subtype_mk _⟩

private def clamp (u : unitInterval) (t : ℝ) := if t<0 then min t (-(d+u)) else max t (d+u)
include hd in
private theorem clamp_fixed (u : unitInterval) {t : ℝ} (h : t∉Ioo (-(d+1)) (d+1)) :
    clamp d u t=t := by
  have hu:=u.property.2
  by_cases n : t<0
  · have ht : t≤ -(d+1) := le_of_not_gt (fun h₁=>h ⟨h₁,by linarith⟩)
    rw [clamp,if_pos n,min_eq_left (by linarith)]
  · have ht : d+1≤t := le_of_not_gt (fun h₁=>h ⟨by linarith,h₁⟩)
    rw [clamp,if_neg n,max_eq_left (by linarith)]

private abbrev coords := (emb.toOpenPartialHomeomorph j).symm
local notation "U" => ↥((removed j d)ᶜ)
private def slideRaw (w : unitInterval × U) : X := by
  classical
  exact if w.2.val∈range j then let z:=coords j emb w.2.val; j (z.1,clamp d w.1 z.2) else w.2.val
private theorem slide_on (u : unitInterval) (p : A × ℝ) (h : j p∉removed j d) :
    slideRaw j emb d (u,⟨j p,h⟩)=j (p.1,clamp d u p.2) := by
  simp [slideRaw,mem_range_self,coords,emb.toOpenPartialHomeomorph_left_inv j]
include hd in
private theorem fixed (u : unitInterval) {x : X} (hx : x∈body j d) :
    slideRaw j emb d (u,⟨x,subset_open j d hx⟩)=x := by
  by_cases h : x∈range j
  · obtain ⟨p,rfl⟩:=h
    have ex : p.2∉Ioo (-(d+1)) (d+1) := fun hp=>hx ⟨p,⟨mem_univ _,hp⟩,rfl⟩
    rw [slide_on,clamp_fixed d hd u ex]
  · simp [slideRaw,h]

include hd in
private theorem slide_cont : Continuous (slideRaw j emb d) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  have cx : Continuous (fun w : unitInterval × U=>w.2.val) := continuous_subtype_val.comp continuous_snd
  by_cases h : w.2.val∈range j
  · let z:=coords j emb
    have hc : ContinuousAt (fun w : unitInterval × U=>z w.2.val) w :=
      (z.continuousAt (by simpa [z,coords] using h)).comp cx.continuousAt
    have inv : j (z w.2.val)=w.2.val:=emb.toOpenPartialHomeomorph_right_inv j h
    have nz : (z w.2.val).2≠0 := fun he=>w.2.property ⟨_,⟨mem_univ _,he ▸ ⟨neg_nonpos.mpr hd,hd⟩⟩,inv⟩
    have ct : Continuous (fun w : unitInterval × U => d+(w.1:ℝ)):=continuous_const.add (continuous_subtype_val.comp continuous_fst)
    have ca : ContinuousAt (fun v : unitInterval × U=>clamp d v.1 (z v.2.val).2) w := by
      rcases lt_or_gt_of_ne nz with n|n
      · have mm : ContinuousAt (fun v : unitInterval × U => min (z v.2.val).2 (-(d+v.1))) w := hc.snd.min ct.neg.continuousAt
        apply mm.congr_of_eventuallyEq
        filter_upwards [hc.snd.eventually_lt continuousAt_const n] with v hv using if_pos hv
      · have mm : ContinuousAt (fun v : unitInterval × U => max (z v.2.val).2 (d+v.1)) w := hc.snd.max ct.continuousAt
        apply mm.congr_of_eventuallyEq
        filter_upwards [continuousAt_const.eventually_lt hc.snd n] with v hv using if_neg hv.not_gt
    apply (j.continuous.continuousAt.comp (hc.fst.prodMk ca)).congr_of_eventuallyEq
    filter_upwards [(emb.isOpen_range.preimage cx).mem_nhds (x:=w) h] with v hv using if_pos hv
  · let B:=removed j (d+1)
    have hx : w.2.val∉B:=fun ⟨p,_,e⟩=>h ⟨p,e⟩
    have closedB : IsClosed B:=((isCompact_univ.prod isCompact_Icc).image j.continuous).isClosed
    apply cx.continuousAt.congr_of_eventuallyEq
    filter_upwards [(closedB.isOpen_compl.preimage cx).mem_nhds (x:=w) hx] with v hv
    have hy : v.2.val∈body j d := fun ⟨p,hp,e⟩=>hv ⟨p,⟨hp.1,hp.2.1.le,hp.2.2.le⟩,e⟩
    exact fixed j emb d hd v.1 hy

include hd in
private theorem misses (u : unitInterval) {x : U} : slideRaw j emb d (u,x)∉removed j d := by
  rcases x with ⟨x,hx⟩
  by_cases h : x∈range j
  · obtain ⟨p,rfl⟩:=h
    rw [slide_on]
    rintro ⟨v,hv,e⟩
    have hb : clamp d u p.2∈Icc (-d) d := by
      rw [←show v.2=clamp d u p.2 from congrArg Prod.snd (emb.injective e)]; exact hv.2
    by_cases n : p.2<0
    · rw [clamp,if_pos n] at hb
      exact hx ⟨p,⟨mem_univ _,hb.1.trans (min_le_left ..),by linarith⟩,rfl⟩
    · rw [clamp,if_neg n] at hb
      exact hx ⟨p,⟨mem_univ _,by linarith,(le_max_left ..).trans hb.2⟩,rfl⟩
  · simpa [slideRaw,h] using hx

private theorem lands {x : U} : slideRaw j emb d (1,x)∈body j d := by
  rcases x with ⟨x,hx⟩
  by_cases h : x∈range j
  · obtain ⟨p,rfl⟩:=h
    rw [slide_on]
    rintro ⟨v,hv,e⟩
    have h' : clamp d 1 p.2∈Ioo (-(d+1)) (d+1):=by
      rw [←show v.2=clamp d 1 p.2 from congrArg Prod.snd (emb.injective e)]; exact hv.2
    by_cases n : p.2<0
    · rw [clamp,if_pos n] at h'; exact (not_lt_of_ge (min_le_right ..)) h'.1
    · rw [clamp,if_neg n] at h'; exact (not_lt_of_ge (le_max_right ..)) h'.2
  · simp only [slideRaw,if_neg h]; exact fun ⟨p,_,e⟩=>h ⟨p,e⟩

def retract : C(U,body j d) :=
  ⟨fun x=>⟨slideRaw j emb d (1,x),lands j emb d⟩,((slide_cont j emb d hd).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem retract_fixed (x : body j d) : retract j emb d hd (inclusion j d x)=x :=
  Subtype.ext (fixed j emb d hd 1 x.property)

include hd in
private theorem initial (x : U) : slideRaw j emb d (0,x)=x.val := by
  rcases x with ⟨x,hx⟩
  by_cases h : x∈range j
  · obtain ⟨p,rfl⟩:=h
    rw [slide_on]
    have out : p.2∉Icc (-d) d :=fun h=>hx ⟨p,⟨mem_univ _,h⟩,rfl⟩
    have eqn : clamp d 0 p.2=p.2 := by
      by_cases n : p.2<0
      · have lt : p.2≤ -d:=le_of_not_gt (fun k=>out ⟨k.le,by linarith⟩)
        simp [clamp,n,min_eq_left lt]
      · have ge : d≤p.2:=le_of_not_gt (fun k=>out ⟨by linarith,k.le⟩)
        simp [clamp,n,max_eq_left ge]
    rw [eqn]
  · simp [slideRaw,h]

def slide : (ContinuousMap.id U).Homotopy ((inclusion j d).comp (retract j emb d hd)) where
  toFun w := ⟨slideRaw j emb d w,misses j emb d hd w.1⟩
  continuous_toFun := (slide_cont j emb d hd).subtype_mk _
  map_zero_left x := Subtype.ext (initial j emb d hd x)
  map_one_left _ := rfl

def equivalence : U ≃ₕ body j d where
  toFun := retract j emb d hd
  invFun := inclusion j d
  left_inv := ⟨(slide j emb d hd).symm⟩
  right_inv := by rw [show (retract j emb d hd).comp (inclusion j d)=ContinuousMap.id _ from ContinuousMap.ext (retract_fixed j emb d hd)]

/-- Removing the center of a proper arc's ribbon deformation retracts
onto the actual compact surface slit along that ribbon. -/
def slit {P : Set X} (J : SurfaceSlit.Ribbon P) :
    ↥(range (fun t : unitInterval=>J.chart (t,0)))ᶜ ≃ₕ J.cut := by
  have zero : removed J.chart 0=range (fun t : unitInterval=>J.chart (t,0)) := by
    ext x
    constructor
    · rintro ⟨⟨t,v⟩,hv,rfl⟩
      have eqn : v=0 := by have h:=hv.2; change -0≤v ∧ v≤0 at h; linarith
      exact ⟨t,congrArg J.chart (Prod.ext rfl eqn.symm)⟩
    · rintro ⟨t,rfl⟩; exact ⟨(t,0),⟨mem_univ _,by simp⟩,rfl⟩
  have cut : body J.chart 0=J.cut := by simp [body,SurfaceSlit.Ribbon.cut]
  exact ((Homeomorph.setCongr (congrArg compl zero.symm)).toHomotopyEquiv.trans
    (equivalence J.chart J.embed 0 (le_refl 0))).trans (Homeomorph.setCongr cut).toHomotopyEquiv

end EmbeddedSurfaces.Geometry.PhaseIX.SlitRetraction
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.SlitRetraction.compact
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.SlitRetraction.retract_fixed
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.SlitRetraction.equivalence

#print axioms EmbeddedSurfaces.Geometry.PhaseIX.SlitRetraction.slit
