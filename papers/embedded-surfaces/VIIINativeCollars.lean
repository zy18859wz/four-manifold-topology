import VIIIPairedCollars

/-! Compute the actual collars on both boundary banks of an annular cut.
They transport to the particular compact page selected by unmarked
classification. Only the simultaneous reversal remains to be supplied. -/
noncomputable section
open Function Set Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
namespace EmbeddedSurfaces.Geometry.SurfaceBanks
open Rim Rim.History Rim.History.SpanningArc ArcMarked Seed Seed.FillTransport Seed.ProductMarking
open private parametrization parametrization_apply read_bank degree_congr negative SurfaceBanks.positive body_boundary model_boundary from VIIIBoundaryClassification
variable {X : Type} [TopologicalSpace X] [T2Space X] (j : C(Annulus,X)) (emb : IsOpenEmbedding j)
  (d : ℝ) (hd : 0<d)
private def dir (b : Bool) (x : ℝ) : ℝ := if b then x else -x
private theorem dir_dir (b : Bool) (x : ℝ) : dir b (dir b x)=x := by cases b <;> simp [dir]
private theorem dir_cont (b : Bool) : Continuous (dir b) := by cases b; exact continuous_neg; exact continuous_id
private def pos (b : Bool) (t : I) := dir b (d+1+t.val)
private theorem pos_zero (b : Bool) : pos d b 0=ArcMarkedBanks.height d b := by
  cases b <;> simp [pos,dir,ArcMarkedBanks.height]; ring
include emb in
private theorem pos_away (z : Circle) (b : Bool) (t : I) : j (z,pos d b t)∈AnnularCut.Compact.body j d := by
  rintro ⟨p,h,e⟩
  have within:=h.2
  rw [congrArg Prod.snd (emb.injective e)] at within
  have nn:=t.property.1
  cases b <;> simp only [pos,dir,ite_false,Bool.false_eq_true,ite_true] at within <;> rcases within with ⟨lo,hi⟩ <;> linarith
private def chart (b : Bool) : C(ClosedAnnulus,AnnularCut.Compact.body j d) :=
  ⟨fun x=>⟨j (x.2,pos d b x.1),pos_away j emb d x.2 b x.1⟩,(j.continuous.comp
    (continuous_snd.prodMk ((dir_cont b).comp (continuous_const.add (continuous_subtype_val.comp continuous_fst))))).subtype_mk _⟩
include hd in
private theorem innermost (z : Circle) (s : ℝ) (b : Bool) (hz : j (z,s)∈AnnularCut.Compact.body j d)
    (h : 0<dir b s) : d+1≤dir b s := by
  by_contra! bad
  apply hz ⟨(z,s),⟨mem_univ _,?_⟩,rfl⟩
  cases b <;> simp [dir] at h bad <;> exact ⟨by linarith,by linarith⟩

include hd in
private theorem chart_open (b : Bool) : IsOpen (outerBand (chart j emb d b)) := by
  let U : Set ℝ := (dir b) ⁻¹' Ioo 0 (d+2)
  have eqn : outerBand (chart j emb d b) = Subtype.val ⁻¹' (j '' (univ ×ˢ U)) := by
    ext y; constructor
    · rintro ⟨⟨t,z⟩,hn,rfl⟩
      refine ⟨(z,pos d b t),⟨mem_univ _,?_⟩,rfl⟩
      change 0<dir b (dir b (d+1+t.val)) ∧ dir b (dir b (d+1+t.val))<d+2
      rw [dir_dir]
      have ht : (t:ℝ)<1 := lt_of_le_of_ne t.2.2 (fun h=>hn (Subtype.ext h))
      exact ⟨by linarith [t.2.1],by linarith⟩
    · rintro ⟨⟨z,s⟩,hs,es⟩
      have hU : 0<dir b s ∧ dir b s<d+2 := hs.2
      have body : j (z,s)∈AnnularCut.Compact.body j d := es ▸ y.property
      have lower:=innermost j d hd z s b body hU.1
      let t : I:=⟨dir b s-(d+1),by constructor <;> linarith [hU.2]⟩
      refine ⟨(t,z),fun ht=>(show (t:ℝ)<1 by dsimp [t]; linarith [hU.2]).ne (congrArg Subtype.val ht),?_⟩
      apply Subtype.ext
      change j (z,dir b (d+1+(dir b s-(d+1))))=y.val
      rw [show d+1+(dir b s-(d+1))=dir b s by ring,dir_dir,es]
  rw [eqn]
  exact (emb.isOpenMap _ (isOpen_univ.prod (isOpen_Ioo.preimage (dir_cont b)))).preimage continuous_subtype_val

/-- The closed collar annuli at the exact two cut heights of an arbitrary
annular chart, with their original angular coordinates. -/
def nativeCollars : Collars (bankCircle j emb d) where
  chart := chart j emb d
  embedded b := ((chart j emb d b).continuous.isClosedEmbedding (by
    rintro ⟨t,z⟩ ⟨u,w⟩ h
    have k:=emb.injective (congrArg Subtype.val h)
    have s : pos d b t=pos d b u := congrArg Prod.snd k
    refine Prod.ext (Subtype.ext ?_) (congrArg Prod.fst k)
    cases b <;> simp [pos,dir] at s <;> linarith)).isEmbedding
  opens:=chart_open j emb d hd
  disjoint:=by
    apply Set.disjoint_left.mpr
    rintro x ⟨⟨t,z⟩,rfl⟩ ⟨⟨u,w⟩,h⟩
    have k:=emb.injective (congrArg Subtype.val h)
    have s : pos d true u=pos d false t:=congrArg Prod.snd k
    simp [pos,dir] at s
    linarith [t.2.1,u.2.1]
  boundary b z:=by apply Subtype.ext; exact congrArg (fun t=>j (z,t)) (pos_zero d b)

variable {Y : Type} [TopologicalSpace Y] {p : Bool→C(Circle,X)} {q : Bool→C(Circle,Y)}

/-- Transport the collars through an unmarked pair homeomorphism, allowing
independent changes of the angular coordinates on the two components. -/
def Collars.transport (c : Collars p) (e : X≃ₜY) (u : Bool→Circle≃ₜCircle)
    (matchBanks : ∀ b z,e (p b (u b z))=q b z) : Collars q := by
  let a (b : Bool):=(Homeomorph.refl I).prodCongr (u b)
  let k (b : Bool) : C(ClosedAnnulus,Y):=(e:C(X,Y)).comp ((c.chart b).comp (a b:C(ClosedAnnulus,ClosedAnnulus)))
  have rng (b : Bool) : range (k b)=e '' range (c.chart b) := by
    change range (e ∘ (c.chart b) ∘ (a b))=_
    rw [Set.range_comp e,(a b).surjective.range_comp]
  refine ⟨k,fun b=>e.isEmbedding.comp ((c.embedded b).comp (a b).isEmbedding),?_,?_,fun b z=>(congrArg e (c.boundary b (u b z))).trans (matchBanks b z)⟩
  · intro b
    have eqn : outerBand (k b)=e '' outerBand (c.chart b) := by
      ext y; constructor
      · rintro ⟨v,h,rfl⟩
        exact ⟨c.chart b (a b v),⟨a b v,h,rfl⟩,rfl⟩
      · rintro ⟨_,⟨v,h,rfl⟩,rfl⟩
        refine ⟨(a b).symm v,h,?_⟩
        change e (c.chart b (a b ((a b).symm v)))=_
        rw [Homeomorph.apply_symm_apply]
    rw [eqn]
    exact e.isOpenMap _ (c.opens _)
  · rw [rng,rng]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eqn⟩
    exact Set.disjoint_left.mp c.disjoint hx (e.injective eqn ▸ hy)

theorem classify_with_reversal {g : ℕ} (hg : 0<g) (trans : SurfaceGenerators.ImageTransitive (closedSurface g hg))
    (unmarked : Unparametrized (closedSurface g hg)) (rev : ModelReversal) :
    BoundaryClassification (closedSurface g hg) := by
  intro j emb d hd conn
  obtain ⟨r,e,raw⟩:=unmarked j emb d hd conn
  let c:=bankCircle j emb d
  let a (b : Bool):=(e.symm:C(Page (2*r+1),AnnularCut.Compact.body j d)).comp (model r b)
  let u (b : Bool):=parametrization (a b) (c b) (e.symm.isEmbedding.comp (model_embedded r b))
    (bank_embedded j emb d b) (raw b)
  have ue (b : Bool) (z : Circle) : c b (u b z)=e.symm (model r b z):=parametrization_apply .. 
  obtain ⟨f,hf⟩:=readout hg trans (AnnularCut.core j) (emb.isEmbedding.comp (isEmbedding_prodMkLeft (0:ℝ))) conn.isConnected
  let Q: C(Page (2*r+1),Circle):=(f.restrict (AnnularCut.Compact.body j d)).comp (e.symm:C(Page (2*r+1),AnnularCut.Compact.body j d))
  have comp (b : Bool) : signedDegree (Q.comp (model r b))=signedDegree (u b:C(_,_)) := by
    have eqn : ((f.restrict _).comp (c b)).comp (u b:C(_,_))=Q.comp (model r b) := by
      apply ContinuousMap.ext; intro z; exact congrArg (f.restrict _) (ue b z)
    rw [←eqn]
    apply degree_congr
    have H := (read_bank j emb d f hf b).compContinuousMap (u b : C(Circle,Circle))
    rw [ContinuousMap.id_comp] at H
    exact ⟨H⟩
  letI := PerimeterArcs.page_t2 (2*r+1)
  let P:= (nativeCollars j emb d hd).transport e u (fun b z=>(congrArg e (ue b z)).trans (e.apply_symm_apply _))
  obtain ⟨φ,hφ⟩:=extend_paired P (rev r) u ((comp false).symm.trans ((model_degrees r Q).trans (comp true)))
  let E:=e.trans φ
  have along (b : Bool) (z : Circle) : E (c b z)=model r b z := by
    obtain ⟨w,rfl⟩:=(u b).surjective z
    change φ (e (c b (u b w)))=_
    rw [ue,Homeomorph.apply_symm_apply,hφ]
  refine ⟨r,E,⟨.id _,rfl,rfl,fun t=>(along false (Cutoff.turn t)).trans (negative r t)⟩,
    ⟨.id _,rfl,rfl,fun t=>(along true (Cutoff.turn t)).trans (SurfaceBanks.positive r t)⟩,?_⟩
  intro p
  rw [model_boundary,←body_boundary j emb d hd]
  constructor
  · rintro ⟨b,z,h⟩; exact ⟨b,z,E.injective ((along b z).trans h)⟩
  · rintro ⟨b,z,rfl⟩; exact ⟨b,z,(along b z).symm⟩

end EmbeddedSurfaces.Geometry.SurfaceBanks
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.nativeCollars
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.classify_with_reversal
