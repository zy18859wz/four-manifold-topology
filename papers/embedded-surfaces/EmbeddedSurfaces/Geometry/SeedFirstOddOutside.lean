import EmbeddedSurfaces.Geometry.SeedFirstOddAnnulus

/-! A path around the new annulus in the upper physical page. Its two
lifts in the page square meet on the identified pair of last ports. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace EmbeddedSurfaces.Geometry.Seed.FirstOddStrip
open ProductMarking PageBoundary HeightBall PolygonTransport FirstOddCut
attribute [local irreducible] ProductMarking.actual Seed.surface Seed.level
variable (r : ℕ)
local notation "g" => (2*r+1)
private theorem pbank (v : Bool) : width r < |FirstOddCut.offset r (bank r v).val| :=
  (width_props r).2.2 _ (mem_iUnion.mpr ⟨PageGaps.lastDisk r,mem_iUnion.mpr ⟨v,_,rfl⟩⟩)

private theorem off (z : Square) (h : width r ≤ |FirstOddCut.offset r z.val|) :
    quotient g z∉pageStrip r := by
  rintro ⟨w,hw,e⟩
  rcases Quotient.exact e with he|⟨i,b,u,he,_⟩
  · exact h.not_gt (he ▸ hw)
  · exact ((width_props r).2.2 w (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨b,u,he.symm⟩⟩)).not_gt hw

private theorem along (q w : Square)
    (h : (FirstOddCut.offset r q.val ≤ -width r ∧ FirstOddCut.offset r w.val ≤ -width r) ∨
      (width r ≤ FirstOddCut.offset r q.val ∧ width r ≤ FirstOddCut.offset r w.val)) :
    JoinedIn (pageStrip r)ᶜ (quotient g q) (quotient g w) := by
  refine ⟨(FirstChords.segment q w).map (quotient g).continuous,fun t => off r _ ?_⟩
  have e : FirstOddCut.offset r (FirstChords.segment q w t).val=
      (1-t.val)*FirstOddCut.offset r q.val + t.val*FirstOddCut.offset r w.val := by
    change FirstOddCut.offset r (AffineMap.lineMap q.val w.val t.val)=_
    rw [AffineMap.lineMap_apply_module]; unfold FirstOddCut.offset
    change (1-t.val)*q.val.1+t.val*w.val.1-(((1-t.val)*q.val.2+t.val*w.val.2+1)/2)*(OddAccess.tip r).val.1=_
    ring
  rw [e,le_abs]
  rcases h with ⟨hq,hw⟩|⟨hq,hw⟩
  · right; linarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr t.property.2),mul_le_mul_of_nonneg_left hw t.property.1]
  · left; linarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr t.property.2),mul_le_mul_of_nonneg_left hw t.property.1]

private theorem parameter_one : parameter r 1=(0,1) := by
  have h:=parameter_spec r 1
  rw [OddDiskTurn.base] at h
  have k : coords r (Horizontal.upper g (south g))=(south g,1) := (actual g).apply_symm_apply _
  rw [k] at h
  have x:=congrArg Prod.fst h
  have y:=congrArg (fun p : Page g×unitInterval => p.2) h
  exact Prod.ext (OddAccess.injective r (x.trans (OddAccess.beta r).source.symm)) y

private theorem end_at (s : unitInterval) : annulus r (1,s)=Horizontal.upper g (quotient g (translated r 0 s)) := by
  apply (surfaceEquiv g).injective
  apply Subtype.ext
  change coords r (annulus r (1,s))=_
  rw [annulus_coords,parameter_one]
  exact ((actual g).apply_symm_apply _).symm

theorem outside : JoinedIn (annulus r '' {p : Circle×unitInterval | 0<p.2 ∧ p.2<1})ᶜ
    (annulus r (1,1)) (annulus r (1,0)) := by
  have neg:= (banks_opposite r).1
  have pos:= (banks_opposite r).2
  have n:=pbank r false
  have p:=pbank r true
  rw [abs_of_neg neg] at n; rw [abs_of_pos pos] at p
  have a:=along r (translated r 0 1) (bank r true) (Or.inr ⟨by rw [translated_offset]; norm_num [shift],p.le⟩)
  have b:=along r (bank r false) (translated r 0 0) (Or.inl ⟨by linarith,by rw [translated_offset]; norm_num [shift]⟩)
  have same : quotient g (bank r false)=quotient g (bank r true) := identified _ false _
  rw [← same] at a
  rw [end_at,end_at,middle_image]
  refine ((a.trans b).map (Horizontal.upper g).continuous.continuousOn).mono ?_
  rintro _ ⟨x,hx,rfl⟩
  have e : coords r (Horizontal.upper g x)=(x,1) := (actual g).apply_symm_apply _
  exact fun bad => hx (by change (coords r (Horizontal.upper g x)).1∈pageStrip r at bad; rwa [e] at bad)
end EmbeddedSurfaces.Geometry.Seed.FirstOddStrip
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstOddStrip.outside
