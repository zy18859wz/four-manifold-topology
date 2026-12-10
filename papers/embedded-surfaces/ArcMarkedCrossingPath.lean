import ArcMarkedCompactComparison
import EmbeddedSurfaces.Geometry.RimTransverseLoop

/-! Extract a compact bank-to-bank path from an actual once-crossing
itinerary. The annular crossing can carry an integer winding, absorbed
in the cut path rather than dropped when the crossing is straightened. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open RimIncidence RoofStep Labels
variable {S : ClosedOriented 2} (A : Site S) (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
local notation "P" => A.nativeCover conn
local notation "inc" => AnnularCut.Compact.inclusion A.cylinder A.cutoff.d
local notation "ret" => AnnularCut.Compact.retract A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le
local notation "wide" => AnnularCut.thick_connected A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le conn

/-- An open cut path between compact bank points has a compact path
in the same endpoint-fixed homotopy class in the open cut. -/
theorem compact_path {x y : compactCut A} (u : Arrow ((inc) x) ((inc) y)) :
    ∃ a : Path x y,(.mk a : Arrow _ _).map (inc)=u := by
  let R:=AnnularCut.Compact.equivalence A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le
  let p:=_root_.Quotient.out u
  let l:=(p.map (ret).continuous).cast
    (AnnularCut.Compact.retract_fixed A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le x).symm
    (AnnularCut.Compact.retract_fixed A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le y).symm
  let v:=(.mk l : Arrow _ _).map (inc)
  obtain ⟨t,ht⟩:=(loopEquiv R.symm x).surjective (toLoop (u ▷ v.symm))
  have e : (toPathClass t).map (inc)=u ▷ v.symm := congrArg toPathClass ht
  let q:=toPathClass t ▷ .mk l
  refine ⟨_root_.Quotient.out q,?_⟩
  rw [show (Path.Homotopic.Quotient.mk (_root_.Quotient.out q):Arrow _ _)=q from _root_.Quotient.out_eq _]
  change (toPathClass t ▷ Path.Homotopic.Quotient.mk l).map (inc)=u
  rw [map_trans,e]
  change (u ▷ v.symm) ▷ v=u
  simp [Path.Homotopic.Quotient.trans_assoc]

/-- The change in bank access retains the integer winding of the annular path. -/
theorem realize_change (v : (P).CenterGroup) :
    ∃ a : Path (bank A false) (bank A true),bankChange A conn (openSpan A conn a)=v := by
  let w : Arrow ((inc) (bank A false)) ((inc) (bank A true)):=toPathClass v ▷ (P).leftPath () true
  obtain ⟨a,ha⟩:=compact_path A w
  refine ⟨a,?_⟩
  apply toPathClass_injective
  change (.mk a : Arrow _ _).map (inc) ▷ ((P).leftPath () true).symm=toPathClass v
  rw [ha]
  simp [w,Path.Homotopic.Quotient.trans_assoc]

private theorem crossing_class (a : Span A conn) :
    (P).fromU (bankChange A conn a) * (P).stableLetter () true=(circuit A conn a)⁻¹ := by
  letI : PathConnectedSpace ↥((AnnularCut.removed A.cylinder A.cutoff.d)ᶜ):=(P).connU
  have neg : (P).leftPath () false=.refl (P).center:=Transport.normalizedPathClass_self _
  apply toPathClass_injective
  rw [toPathClass_mul]
  change (Path.Homotopic.Quotient.refl A.nativeBank ▷ ((.mk a ▷ ((P).leftPath () true).symm).map (into (P).U)) ▷
    (Path.Homotopic.Quotient.refl A.nativeBank).symm) ▷
    ((((P).leftPath () true).map (into (P).U) ▷ (((P).rightPath () true).map (into ((P).V ()))).symm) ▷
      (((P).leftPath () false).map (into (P).U) ▷ (((P).rightPath () false).map (into ((P).V ()))).symm).symm)=_
  rw [neg]
  change _=(radial A conn ▷ ((.mk a : Arrow _ _).map (into (P).U)).symm).symm
  have erase {Z : Type} [TopologicalSpace Z] {x y z : Z} (s : Arrow x y) (k : Arrow y z) :
      s.symm ▷ (Path.Homotopic.Quotient.refl x ▷ (s ▷ k))=k := by
    rw [Path.Homotopic.Quotient.refl_trans,←Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]
  simp [radial,rev_trans,map_rev,map_trans,Path.Homotopic.Quotient.trans_assoc]
  apply congrArg (fun t : Arrow (tip A conn).val A.nativeBank=>((.mk a : Arrow _ _).map (into (P).U)) ▷ t)
  exact erase (((P).leftPath () true).map (into (P).U))
    ((((P).rightPath () true).map (into ((P).V ()))).symm ▷ ((P).rightPath () false).map (into ((P).V ())))

theorem crossing_path {z : S.carrier} (u : Path A.nativeBank z)
    (x : (P).E () false) (y : (P).E () true) (a : Path z x.val) (m : Path x.val y.val) (b : Path y.val z)
    (hu : ∀ t,u t∈(P).U) (ha : ∀ t,a t∈(P).U) (hm : ∀ t,m t∈(P).V ()) (hb : ∀ t,b t∈(P).U) :
    ∃ s : Path (bank A false) (bank A true),
      freeClass (.mk ((a.trans m).trans b))=freeClass (toPathClass (circuit A conn (openSpan A conn s))) := by
  have keeps {z x w : S.carrier} {d : Path z x} {e : Path x w}
      (h : ∀t,d t∈(P).U) (k : ∀t,e t∈(P).U) (t) : d.trans e t∈(P).U := by
    rw [Path.trans_apply];split_ifs <;> first | apply h | apply k
  obtain ⟨v,w,word⟩:=AnnularCutCrossing.crossing (P) rfl
    (AnnularCut.bank_isomorphisms A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le wide false).2
    x y (u.trans a) m (b.trans u.symm) (keeps hu ha) hm (keeps hb (fun t=>hu (unitInterval.symm t)))
  obtain ⟨s,hs⟩:=realize_change A conn (v⁻¹*w⁻¹)
  let c:=circuit A conn (openSpan A conn s)
  have hs':=crossing_class A conn (openSpan A conn s)
  rw [hs,map_mul,map_inv,map_inv] at hs'
  have eqn : toLoop (.mk (((u.trans a).trans m).trans (b.trans u.symm)))=MulAut.conj ((P).fromU v) c := by
    rw [word,MulAut.conj_apply]
    change _=_*c*_⁻¹
    have k : c=(((P).fromU v)⁻¹*((P).fromU w)⁻¹*(P).stableLetter () true)⁻¹ := by
      change _=c⁻¹ at hs'
      rw [hs',inv_inv]
    rw [k];group
  refine ⟨s,?_⟩
  have old:=freeClass_whisker (.mk u) (.mk ((a.trans m).trans b))
  rw [←old]
  have same : (.mk u : Arrow _ _) ▷ .mk ((a.trans m).trans b) ▷ (.mk u : Arrow _ _).symm=
      toPathClass (toLoop (.mk (((u.trans a).trans m).trans (b.trans u.symm)))) := by
    simp [Path.Homotopic.Quotient.trans_assoc]
  rw [same,eqn];exact freeClass_conj _ c

/-- After narrowing the physical collar, the actual original loop has
the radial-return free class for a path entirely in the compact cut. -/
theorem fit_crossing {z : S.carrier} (θ φ : Circle) (t v : ℝ) (neg : t<0) (pos : 0<v)
    (a : Path z (A.cylinder (θ,t))) (m : Path (A.cylinder (θ,t)) (A.cylinder (φ,v))) (b : Path (A.cylinder (φ,v)) z)
    (ha : ∀ k,a k∉range (AnnularCut.core A.cylinder)) (hm : ∀ k,m k∈range A.cylinder)
    (hb : ∀ k,b k∉range (AnnularCut.core A.cylinder)) :
    ∃ (r : ℝ) (hr : 0<r),let B:=A.scale r hr
      ∃ s : Path (bank B false) (bank B true),let con:=(show IsPathConnected (range (AnnularCut.core B.cylinder))ᶜ from (A.scale_core r hr).symm ▸ conn)
        freeClass (.mk ((a.trans m).trans b))=freeClass (toPathClass (circuit B con (openSpan B con s))) := by
  obtain ⟨r,hr,emb,w,x,y,left,mid,right,lead,off⟩:=A.fit_paths conn z θ φ t v neg pos a m b ha hm hb
  let B:=A.scale r hr
  have con : IsPathConnected (range (AnnularCut.core B.cylinder))ᶜ := by rw [A.scale_core];exact conn
  exact ⟨r,hr,crossing_path B con lead ⟨_,x⟩ ⟨_,y⟩ a m b off left mid right⟩

/-- Geometric input at the only hit: the height derivative is positive.
No three-path decomposition, cutoff avoidance, adapted HNN letter,
free-class match, or compact path is supplied. -/
theorem transverse {z : S.carrier} (γ : Path z z) (u : I) (left : 0<(u:ℝ)) (right : (u:ℝ)<1)
    (hit : ∀ t, γ t∈range (AnnularCut.core A.cylinder) ↔ t=u)
    {v : ℝ} (deriv : HasDerivAt (A.height γ) v (u:ℝ)) (pos : 0<v) :
    ∃ (r : ℝ) (hr : 0<r),let B:=A.scale r hr
      ∃ s : Path (bank B false) (bank B true),let con:=(show IsPathConnected (range (AnnularCut.core B.cylinder))ᶜ from (A.scale_core r hr).symm ▸ conn)
        freeClass (.mk γ)=freeClass (toPathClass (circuit B con (openSpan B con s))) := by
  obtain ⟨i,j,_,_,neg,plus,hL,hM,hR,decomp⟩:=A.transverse_segments γ u left right hit deriv pos
  obtain ⟨⟨θ,t⟩,e⟩ : γ i∈range A.cylinder := (γ.subpath i j).source ▸ hM 0
  obtain ⟨⟨φ,k⟩,f⟩ : γ j∈range A.cylinder := (γ.subpath i j).target ▸ hM 1
  have coord (s : I) (θ₀ : Circle) (h : ℝ) (eqn : A.cylinder (θ₀,h)=γ s) : A.height γ s=h := by
    unfold Site.height
    rw [γ.extend_extends',←eqn]
    exact congrArg Prod.snd (A.annulus.right_inv (A.full ▸ Set.mem_univ (θ₀,h)))
  let l:=(γ.subpath 0 i).cast γ.source.symm e
  let m:=(γ.subpath i j).cast e f
  let b:=(γ.subpath j 1).cast f γ.target.symm
  obtain ⟨r,hr,s,h⟩:=fit_crossing A conn θ φ t k (coord i θ t e ▸ neg) (coord j φ k f ▸ plus) l m b hL hM hR
  refine ⟨r,hr,s,?_⟩
  have same : ((l.trans m).trans b).Homotopic γ := by
    have d:=decomp.pathCast γ.source.symm γ.target.symm
    rw [Path.subpath_zero_one] at d
    exact d
  exact (congrArg freeClass (Path.Homotopic.Quotient.eq.mpr same)).symm.trans h

private theorem reverse_free {X : Type} [TopologicalSpace X] {x y : X}
    (p : Loops X x) (q : Loops X y) (h : freeClass (toPathClass p)=freeClass (toPathClass q)) :
    freeClass (toPathClass p⁻¹)=freeClass (toPathClass q⁻¹) := by
  obtain ⟨b,rfl⟩:=free_transport p q h
  rw [←map_inv]
  exact freeClass_whisker (.mk b) (toPathClass q⁻¹)

/-- Both orientations of a transverse hit give the unoriented free-loop
comparison. The path is selected only after the sign of the turn is known. -/
theorem transverse_signed {z : S.carrier} (γ : Path z z) (u : I) (left : 0<(u:ℝ)) (right : (u:ℝ)<1)
    (hit : ∀ t, γ t∈range (AnnularCut.core A.cylinder) ↔ t=u)
    {v : ℝ} (deriv : HasDerivAt (A.height γ) v (u:ℝ)) (nonzero : v≠0) :
    ∃ (r : ℝ) (hr : 0<r),let B:=A.scale r hr
      ∃ s : Path (bank B false) (bank B true),
        let con:=(show IsPathConnected (range (AnnularCut.core B.cylinder))ᶜ from (A.scale_core r hr).symm ▸ conn)
        let w:=circuit B con (openSpan B con s)
        freeClass (.mk γ)=freeClass (toPathClass w) ∨ freeClass (.mk γ)=freeClass (toPathClass w⁻¹) := by
  rcases lt_or_gt_of_ne nonzero with neg|pos
  · let u':=unitInterval.symm u
    have lt : 0<(u':ℝ) := by change 0<1-(u:ℝ);linarith
    have gt : (u':ℝ)<1 := by change 1-(u:ℝ)<1;linarith
    have he (t : I) : γ.symm t∈range (AnnularCut.core A.cylinder) ↔ t=u' := by
      change γ (unitInterval.symm t)∈_ ↔ t=unitInterval.symm u
      rw [hit]
      exact ⟨fun h=>(unitInterval.symm_symm t).symm.trans (congrArg unitInterval.symm h),
        fun h=>h ▸ unitInterval.symm_symm u⟩
    have point : 1-(u':ℝ)=(u:ℝ) := by change 1-(1-(u:ℝ))=(u:ℝ);ring
    have f : HasDerivAt (fun x : ℝ=>1-x) (-1) (u':ℝ) := by
      exact (hasDerivAt_id' (u':ℝ)).const_sub 1
    have d : HasDerivAt (A.height γ.symm) (-v) (u':ℝ) := by
      have eqn : A.height γ.symm=(A.height γ) ∘ (fun x : ℝ=>1-x) := by
        funext t;change (A.annulus (γ.symm.extend t)).2=_;rw [γ.extend_symm_apply];rfl
      rw [eqn]
      have d₀ : HasDerivAt (A.height γ) v (1-(u':ℝ)):=point.symm ▸ deriv
      simpa using d₀.comp (u':ℝ) f
    obtain ⟨r,hr,s,h⟩:=transverse A conn γ.symm u' lt gt he d (neg_pos.mpr neg)
    refine ⟨r,hr,s,Or.inr ?_⟩
    have e:=reverse_free (toLoop (.mk γ.symm)) _ h
    simpa only [toPathClass_inv,toPathClass_toLoop,Path.Homotopic.Quotient.mk_symm,rev_rev] using e
  · obtain ⟨r,hr,s,h⟩:=transverse A conn γ u left right hit deriv pos
    exact ⟨r,hr,s,Or.inl h⟩

/-- The next site's actual positively parametrized core, including the
possibility that it traverses the first collar in the negative direction. -/
theorem next_turn (D : Site S) (u : I) (left : 0<(u:ℝ)) (right : (u:ℝ)<1)
    (hit : ∀ t, (AnnularCut.core D.cylinder) (Cutoff.turn t)∈range (AnnularCut.core A.cylinder) ↔ t=u)
    {v : ℝ} (deriv : HasDerivAt (A.height (Cutoff.turn.map (AnnularCut.core D.cylinder).continuous)) v (u:ℝ))
    (nonzero : v≠0) :
    ∃ (r : ℝ) (hr : 0<r),let B:=A.scale r hr
      ∃ s : Path (bank B false) (bank B true), let w:=(toPathClass ((winding (1:Circle)).symm (.ofAdd 1))).map (AnnularCut.core D.cylinder)
        let con:=(show IsPathConnected (range (AnnularCut.core B.cylinder))ᶜ from (A.scale_core r hr).symm ▸ conn)
        let c:=circuit B con (openSpan B con s)
        freeClass w=freeClass (toPathClass c) ∨ freeClass w=freeClass (toPathClass c⁻¹) := by
  obtain ⟨r,hr,s,h⟩:=transverse_signed A conn (Cutoff.turn.map (AnnularCut.core D.cylinder).continuous) u left right hit deriv nonzero
  refine ⟨r,hr,s,?_⟩
  dsimp only
  rw [show ((winding (1:Circle)).symm (.ofAdd 1))=toLoop (.mk Cutoff.turn) from
    ((winding (1:Circle)).symm_apply_eq).mpr Cutoff.winding_turn.symm]
  exact h

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.compact_path
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.realize_change
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.crossing_path
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.fit_crossing
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.transverse
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.transverse_signed
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.next_turn
