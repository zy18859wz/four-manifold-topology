import ArcMarkedTransverseSpan

/-! Reverse the circle parametrization, preserving simplicity and computing
the sign in its free-loop class and its transverse height derivative. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open Labels RimIncidence
variable {S : ClosedOriented 2} (A : Site S) (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)

private theorem inverse_free {X : Type} [TopologicalSpace X] {x y : X}
    (p : Loops X x) (q : Loops X y) (h : freeClass (toPathClass p)=freeClass (toPathClass q)) :
    freeClass (toPathClass p⁻¹)=freeClass (toPathClass q⁻¹) := by
  obtain ⟨b,rfl⟩:=free_transport p q h
  rw [←map_inv]
  exact freeClass_whisker (.mk b) (toPathClass q⁻¹)

private theorem cast_free {X : Type} [TopologicalSpace X] {a b : X} (p : Path a a) (h : b=a) :
    freeClass (.mk (p.cast h h))=freeClass (.mk p) := by subst b;rfl

theorem proper_transverse_bounded (cap : ℝ) (hcap : 0<cap) (f : C(Circle,S.carrier)) (embedded : IsEmbedding f)
    (u : I) (left : 0<(u:ℝ)) (right : (u:ℝ)<1)
    (hit : ∀t,traversal f t∈range (AnnularCut.core A.cylinder) ↔ t=u)
    {v : ℝ} (sm : ContDiffAt ℝ 1 (A.height (traversal f)) (u:ℝ))
    (der : HasDerivAt (A.height (traversal f)) v (u:ℝ)) (nz : v≠0) :
    ∃ (r : ℝ) (hr : 0<r),r≤cap ∧ let B:=A.scale r hr
      ∃ s : Path (bank B false) (bank B true), IsEmbedding s ∧
        (∀t:I, 0<(t:ℝ) → (t:ℝ)<1 → (s t).val∉AnnularCut.removed B.cylinder (B.cutoff.d+1)) ∧
        let con:=(show IsPathConnected (range (AnnularCut.core B.cylinder))ᶜ from (A.scale_core r hr).symm ▸ conn)
        let c:=circuit B con (openSpan B con s)
        freeClass (.mk (traversal f))=freeClass (toPathClass c) ∨
          freeClass (.mk (traversal f))=freeClass (toPathClass c⁻¹) := by
  rcases lt_or_gt_of_ne nz with neg|pos
  · let k:=f.comp ⟨Inv.inv,continuous_inv⟩
    have k1 : k 1=f 1:=congrArg f (inv_one (G:=Circle))
    have rev (t:I) : traversal k t=traversal f (unitInterval.symm t) := by
      change f ((Circle.exp (2*Real.pi*t.val))⁻¹)=f (Circle.exp (2*Real.pi*(1-t.val)))
      rw [show 2*Real.pi*(1-t.val)=2*Real.pi+ -(2*Real.pi*t.val) from by ring,
        Circle.exp_add,Circle.exp_two_pi,Circle.exp_neg,one_mul]
    have eqn : traversal k=(traversal f).symm.cast k1 k1:=Path.ext (funext rev)
    let w:=unitInterval.symm u
    have lw : 0<(w:ℝ):=by change 0<1-(u:ℝ);linarith
    have rw' : (w:ℝ)<1:=by change 1-(u:ℝ)<1;linarith
    have whereat (t:I) : traversal k t∈range (AnnularCut.core A.cylinder) ↔ t=w := by
      rw [rev,hit];exact ⟨fun h=>(unitInterval.symm_symm t).symm.trans (congrArg unitInterval.symm h),
        fun h=>h ▸ unitInterval.symm_symm u⟩
    have point : 1-(w:ℝ)=(u:ℝ) := by change 1-(1-(u:ℝ))=(u:ℝ);ring
    have height : A.height (traversal k)=(A.height (traversal f)) ∘ (fun t:ℝ=>1-t) := by
      rw [eqn];funext t
      change (A.annulus ((traversal f).symm.extend t)).2=_
      rw [Path.extend_symm_apply];rfl
    have sm' : ContDiffAt ℝ 1 (A.height (traversal k)) (w:ℝ) := by
      rw [height]
      exact (show ContDiffAt ℝ 1 (A.height (traversal f)) (1-(w:ℝ)) from point.symm ▸ sm).comp _
        (contDiff_const.sub contDiff_id).contDiffAt
    have der' : HasDerivAt (A.height (traversal k)) (-v) (w:ℝ) := by
      rw [height]
      simpa using (show HasDerivAt (A.height (traversal f)) v (1-(w:ℝ)) from point.symm ▸ der).comp
        (w:ℝ) ((hasDerivAt_id' (w:ℝ)).const_sub 1)
    obtain ⟨r,hr,bound,s,he,inn,cls⟩:=proper_positive_bounded A conn cap hcap k (embedded.comp (Homeomorph.inv Circle).isEmbedding)
      w lw rw' whereat sm' der' (neg_pos.mpr neg)
    refine ⟨r,hr,bound,s,he,inn,Or.inr ?_⟩
    rw [eqn,cast_free] at cls
    have inv:=inverse_free (toLoop (.mk (traversal f).symm)) _ cls
    simpa only [toPathClass_inv,toPathClass_toLoop,Path.Homotopic.Quotient.mk_symm,rev_rev] using inv
  · obtain ⟨r,hr,bound,s,he,inn,cls⟩:=proper_positive_bounded A conn cap hcap f embedded u left right hit sm der pos
    exact ⟨r,hr,bound,s,he,inn,Or.inl cls⟩


theorem proper_transverse (f : C(Circle,S.carrier)) (embedded : IsEmbedding f)
    (u : I) (left : 0<(u:ℝ)) (right : (u:ℝ)<1)
    (hit : ∀t,traversal f t∈range (AnnularCut.core A.cylinder) ↔ t=u)
    {v : ℝ} (sm : ContDiffAt ℝ 1 (A.height (traversal f)) (u:ℝ))
    (der : HasDerivAt (A.height (traversal f)) v (u:ℝ)) (nz : v≠0) :
    ∃ (r : ℝ) (hr : 0<r),let B:=A.scale r hr
      ∃ s : Path (bank B false) (bank B true), IsEmbedding s ∧
        (∀t:I, 0<(t:ℝ) → (t:ℝ)<1 → (s t).val∉AnnularCut.removed B.cylinder (B.cutoff.d+1)) ∧
        let con:=(show IsPathConnected (range (AnnularCut.core B.cylinder))ᶜ from (A.scale_core r hr).symm ▸ conn)
        let c:=circuit B con (openSpan B con s)
        freeClass (.mk (traversal f))=freeClass (toPathClass c) ∨
          freeClass (.mk (traversal f))=freeClass (toPathClass c⁻¹) := by
  obtain ⟨r,hr,_,s⟩:=proper_transverse_bounded A conn 1 zero_lt_one f embedded u left right hit sm der nz
  exact ⟨r,hr,s⟩

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.proper_transverse

#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.proper_transverse_bounded
