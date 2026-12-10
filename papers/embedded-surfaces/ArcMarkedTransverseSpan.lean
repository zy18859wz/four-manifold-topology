import ArcMarkedCircularInterval
import ArcMarkedLevelCut
import ArcMarkedStrip

/-! Cross a narrowed collar on the very circle whose free class is to be recovered.
The rest of this embedded circle supplies the outer piece of the proper spanning arc. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open Labels RimIncidence
variable {S : ClosedOriented 2} (A : Site S) (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)

private theorem free_ext {X : Type} [TopologicalSpace X] {x y : X} (h : x=y)
    (p : Path x x) (q : Path y y) (e : ∀t,p t=q t) : freeClass (.mk p)=freeClass (.mk q) := by
  subst y
  rw [show p=q from Path.ext (funext e)]

/-- A positive transverse hit of a parametrized embedded circle produces a proper
embedded arc between the two native bank points at angle one. The radial
return circuit retains the free homotopy class of the whole original circle. -/
theorem proper_positive_bounded (cap : ℝ) (hcap : 0<cap) (f : C(Circle,S.carrier)) (embedded : IsEmbedding f)
    (u : I) (left : 0<(u:ℝ)) (right : (u:ℝ)<1)
    (hit : ∀t,traversal f t∈range (AnnularCut.core A.cylinder) ↔ t=u)
    {v : ℝ} (sm : ContDiffAt ℝ 1 (A.height (traversal f)) (u:ℝ))
    (der : HasDerivAt (A.height (traversal f)) v (u:ℝ)) (vp : 0<v) :
    ∃ (r : ℝ) (hr : 0<r),r≤cap ∧ let B:=A.scale r hr
      ∃ s : Path (bank B false) (bank B true), IsEmbedding s ∧
        (∀t:I, 0<(t:ℝ) → (t:ℝ)<1 → (s t).val∉AnnularCut.removed B.cylinder (B.cutoff.d+1)) ∧
        let con:=(show IsPathConnected (range (AnnularCut.core B.cylinder))ᶜ from (A.scale_core r hr).symm ▸ conn)
        freeClass (.mk (traversal f))=freeClass (toPathClass (circuit B con (openSpan B con s))) := by
  obtain ⟨r,hr,bound,i,j,θ,φ,lo,iu,uj,hi,neg,pos,inA,out⟩:=level_cut_bounded A (traversal f) u cap hcap left right hit sm der vp
  let B:=A.scale r hr
  let R:=2*(A.cutoff.d+1)
  have con : IsPathConnected (range (AnnularCut.core B.cylinder))ᶜ := (A.scale_core r hr).symm ▸ conn
  let m:=((traversal f).subpath i j).cast neg pos
  let a:=(outer f i j).symm.cast neg pos
  have inj : Injective a := (outer_embedded f embedded lo (iu.trans uj) hi).injective.comp unitInterval.symm_bijective.injective
  have hm (t:I) : m t∈range B.cylinder := by
    have h : m t∈range ((traversal f).subpath i j) :=mem_range_self t
    rw [Path.range_subpath_of_le _ _ _ (iu.trans uj).le] at h
    obtain ⟨b,hb,e⟩:=h
    exact e ▸ inA b hb
  have off (t:I) : a t∉B.cylinder '' (univ ×ˢ Ioo (-R) R) := by
    obtain ⟨b,hb,e⟩:=outer_image f i j (unitInterval.symm t)
    change outer f i j (unitInterval.symm t)∉_
    rw [←e]
    exact out b (hb.elim (fun h=>Or.inr h.1) (fun h=>Or.inl h.2))
  obtain ⟨s,emb,inter,cls⟩:=Strip.extend B con (show B.cutoff.d+1<R by change A.cutoff.d+1<2*(A.cutoff.d+1);linarith [A.cutoff.hd]) m a hm inj off
  refine ⟨r,hr,bound,s,emb,inter,(outer_word f i j).trans ((free_ext neg.symm _ _ ?_).trans cls)⟩
  intro t
  simp only [Path.trans_apply]
  split
  · rfl
  · simp only [a,Path.symm_apply,Path.cast_coe,Function.comp_apply,unitInterval.symm_symm]


theorem proper_positive (f : C(Circle,S.carrier)) (embedded : IsEmbedding f)
    (u : I) (left : 0<(u:ℝ)) (right : (u:ℝ)<1)
    (hit : ∀t,traversal f t∈range (AnnularCut.core A.cylinder) ↔ t=u)
    {v : ℝ} (sm : ContDiffAt ℝ 1 (A.height (traversal f)) (u:ℝ))
    (der : HasDerivAt (A.height (traversal f)) v (u:ℝ)) (vp : 0<v) :
    ∃ (r : ℝ) (hr : 0<r),let B:=A.scale r hr
      ∃ s : Path (bank B false) (bank B true), IsEmbedding s ∧
        (∀t:I, 0<(t:ℝ) → (t:ℝ)<1 → (s t).val∉AnnularCut.removed B.cylinder (B.cutoff.d+1)) ∧
        let con:=(show IsPathConnected (range (AnnularCut.core B.cylinder))ᶜ from (A.scale_core r hr).symm ▸ conn)
        freeClass (.mk (traversal f))=freeClass (toPathClass (circuit B con (openSpan B con s))) := by
  obtain ⟨r,hr,_,s⟩:=proper_positive_bounded A conn 1 zero_lt_one f embedded u left right hit sm der vp
  exact ⟨r,hr,s⟩

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.proper_positive

#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.proper_positive_bounded
