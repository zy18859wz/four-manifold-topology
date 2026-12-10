import ArcMarkedStrip
import ArcMarkedCircularInterval
import ArcMarkedTopologicalLevels

/-! Either traversal direction through a topological collar gives a proper
embedded return arc, retaining the original unoriented free class. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open RimIncidence Labels
private theorem cyclic {X : Type} [TopologicalSpace X] {x y:X} (p:Arrow x y) (q:Arrow y x) :
    freeClass (p ▷ q)=freeClass (q ▷ p) := by
  rw [←freeClass_whisker p (q ▷ p)]
  simp [Path.Homotopic.Quotient.trans_assoc]

private theorem inv_free {X : Type} [TopologicalSpace X] {x y : X}
    (p : Loops X x) (q : Loops X y) (eqn : freeClass (toPathClass p)=freeClass (toPathClass q)) :
    freeClass (toPathClass p⁻¹)=freeClass (toPathClass q⁻¹) := by
  obtain ⟨b,rfl⟩:=free_transport p q eqn
  rw [←map_inv];exact freeClass_whisker (.mk b) (toPathClass q⁻¹)

variable {S : ClosedOriented 2} (A : Site S) (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
private theorem positive_return {R : ℝ} (wide : A.cutoff.d+1<R) {x y:S.carrier} {θ φ : Circle}
    (e : A.cylinder (θ,-R)=x) (f : A.cylinder (φ,R)=y) (m : Path x y) (b : Path y x)
    (hm : ∀t,m t∈range A.cylinder) (off : ∀t, b t∉A.cylinder '' (univ ×ˢ Ioo (-R) R)) (emb : Injective b) :
    ∃ a : Path (bank A false) (bank A true), IsEmbedding a ∧
      (∀ t:I, 0<(t:ℝ)→(t:ℝ)<1→(a t).val∉AnnularCut.removed A.cylinder (A.cutoff.d+1)) ∧
      freeClass (.mk (m.trans b))=freeClass (toPathClass (circuit A conn (openSpan A conn a))) := by
  subst x;subst y
  obtain ⟨a,em,inn,cls⟩:=Strip.extend A conn wide m b.symm hm (emb.comp unitInterval.symm_bijective.injective)
    (fun t=> off (unitInterval.symm t))
  exact ⟨a,em,inn,by simpa using cls⟩

theorem spanning_at_hit (f : C(Circle,S.carrier)) (emb : IsEmbedding f) (u:I) (lu : 0<(u:ℝ)) (ur : (u:ℝ)<1)
    (hit : ∀t,traversal f t∈range (AnnularCut.core A.cylinder) ↔ t=u)
    (parallels : ∀h:ℝ,∃ t z,traversal f t=A.cylinder (z,h)) (cap : ℝ) (hp : 0<cap) :
    ∃ (r : ℝ) (hr : 0<r),r≤cap ∧ let B:=A.scale r hr
      ∃ s : Path (bank B false) (bank B true), IsEmbedding s ∧
        (∀t:I, 0<(t:ℝ) → (t:ℝ)<1 → (s t).val∉AnnularCut.removed B.cylinder (B.cutoff.d+1)) ∧
        let con:=(show IsPathConnected (range (AnnularCut.core B.cylinder))ᶜ from (A.scale_core r hr).symm ▸ conn)
        let c:=circuit B con (openSpan B con s)
        freeClass (.mk (traversal f))=freeClass (toPathClass c) ∨ freeClass (.mk (traversal f))=freeClass (toPathClass c⁻¹) := by
  obtain ⟨r,hr,bound,i,j,θ,φ,lo,ij,hi,within,off,sign⟩:=topological_levels A (traversal f) u lu ur hit parallels cap hp
  let B:=A.scale r hr
  let R:=2*(A.cutoff.d+1)
  have wide : B.cutoff.d+1<R:=by change A.cutoff.d+1<2*(A.cutoff.d+1);linarith [A.cutoff.hd]
  have con : IsPathConnected (range (AnnularCut.core B.cylinder))ᶜ := (A.scale_core r hr).symm ▸ conn
  let m:=(traversal f).subpath i j
  let b:=outer f i j
  have inM (t:I) : m t∈range B.cylinder:=by
    have v : m t∈range m:=mem_range_self t
    rw [show range m=(traversal f) '' Icc i j from Path.range_subpath_of_le _ _ _ ij.le] at v
    obtain ⟨t',h,e⟩:=v;exact e ▸ within t' h
  have outB (t:I) : b t∉B.cylinder '' (univ ×ˢ Ioo (-R) R) := by
    obtain ⟨v,hv,e⟩:=outer_image f i j t
    exact e ▸ off v (hv.elim (fun h=>Or.inr h.1) (fun h=>Or.inl h.2))
  have simple :=(outer_embedded f emb lo ij hi).injective
  have base:=outer_word f i j
  refine ⟨r,hr,bound,?_⟩
  rcases sign with ⟨n,p⟩|⟨p,n⟩
  · obtain ⟨s,hs,inn,cls⟩:=positive_return B con wide n p m b inM outB simple
    exact ⟨s,hs,inn,Or.inl (base.trans cls)⟩
  · obtain ⟨s,hs,inn,cls⟩:=positive_return B con wide n p m.symm b.symm
      (fun t=>inM (unitInterval.symm t)) (fun t=>outB (unitInterval.symm t)) (simple.comp unitInterval.symm_bijective.injective)
    refine ⟨s,hs,inn,Or.inr (base.trans ?_)⟩
    have cf : freeClass (.mk (m.trans b).symm)=freeClass (toPathClass (circuit B con (openSpan B con s))) := by
      change freeClass ((.mk m ▷ .mk b).symm)=_
      rw [rev_trans];exact (cyclic _ _).trans cls
    have v:=inv_free (toLoop (.mk (m.trans b).symm)) _ cf
    simpa only [toPathClass_inv,toPathClass_toLoop,Path.Homotopic.Quotient.mk_symm,rev_rev] using v

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.spanning_at_hit
