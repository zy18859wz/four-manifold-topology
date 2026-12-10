import ArcMarkedFreeSpan
import ArcMarkedParallelClass
import ArcMarkedMeetRepresentative
import EmbeddedSurfaces.Surface.LabelBasedIsotopy

/-! The abstract geometric intersection number one suffices for the native
compact spanning arc. The two site representatives need not themselves be
in minimal position, differentiably transverse, or simultaneously placed. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open Labels RimIncidence LabelFreeLoops
variable {S : ClosedOriented 2}

private def sameFree {X:Type} [TopologicalSpace X] {x y:X} (p:Loops X x) (q:Loops X y) : Prop :=
  freeClass (toPathClass p)=freeClass (toPathClass q) ∨ freeClass (toPathClass p)=freeClass (toPathClass q⁻¹)

private theorem invert {X:Type} [TopologicalSpace X] {x y:X} (p:Loops X x) (q:Loops X y)
    (h : freeClass (toPathClass p)=freeClass (toPathClass q)) :
    freeClass (toPathClass p⁻¹)=freeClass (toPathClass q⁻¹) := by
  obtain ⟨a,rfl⟩:=free_transport p q h;rw [←map_inv];exact freeClass_whisker (.mk a) (toPathClass q⁻¹) 

private theorem combine {X:Type} [TopologicalSpace X] {x y z:X} (p:Loops X x) (q:Loops X y) (r:Loops X z)
    (h : sameFree p q) (k:sameFree q r) : sameFree p r := by
  rcases h with h|h <;> rcases k with k|k
  · exact Or.inl (h.trans k)
  · exact Or.inr (h.trans k)
  · exact Or.inr (h.trans (invert _ _ k))
  · exact Or.inl (by simpa using h.trans (invert _ _ k))

private theorem same_curve (a b : ParamCurve S) (h : a.cls=b.cls) : sameFree (toLoop a.turn) (toLoop b.turn) := by
  let :=ChartedSpace.locallyPathConnectedSpace (Euclid 2) S.carrier
  let : PathConnectedSpace S.carrier:=PathConnectedSpace.of_locallyPathConnectedSpace
  let p : BasedCurve S (a.curve 1):=⟨a,.refl _⟩
  let q : BasedCurve S (a.curve 1):=⟨b,.mk (PathConnectedSpace.somePath _ _)⟩
  have old : p.element=toLoop a.turn := by apply toPathClass_injective;simp [p,BasedCurve.element]
  have new : freeClass (toPathClass q.element)=freeClass b.turn:=freeClass_whisker q.connector b.turn
  rcases p.signed_of_same_class q h with c|c
  · obtain ⟨v,e⟩:=isConj_iff.mp c
    change MulAut.conj v p.element=q.element at e
    exact Or.inl (by rw [←old,←freeClass_conj v p.element,e];exact new)
  · obtain ⟨v,e⟩:=isConj_iff.mp c
    change MulAut.conj v p.element⁻¹=q.element at e
    have neg : freeClass (toPathClass (toLoop a.turn)⁻¹)=freeClass (toPathClass (toLoop b.turn)):=by
      rw [←old,←freeClass_conj v p.element⁻¹,e];exact new
    exact Or.inr (by simpa using invert _ _ neg)

private theorem hits_parallels (A : Site S) (f : ParamCurve S) {d : CurveClass S}
    (same : f.cls=d) (minimal : ¬MeetIn S A.coreCurve.cls d 0) (h:ℝ) :
    ∃ t z,traversal f.curve t=A.cylinder (z,h) := by
  have ex : ((parallelImage A h).val ∩ f.image.val).Nonempty:=by
    apply nonempty_iff_ne_empty.mpr
    intro empty
    exact minimal ⟨parallelImage A h,f.image,parallel_class A h,same,empty ▸ finite_empty,by rw [empty,ncard_empty]⟩
  obtain ⟨_,⟨z,rfl⟩,w,e⟩:=ex
  obtain ⟨t,rfl⟩:=turn_surjects w
  exact ⟨t,z,e⟩

/-- Any two unoriented isotopy classes of geometric intersection number
one yield the signed radial-return circuit of a genuinely proper embedded
arc on the prescribed first site, at an arbitrarily small width. -/
theorem meet_once_proper (A D : Site S) (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
    (meet : MeetOnce S A.coreCurve.cls D.coreCurve.cls) (cap : ℝ) (hp : 0<cap) :
    ∃ (r : ℝ) (hr : 0<r),r≤cap ∧ let B:=A.scale r hr
      ∃ s : Path (bank B false) (bank B true), IsEmbedding s ∧
        (∀t:I, 0<(t:ℝ) → (t:ℝ)<1 → (s t).val∉AnnularCut.removed B.cylinder (B.cutoff.d+1)) ∧
        let con:=(show IsPathConnected (range (AnnularCut.core B.cylinder))ᶜ from (A.scale_core r hr).symm ▸ conn)
        let w:=(toPathClass ((winding (1:Circle)).symm (.ofAdd 1))).map (AnnularCut.core D.cylinder)
        let c:=circuit B con (openSpan B con s)
        freeClass w=freeClass (toPathClass c) ∨ freeClass w=freeClass (toPathClass c⁻¹) := by
  obtain ⟨f,cls,hit⟩:=single_hit A meet.1
  obtain ⟨r,hr,bound,s,emb,inn,kind⟩:=spanning_at_hit A conn f.curve f.embedded mid (by norm_num [mid])
    (by norm_num [mid]) hit (hits_parallels A f cls meet.2) cap hp
  refine ⟨r,hr,bound,s,emb,inn,?_⟩
  have word : f.turn=.mk (traversal f.curve) := by
    unfold ParamCurve.turn
    rw [show ((winding (1:Circle)).symm (.ofAdd 1))=toLoop (.mk Cutoff.turn) from
      ((winding (1:Circle)).symm_apply_eq).mpr Cutoff.winding_turn.symm]
    rfl
  rw [←word] at kind
  exact combine (toLoop D.coreCurve.turn) (toLoop f.turn) _ (same_curve _ _ cls.symm) kind

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.meet_once_proper
