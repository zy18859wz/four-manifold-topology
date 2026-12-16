module

public import Brunnian.Finite.Base
public import Brunnian.Branched.Embedding
public import Brunnian.Branched.SmoothLift

/-!
# A finite pullback component is embedded

Monodromy gives an injective lift. Its inverse on the image is continuous
because the finite covering is proper and factors through the image.
The inverse is smooth since its projection under the covering is smooth.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

/-- The classical classification of connected coverings, in its
pullback form. For a smooth embedding and a covering of its target, a
connected cover realizing the pulled-back subgroup embeds over the
original embedding. Based choices include arbitrary whiskers. -/
def EmbedPullback : Prop :=
  ∀ {n d : ℕ} {A B : Body n} {M T : Four}
    (a : Emb A M) (p : Cover T M) {f : V → V} {φ : B.π →* A.π},
    SmoothCoverOn d f B.pts A.pts → Induces B A f φ →
    φ.range = p.π.range.comap a.π →
    ∃ b : Emb B T, EqOn (p.f ∘ b.f) (a.f ∘ f) B.pts ∧
      p.π.comp b.π = a.π.comp φ

theorem isEmb_of_cover_square {d : ℕ} {A B M T : Region} {p a f l : V → V}
    (hp : LocalDiffOn p T M) (ha : IsEmb a A M) (hf : SmoothCoverOn d f B A)
    (hm : MapsTo l B T) (hc : ContinuousOn l B)
    (heq : EqOn (p ∘ l) (a ∘ f) B) (hi : InjOn l B) : IsEmb l B T := by
  have sl := hp.smooth_lift hm hc ((ha.smooth.comp hf.localDiff.smooth hf.maps).congr heq)
  obtain ⟨u,hu,hl,_⟩ := ha.onto_image.inverse_exists
  have mt : MapsTo p (l '' B) (a '' A) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,hf.maps hz,(heq hz).symm⟩
  have sm := hu.smooth.comp (hp.smooth.mono hm.image_subset) mt
  let L := (mapsTo_image l B).restrict l B (l '' B)
  let R := (hu.maps.comp mt).restrict (u ∘ p) (l '' B) A
  have hL : Continuous L := hc.domRestrict.subtype_mk _
  have hR : Continuous R := sm.continuousOn.domRestrict.subtype_mk _
  have e : R ∘ L = hf.maps.restrict f B A := funext fun z => Subtype.ext
    ((congrArg u (heq z.property)).trans (hl (hf.maps z.property)))
  have cl : IsProperMap L := isProperMap_of_comp_of_t2 hL hR (e.symm ▸ hf.proper)
  have so : Surjective L := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  let g := invFunOn l B
  have gl : LeftInvOn g l B := hi.leftInvOn_invFunOn
  have mg : MapsTo g (l '' B) B := by
    rintro _ ⟨x,hx,rfl⟩
    rw [gl hx]
    exact hx
  have cg : ContinuousOn g (l '' B) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply (cl.isClosedMap.isQuotientMap hL so).continuous_iff.mpr
    exact continuous_subtype_val.congr (fun z => (gl z.property).symm)
  refine ⟨hm,sl,g,gl,hf.localDiff.smooth_lift mg cg (sm.congr ?_)⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [comp_apply,gl hx]
  exact ((congrArg u (heq hx)).trans (hl (hf.maps hx))).symm

theorem embedPullback : EmbedPullback := by
  intro n d A B M T a p f φ hf hφ hr
  obtain ⟨l,θ,hθ,heq,hπ,hi⟩ := p.lift_pullback a hf hφ hr
  exact ⟨⟨l,θ,isEmb_of_cover_square p.localDiff a.emb hf hθ.maps hθ.continuousOn heq hi,
    hθ⟩,heq,hπ⟩

/-- Realize the comap of the covering subgroup, then embed the resulting
connected cover as a component of the geometric pullback. -/
theorem Cover.pullback_finite_index (C : CoverInputs) {A M T : Four}
    (a : Emb A M) (p : Cover T M) (hp : p.π.range.FiniteIndex) :
    ∃ (B : Four) (q : Cover B A) (b : Emb B T),
      EqOn (p.f ∘ b.f) (a.f ∘ q.f) B.pts ∧ p.π.comp b.π = a.π.comp q.π ∧
      q.π.range = p.π.range.comap a.π := by
  obtain ⟨B,q,⟨_,hd⟩,hr⟩ := C.classify A (p.π.range.comap a.π) inferInstance
  obtain ⟨b,he,hπ⟩ := embedPullback a p (SmoothCoverOn.of_cover q hd) q.induced hr
  exact ⟨B,q,b,he,hπ,hr⟩

theorem Cover.finite_index {T M : Four} {p : Cover T M} (h : p.FinitelySheeted) :
    p.π.range.FiniteIndex := by
  obtain ⟨d,hd⟩ := h
  exact ⟨fun e => (p.degree_pos hd).ne'
    ((Branched.indexTheorem (SmoothCoverOn.of_cover p hd) p.induced).2.symm.trans e)⟩

end Brunnian
