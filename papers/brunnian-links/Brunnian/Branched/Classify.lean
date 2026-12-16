module

public import Brunnian.Branched.Whitney
public import Brunnian.Geometry.SurgeryGroup

/-!
# Smooth connected covering spaces with prescribed finite-index image

The discrete coset construction fixes the marked image exactly. The
source is realized in Euclidean space by Whitney embedding, and the
chosen lift of the basepoint is used as the basepoint of this manifold.
The injection and embedding-lifting conclusions do not use Whitney.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open CategoryTheory Function Set Branched

variable {E X Y : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]

theorem range_homeo (p : C(E,Y)) (h : X ≃ₜ E) (a : X) (u : E) (ha : h a = u)
    {y : Y} (hu : p u = y) :
    (FundamentalGroup.mapOfEq (p.comp ⟨h,h.continuous⟩) ((congrArg p ha).trans hu)).range =
      (FundamentalGroup.mapOfEq p hu).range := by
  subst u y
  rw [map_of_rfl,map_of_rfl]
  let P := FundamentalGroupoidFunctor.equivOfHomotopyEquiv h.toHomotopyEquiv
  let e : FundamentalGroup X a ≃* FundamentalGroup E (h a) :=
    P.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk a)
  have he (g) : FundamentalGroup.map p (h a) (e g) =
      FundamentalGroup.map (p.comp ⟨h,h.continuous⟩) a g :=
    compose_map a ⟨h,h.continuous⟩ p g
  ext g
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,he w⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨v,rfl⟩ := e.surjective w
    exact ⟨v,(he v).symm⟩

def pullbackFiber {S T : Region} (p : C(E,T)) (h : S ≃ₜ E) (y : T) :
    FiberOn (ambient (p.comp ⟨h,h.continuous⟩)) S y.val ≃ ↥(p ⁻¹' {y}) where
  toFun := fun x => ⟨h x.val,Subtype.ext
    ((ambient_apply (p.comp ⟨h,h.continuous⟩) x.val).symm.trans x.property)⟩
  invFun := fun z => ⟨h.symm z.val,by
    rw [ambient_apply]
    change (p (h (h.symm z.val))).val = y.val
    rw [h.apply_symm_apply,show p z.val = y from z.property]⟩
  left_inv := fun _ => Subtype.ext (h.symm_apply_apply _)
  right_inv := fun _ => Subtype.ext (h.apply_symm_apply _)

theorem realize [PathConnectedSpace E] (W : Whitney) (M : Four)
    (p : C(E,M.pts)) (u : E) (hu : p u = M.base) (hp : IsCoveringMap p)
    (d : ℕ) (hd : 0 < d)
    (hf : ∀ y : M.pts, Finite ↥(p ⁻¹' {y}) ∧ Nat.card ↥(p ⁻¹' {y}) = d) :
    ∃ (A : Four) (q : Cover A M), q.Degree d ∧
      q.π.range = (FundamentalGroup.mapOfEq p hu).range := by
  let := hausdorff hp
  let := second_countable hp (fun y => (hf y).1)
  obtain ⟨B,h,hl⟩ := embedded_source M W le_rfl p hp.isLocalHomeomorph
  let A : Four := { B with base := h.symm u }
  let P : C(A.pts,M.pts) := p.comp ⟨h,h.continuous⟩
  have ha : h A.base = u := h.apply_symm_apply _
  have hP : P A.base = M.base := (congrArg p ha).trans hu
  let φ := FundamentalGroup.mapOfEq P hP
  have hi : Induces A M (ambient P) φ :=
    ⟨P,fun x => (ambient_apply P x).symm,
      eqToIso (congrArg FundamentalGroupoid.mk hP),fun _ => rfl⟩
  have hcov : IsCoveringMap (hi.maps.restrict (ambient P) A.pts M.pts) := by
    rw [show hi.maps.restrict (ambient P) A.pts M.pts = (P : A.pts → M.pts) from
      funext fun x => Subtype.ext (ambient_apply P x)]
    exact hp.comp_homeomorph h
  have hcard (y : M.pts) :
      Finite (FiberOn (ambient P) A.pts y.val) ∧ Nat.card (FiberOn (ambient P) A.pts y.val) = d :=
    SmoothCoverOn.count_of_equiv (pullbackFiber p h y) (hf y)
  have honto : SurjOn (ambient P) A.pts M.pts := by
    intro y hy
    have hn : 0 < Nat.card (FiberOn (ambient P) A.pts y) := (hcard ⟨y,hy⟩).2.symm ▸ hd
    obtain ⟨z⟩ := (Nat.card_pos_iff.mp hn).1
    exact ⟨_,z.val.property,z.property⟩
  exact ⟨A,⟨ambient P,φ,hi,hi.maps,honto,hcov,hl⟩,hcard,range_homeo p h A.base u ha hu⟩

/-- The chosen subgroup is realized literally for the displayed basing,
and the sheet count is its index. -/
theorem classify (W : Whitney) (M : Four) (H : Subgroup M.π) (hf : H.FiniteIndex) :
    ∃ (A : Four) (q : Cover A M), q.Degree H.index ∧ q.π.range = H := by
  let := M.locallyPathConnected
  obtain ⟨N⟩ := neighborhoods M
  obtain ⟨E,t,c,p,u,hu,hp,hr,he⟩ := classifying_space N M.base H
  have hd : 0 < H.index := Nat.pos_of_ne_zero hf.index_ne_zero
  let := H.index_ne_zero_iff_finite.mp hd.ne'
  have hcard (x : M.pts) : Finite ↥(p ⁻¹' {x}) ∧ Nat.card ↥(p ⁻¹' {x}) = H.index :=
    SmoothCoverOn.count_of_equiv (he x).some.symm ⟨inferInstance,H.index_eq_card.symm⟩
  obtain ⟨A,q,hq,hq'⟩ := realize W M p u hu hp H.index hd hcard
  exact ⟨A,q,hq,hq'.trans hr⟩

theorem injective {A M : Four} (p : Cover A M) : Injective p.π := by
  obtain ⟨P,hP,e,he⟩ := p.induced
  have hp : IsCoveringMap P := by
    rw [show (P : A.pts → M.pts) = p.maps.restrict p.f A.pts M.pts from
      funext fun x => Subtype.ext (hP x)]
    exact p.cover
  intro z w hz
  exact pointed_injective P hp A.base (e.conj.injective ((he z).trans (hz.trans (he w).symm)))

theorem lift {A M : Four} {n : ℕ} {B : Body n} (p : Cover A M) (i : Emb B M)
    (hi : i.π.range ≤ p.π.range) :
    ∃ j : Emb B A, EqOn (p.f ∘ j.f) i.f B.pts ∧ p.π.comp j.π = i.π := by
  obtain ⟨f,θ,hf,he,hθ⟩ := p.lift_induced i.induced hi
  have h := IsEmb.of_lift p.localDiff i.emb hf.maps hf.continuousOn he
  exact ⟨⟨f,θ,h,hf⟩,he,hθ⟩

theorem coverInputs (W : Whitney) : CoverInputs where
  classify M H hf := by
    obtain ⟨A,p,hp,hr⟩ := classify W M H hf
    exact ⟨A,p,⟨_,hp⟩,hr⟩
  injective := injective
  lift := lift

end Brunnian.Classifying
