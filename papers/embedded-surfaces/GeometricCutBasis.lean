import SurgerySequence
import EmbeddedSurfaces.Algebra.HNNBoundaryBasis
import EmbeddedSurfaces.Geometry.RimAdaptedCrossing

/-! Transfer the geometric adapted cut to the fixed standard free cut of
the algebraic induction. Only a basis of the actual cut group, carrying
both marked boundary elements, is required. This module does not supply
surface classification or the existence of that boundary-compatible basis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.SurgerySpan.GeometricCut
open HNNLongitude Geometry.Rim.NormalUpdate
variable {R P G : Type*} [Group R] [Group P] [Group G] (c : Cut R) (ι : P ≃* c.extension)
variable (r : ℕ) (hr : r≠0) (e : R ≃* FreeBoundary.SurfaceFree r)
    (hp : e c.plus=(surfaceCut r).plus) (hm : e c.minus=(surfaceCut r).minus)

def standard : CutAt P :=
  ⟨r,hr,ι.trans (BoundaryBasis.equivalence c (surfaceCut r) e hp hm)⟩

private theorem inv_vertex (y : R) :
    (standard c ι r hr e hp hm).pres.symm (HNNExtension.of (e y))=ι.symm (HNNExtension.of y) := by
  apply (standard c ι r hr e hp hm).pres.injective
  rw [MulEquiv.apply_symm_apply]
  change _=(BoundaryBasis.equivalence c (surfaceCut r) e hp hm) (ι (ι.symm _))
  rw [MulEquiv.apply_symm_apply,BoundaryBasis.vertex]
  rfl

theorem same_curve : (standard c ι r hr e hp hm).curve=curve c ι := by
  change (standard c ι r hr e hp hm).pres.symm (HNNExtension.of (surfaceCut r).plus)=ι.symm (HNNExtension.of c.plus)
  rw [←hp,inv_vertex]

theorem same_letter : (standard c ι r hr e hp hm).crossing=HNNLongitude.crossing c ι := by
  apply (standard c ι r hr e hp hm).pres.injective
  change (standard c ι r hr e hp hm).pres ((standard c ι r hr e hp hm).pres.symm HNNExtension.t)=
    (BoundaryBasis.equivalence c (surfaceCut r) e hp hm) (ι (ι.symm HNNExtension.t))
  rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply,BoundaryBasis.letter]

/-- The actual successor push-off retains its signed insertion in standard
coordinates. This does not assume an isomorphism of the complete HNN groups. -/
theorem same_insertion (f g : P →* G) (z : G) (h : Inserted c ι f g z) :
    Inserted (surfaceCut r) (standard c ι r hr e hp hm).pres f g z := by
  obtain ⟨hz,eqn⟩ := h
  unfold Inserted
  let j := (standard c ι r hr e hp hm).pres
  refine identified_insert (surfaceCut r) (f.comp j.symm.toMonoidHom) (g.comp j.symm.toMonoidHom) z ?_ ?_
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    change g ((standard c ι r hr e hp hm).pres.symm _)=f ((standard c ι r hr e hp hm).pres.symm _)
    have v := inv_vertex c ι r hr e hp hm x
    have middle : g (ι.symm (HNNExtension.of x))=f (ι.symm (HNNExtension.of x)) :=
      (DFunLike.congr_fun eqn _).trans (insert_vertex c _ _ hz x)
    exact (congrArg g v).trans (middle.trans (congrArg f v).symm)
  · change g ((standard c ι r hr e hp hm).crossing)=f ((standard c ι r hr e hp hm).crossing)*z
    rw [same_letter]
    exact (DFunLike.congr_fun eqn _).trans (insert_crossing c _ _ hz)

/-- For each chosen opposite-bank change, a marked cut-vertex basis produces
a literal CutAt and the Follows test used by the algebraic induction. -/
theorem of_adapted (f g : P →* G) (z : G) {γ : P} (h : Adapted c ι f g z γ) :
    ∃ a : R, ∀ (r : ℕ) (hr : r≠0) (b : R ≃* FreeBoundary.SurfaceFree r)
      (pos : b (BankChange.cut c a).plus=(surfaceCut r).plus)
      (neg : b (BankChange.cut c a).minus=(surfaceCut r).minus),
      ∃ k : CutAt P, k.rank=r ∧ k.curve=curve c ι ∧
        (∀ d : CutAt P, d.curve=γ → Follows k d) ∧
        Inserted (surfaceCut k.rank) k.pres f g z := by
  obtain ⟨a,_,keep,⟨v,next⟩,updated⟩ := h
  refine ⟨a,fun r hr b hp hm => ?_⟩
  let D := BankChange.cut c a
  let i := BankChange.presentation c a ι
  let k := standard D i r hr b hp hm
  refine ⟨k,rfl,(same_curve D i r hr b hp hm).trans keep,?_,same_insertion D i r hr b hp hm f g z updated⟩
  intro d hd
  refine ⟨cutInclusion c ι v,Or.inr ?_⟩
  rw [hd,next,show k.crossing=HNNLongitude.crossing D i from same_letter ..]

end EmbeddedSurfaces.SurgerySpan.GeometricCut
#print axioms EmbeddedSurfaces.SurgerySpan.GeometricCut.of_adapted
