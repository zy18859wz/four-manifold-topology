module

public import Brunnian.Atlas.CoverBasic
public import Brunnian.Atlas.Embeddings

/-!
# Comparing smooth covering projections

An ambient formula for the projection can be arbitrary away from the
source. In both directions the comparison preserves the actual map and
identifies each fiber. Local diffeomorphisms and finite smooth covers
can be compared in every dimension.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Realization
open Set Function

variable {n m : ℕ} {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas n E} {B : Atlas m F} (P : Realization A) (Q : Realization B)
    {p : E → F} {a : V → V} {d : ℕ}

theorem image_preimage (O : Region) :
    P.point '' (P.point ⁻¹' O) = P.body.pts ∩ O := by
  rw [image_preimage_eq_inter_range,← image_univ,P.full,inter_comm]

theorem image_open {U : Set E} (h : IsOpen U) :
    ∃ O : Region, IsOpen O ∧ P.point '' U = P.body.pts ∩ O := by
  obtain ⟨O,hO,e⟩ := P.embedding.isInducing.isOpen_iff.mp h
  exact ⟨O,hO,by rw [← e,P.image_preimage]⟩

theorem localDiff_iff (h : ∀ x, a (P.point x) = Q.point (p x)) :
    A.LocalDiff B p ↔ LocalDiffOn a P.body.pts Q.body.pts := by
  constructor
  · intro hl y hy
    obtain ⟨x,_,rfl⟩ := P.full.ge hy
    obtain ⟨U,W,hU,hW,hx,hd⟩ := hl x
    obtain ⟨O,hO,eO⟩ := P.image_open hU
    obtain ⟨R,hR,eR⟩ := Q.image_open hW
    refine ⟨O,R,hO,hR,(eO.le (mem_image_of_mem _ hx)).2,?_⟩
    rw [← eO,← eR]
    exact (P.diff_iff Q (fun x _ => h x)).mp hd
  · intro hl x
    obtain ⟨O,R,hO,hR,hx,hd⟩ := hl _ (P.mem x)
    refine ⟨P.point ⁻¹' O,Q.point ⁻¹' R,hO.preimage P.embedding.continuous,
      hR.preimage Q.embedding.continuous,hx,(P.diff_iff Q (fun z _ => h z)).mpr ?_⟩
    rw [P.image_preimage,Q.image_preimage]
    exact hd

theorem maps_of_square (h : ∀ x, a (P.point x) = Q.point (p x)) :
    MapsTo a P.body.pts Q.body.pts := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := P.full.ge hz
  rw [h]
  exact Q.mem _

theorem onto_iff (h : ∀ x, a (P.point x) = Q.point (p x)) :
    Surjective p ↔ SurjOn a P.body.pts Q.body.pts := by
  constructor
  · intro ho y hy
    obtain ⟨z,_,rfl⟩ := Q.full.ge hy
    obtain ⟨x,rfl⟩ := ho z
    exact ⟨_,P.mem x,h x⟩
  · intro ho y
    obtain ⟨z,hz,eq⟩ := ho (Q.mem y)
    obtain ⟨x,_,rfl⟩ := P.full.ge hz
    exact ⟨x,Q.inj ((h x).symm.trans eq)⟩

/-- The ambient restriction is conjugate to the original projection. -/
theorem square_eq (h : ∀ x, a (P.point x) = Q.point (p x))
    (hm : MapsTo a P.body.pts Q.body.pts) :
    hm.restrict a P.body.pts Q.body.pts = Q.identify.symm ∘ p ∘ P.identify := by
  funext z
  apply Subtype.ext
  change a z.val = Q.point (p (P.identify z))
  rw [← h,point,Homeomorph.symm_apply_apply]

theorem coveringMap_iff (h : ∀ x, a (P.point x) = Q.point (p x))
    (hm : MapsTo a P.body.pts Q.body.pts) :
    IsCoveringMap p ↔ IsCoveringMap (hm.restrict a P.body.pts Q.body.pts) := by
  rw [P.square_eq Q h hm,IsCoveringMap.homeomorph_comp_iff,IsCoveringMap.comp_homeomorph_iff]

def fiberEquiv (h : ∀ x, a (P.point x) = Q.point (p x)) (y : F) :
    ↥(p ⁻¹' {y}) ≃ FiberOn a P.body.pts (Q.point y) :=
  P.identify.symm.toEquiv.subtypeEquiv (fun x => by
    change p x = y ↔ a (P.point x) = Q.point y
    rw [h,Q.inj.eq_iff])

theorem degree_iff (q : A.Covering B) (h : ∀ x, a (P.point x) = Q.point (q.f x)) :
    q.Degree d ↔ ∀ y ∈ Q.body.pts, Finite (FiberOn a P.body.pts y) ∧
      Nat.card (FiberOn a P.body.pts y) = d := by
  constructor
  · intro hd y hy
    obtain ⟨z,_,rfl⟩ := Q.full.ge hy
    exact SmoothCoverOn.count_of_equiv (P.fiberEquiv Q h z).symm (hd z)
  · exact fun hd y => SmoothCoverOn.count_of_equiv (P.fiberEquiv Q h y) (hd _ (Q.mem y))

theorem smoothCoverOn_iff (f : C(E,F)) (h : ∀ x, a (P.point x) = Q.point (f x)) :
    (∃ q : A.Covering B, q.f = f ∧ q.Degree d) ↔
      SmoothCoverOn d a P.body.pts Q.body.pts := by
  constructor
  · rintro ⟨q,rfl,hd⟩
    have hm := P.maps_of_square Q h
    exact ⟨hm,(P.onto_iff Q h).mp q.onto,(P.coveringMap_iff Q h hm).mp q.cover,
      (P.localDiff_iff Q h).mp q.localDiff,(P.degree_iff Q q h).mp hd⟩
  · intro hc
    let q : A.Covering B := ⟨f,(P.onto_iff Q h).mpr hc.onto,
      (P.coveringMap_iff Q h hc.maps).mpr hc.cover,(P.localDiff_iff Q h).mpr hc.localDiff⟩
    exact ⟨q,rfl,(P.degree_iff Q q h).mpr hc.degree⟩

end Brunnian.Classifying.Realization
