module

public import Brunnian.Euclidean.Generators
public import Brunnian.Links.Shrink
public import Brunnian.Partner.PieceCharts

/-!
# Meridian classes and the whole tubular face

The definition using a based copy of the boundary of the tube is
equivalent to the local-generator condition on its underlying space.
No marked points or paths will be lost in passing between the two.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function CategoryTheory FundamentalGroupoid Appendix KnotUnits

theorem seam_path : PathConnectedSpace ↥seam := by
  obtain ⟨D,h⟩ := model_seam
  rw [← h]
  infer_instance

theorem Meridian.local_iff {X : Four} {u : V → V} {x : X.π}
    (h : IsEmb u seam X.pts) :
    Meridian X u x ↔ LocalGenerator h.map X.base x := by
  constructor
  · rintro ⟨⟨A,b,p,m⟩,i,e,eq,hi,hx⟩
    change A = seam at eq
    subst A
    obtain ⟨f,k,a,r⟩ := i.induced
    have ef : f = h.map := ContinuousMap.ext fun y =>
      Subtype.ext ((k y).trans (hi y.property))
    subst f
    exact ⟨b,e,a,(r _).trans hx⟩
  · rintro ⟨b,e,a,r⟩
    let _ := seam_path
    let D : Body 3 := ⟨seam,b,manifold_seam⟩
    let φ : D.π →* X.π := a.conj.toMonoidHom.comp ((FundamentalGroupoid.map h.map).mapEnd _)
    have d : Induces D X u φ := ⟨h.map,fun _ => rfl,a,fun _ => rfl⟩
    exact ⟨D,⟨u,φ,h,d⟩,e,rfl,fun _ _ => rfl,r⟩

namespace LinkData
variable {ι : Type} (D : LinkData ι) (i : ι)

theorem in_open_face : IsEmb (D.u i) seam D.O.pts :=
  (D.tubes.emb i).restrict seam_subset_cap fun _ h =>
    D.punctured i (by
      simpa [Radial.shrink] using
        Radial.parallel (show (1 : ℝ) ∈ Times from ⟨zero_le_one,le_rfl⟩) zero_lt_one h)

def radialFace (t : ℝ) (hp : 0 < t) (hl : t ≤ 1) : C(↥seam,D.O.pts) :=
  (((D.tubes.emb i).comp (Radial.emb hp hl)).restrict seam_subset_cap
    (fun _ h => D.punctured i (Radial.parallel ⟨hp.le,hl⟩ hp h))).map

theorem homotopy_face (t : ℝ) (hp : 0 < t) (hl : t ≤ 1) :
    (D.in_open_face i).map.Homotopic (D.radialFace i t hp hl) := by
  let r := fun a : unitInterval => (1 - a.val) + a.val*t
  have rp (a : unitInterval) : 0 < r a := by
    dsimp [r]
    nlinarith [a.property.1,a.property.2]
  have rt (a : unitInterval) : r a ∈ Times :=
    ⟨(rp a).le,by dsimp [r]; nlinarith [a.property.1]⟩
  have mk (a : unitInterval) (z : ↥seam) :
      D.u i (Radial.shrink (r a) z.val) ∈ D.O.pts :=
    D.punctured i (Radial.parallel (rt a) (rp a) z.property)
  refine ⟨⟨⟨fun z => ⟨_,mk z.1 z.2⟩,?_⟩,?_,?_⟩⟩
  · apply Continuous.subtype_mk
    have h : Continuous (fun z : unitInterval × ↥seam => (r z.1,z.2.val)) := by
      dsimp [r]
      fun_prop
    exact (D.tubes.emb i).smooth.continuousOn.comp_continuous (Radial.continuous.comp h)
      (fun z => (Radial.parallel (rt z.1) (rp z.1) z.2.property).1)
  · intro z
    apply Subtype.ext
    change D.u i (Radial.shrink (r 0) z.val) = D.u i z.val
    simp [r,Radial.shrink]
  · intro z
    apply Subtype.ext
    change D.u i (Radial.shrink (r 1) z.val) = D.u i (Radial.shrink t z.val)
    simp [r]

end LinkData
end Brunnian
