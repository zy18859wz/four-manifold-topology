module

public import Brunnian.AtlasSpectrum.Link

/-!
# Embedded link diagrams in compatible coordinates

The exterior and open complement are realized in the very same sphere
as the given tubes. The realization of the closed filling can be chosen
independently. All four signed divisor assertions transport both ways.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Atlas.Link
open Set Function

variable {E F G N : Type} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace G] [TopologicalSpace N] {ι : Type} {m : ℕ}
    {A : Atlas 4 E} {X : Atlas 4 F} {O : Atlas 4 G} {Y : Atlas 4 N}

structure Models (L : A.Link X O Y ι) (P : Realization A) where
  exterior : Realization X
  complement : Realization O
  surgery : Realization Y
  round : P.body.pts = Brunnian.sphere 4
  xpoint : ∀ z, exterior.point z = P.point (L.x z)
  opoint : ∀ z, complement.point z = P.point (L.o z)

theorem models (L : A.Link X O Y ι) (W : Whitney) (P : Realization A)
    (e : P.body.pts = Brunnian.sphere 4) : Nonempty (L.Models P) := by
  let _ := L.xConn
  let _ := L.oConn
  let _ := L.yConn
  let _ := L.hausdorff
  let _ := L.closed.1
  obtain ⟨Q,_,hx⟩ := P.on_image W L.exterior
  obtain ⟨R,_,ho⟩ := P.on_image W L.complement
  obtain ⟨T⟩ := Y.compact_realization W le_rfl
  exact ⟨Q,R,T,e,hx,ho⟩

namespace Models

variable {L : A.Link X O Y ι} {P : Realization A} (M : L.Models P)

theorem exterior_pts : M.exterior.body.pts =
    drill cap (Brunnian.sphere 4) (fun i => P.point ∘ L.u i) := by
  have k (i : ι) : EqOn (P.point ∘ L.u i) (P.point ∘ L.u i) cap := fun _ _ => rfl
  rw [← M.round,← P.drilled_image k,← L.exterior.image,← image_comp,
    ← show M.exterior.point = P.point ∘ L.x from funext M.xpoint,M.exterior.full]

theorem complement_pts : M.complement.body.pts =
    Brunnian.sphere 4 \ ⋃ i, (P.point ∘ L.u i) '' belt := by
  have k (i : ι) : EqOn (P.point ∘ L.u i) (P.point ∘ L.u i) belt := fun _ _ => rfl
  rw [← M.round,← P.omitted_image k,← L.complement.image,← image_comp,
    ← show M.complement.point = P.point ∘ L.o from funext M.opoint,M.complement.full]

theorem boundary : bd4 M.exterior.body.pts = ⋃ i, (P.point ∘ L.u i) '' seam := by
  rw [bd4,← M.exterior.boundary,show M.exterior.point = P.point ∘ L.x from funext M.xpoint,
    image_comp,L.boundary,image_iUnion]
  exact iUnion_congr (fun i => (image_comp P.point (L.u i) seam).symm)

def data : LinkData ι where
  u i := P.point ∘ L.u i
  X := M.exterior.body
  O := M.complement.body
  Y := M.surgery.body
  v i := M.surgery.point ∘ L.v i
  p := M.surgery.express P L.r
  Xpts := M.exterior_pts
  Opts := M.complement_pts
  surgery := by
    have h := M.surgery.family_express P L.surgery
    rwa [M.round] at h
  compact := by
    let _ := L.compact
    exact M.exterior.compact
  closed := by
    let _ := L.closed.1
    exact ⟨M.surgery.compact,by rw [← M.surgery.boundary,L.closed.2,image_empty]⟩
  boundary := M.boundary

theorem component (i : ι) : M.data.L i = P.point '' L.component i :=
  image_comp P.point (L.u i) belt

theorem xface (i : ι) : EqOn (M.data.u i) (M.exterior.point ∘ L.xface i) seam :=
  fun z hz => ((M.xpoint _).trans (congrArg P.point (L.xface_apply i z hz))).symm

theorem oface (i : ι) : EqOn (M.data.u i) (M.complement.point ∘ L.oface i) seam :=
  fun z hz => ((M.opoint _).trans (congrArg P.point (L.oface_apply i z hz))).symm

theorem formula_iff {K : A.Link X O Y (Fin m)} (T : K.Models P)
    (W : Whitney) (H : FirstHurewicz) (C : InteriorCollar) (p : Fin m → ℕ) :
    LinkFormula K p ↔ Integral.LinkFormula H T.data p := by
  have hx := T.exterior.formula_iff W H T.xface p
  have ho := T.complement.formula_iff W H T.oface p
  have hy := T.surgery.formula_iff W H (u := K.v) (a := T.data.v) (fun _ _ _ => rfl) p
  have hi := T.exterior.interior_formula_iff W H C T.xface (p := p)
  exact ⟨fun h => ⟨hx.mp h.exterior,ho.mp h.complement,hy.mp h.surgery,hi.mp h.interior⟩,
    fun h => ⟨hx.mpr h.exterior,ho.mpr h.complement,hy.mpr h.surgery,hi.mpr h.interior⟩⟩

end Models
end Brunnian.Classifying.Atlas.Link
