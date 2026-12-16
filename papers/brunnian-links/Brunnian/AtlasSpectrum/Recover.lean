module

public import Brunnian.AtlasSpectrum.Models

/-!
# Recovering a link diagram in arbitrary smooth coordinates

Each of the four embedded manifolds may be independently identified
with a charted space. The resulting diagram records the original labels
and product faces. The maps can take arbitrary values outside their
respective solids.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Classifying

variable {E F G N : Type} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace G] [TopologicalSpace N] {ι : Type} {m : ℕ}
    {A : Atlas 4 E} {X : Atlas 4 F} {O : Atlas 4 G} {Y : Atlas 4 N}

namespace Classifying.Realization

variable (P : Realization A) (Q : Realization X)

theorem inclusion_diff {U : Set E} (e : Q.body.pts = P.point '' U) :
    X.Diffeomorphism A (P.decode ∘ Q.point) univ U := by
  have he (x : F) : Q.point x = P.point (P.decode (Q.point x)) := by
    obtain ⟨z,_,hz⟩ := e.le (Q.mem x)
    exact (P.point_decode (hz ▸ P.mem z)).symm
  apply (Q.diff_iff P (a := id) (fun x _ => he x)).mpr
  rw [Q.full,← e]
  exact .id _

theorem to_native :
    A.Diffeomorphism (Atlas.native P.body) P.identify.symm univ univ := by
  apply (P.diff_iff (native P.body) (a := id) (fun _ _ => rfl)).mpr
  rw [P.full,(native P.body).full]
  exact .id _

theorem compact_of_body (h : P.body.Compact) : CompactSpace E := by
  let _ := isCompact_iff_compactSpace.mp h
  exact P.identify.compactSpace

include P in
theorem connected : ConnectedSpace E := by
  let _ := P.identify.pathConnectedSpace
  infer_instance

theorem closed_of_body (h : P.body.Closed) : CompactSpace E ∧ A.boundary = ∅ := by
  refine ⟨P.compact_of_body h.1,?_⟩
  apply P.inj.image_injective
  rw [P.boundary,h.2,image_empty]

end Classifying.Realization

namespace LinkData
variable (D : LinkData ι) (P : Realization A) (Q : Realization X)
    (R : Realization O) (T : Realization Y) (hP : P.body.pts = sphere 4)
    (hQ : Q.body = D.X) (hR : R.body = D.O) (hT : T.body = D.Y)

include hP in
theorem chart_u (i : ι) : EqOn (D.u i) (P.point ∘ (P.decode ∘ D.u i)) cap :=
  fun _ hz => (P.point_decode (hP.ge (D.tubes.maps i hz))).symm

def charted :
    A.Link X O Y ι := by
  let u := fun i => P.decode ∘ D.u i
  have ex : Q.body.pts = P.point '' Atlas.drilled cap u := by
    rw [hQ,P.drilled_image (D.chart_u P hP),hP,D.Xpts]
  have eo : R.body.pts = P.point '' (⋃ i, u i '' belt)ᶜ := by
    rw [hR,P.omitted_image (fun i => (D.chart_u P hP i).mono KnotUnits.belt_subset_cap),
      hP,D.Opts]
  have hx := P.inclusion_diff Q ex
  have ho := P.inclusion_diff R eo
  have hs : CircleSurgery T.body.pts P.body.pts D.v D.u D.p := by
    rw [hT,hP]
    exact D.surgery
  refine {
    u := u
    v := fun i => T.decode ∘ D.v i
    r := P.decode ∘ D.p ∘ T.point
    x := ⟨P.decode ∘ Q.point,continuousOn_univ.mp hx.smooth.1⟩
    o := ⟨P.decode ∘ R.point,continuousOn_univ.mp ho.smooth.1⟩
    exterior := hx
    complement := ho
    surgery := T.family_recover P hs
    boundary := ?_
    compact := Q.compact_of_body (hQ.symm ▸ D.compact)
    closed := T.closed_of_body (hT.symm ▸ D.closed)
    hausdorff := T.identify.t2Space
    xConn := Q.connected
    oConn := R.connected
    yConn := T.connected }
  change (P.decode ∘ Q.point) '' X.boundary = ⋃ i, (P.decode ∘ D.u i) '' seam
  rw [image_comp,Q.boundary,hQ]
  change P.decode '' bd4 D.X.pts = _
  rw [D.boundary]
  rw [image_iUnion]
  exact iUnion_congr (fun i => (image_comp _ _ _).symm)

theorem charted_labelled : (D.charted P Q R T hP hQ hR hT).Labelled D := by
  refine ⟨P.body,P.identify.symm,hP,P.to_native,fun i => ?_⟩
  change P.point '' ((P.decode ∘ D.u i) '' belt) = D.u i '' belt
  rw [← image_comp]
  exact image_congr ((D.chart_u P hP i).mono KnotUnits.belt_subset_cap).symm

end LinkData

theorem LinkData.charted_formula_iff (D : LinkData (Fin m)) (P : Realization A)
    (Q : Realization X) (R : Realization O) (T : Realization Y) (hP : P.body.pts = sphere 4)
    (hQ : Q.body = D.X) (hR : R.body = D.O) (hT : T.body = D.Y)
    (W : Whitney) (H : FirstHurewicz) (C : InteriorCollar) (p : Fin m → ℕ) :
    Atlas.LinkFormula (D.charted P Q R T hP hQ hR hT) p ↔ Integral.LinkFormula H D p := by
  let L := D.charted P Q R T hP hQ hR hT
  have ex (i : Fin m) : EqOn (D.u i) (Q.point ∘ L.xface i) seam := by
    intro z hz
    have h : P.decode (Q.point (L.xface i z)) = P.decode (D.u i z) := L.xface_apply i z hz
    have he (w : F) : Q.point w ∈ P.body.pts :=
      hP.ge (D.exterior_sub ((congrArg Body.pts hQ).le (Q.mem w)))
    exact (D.chart_u P hP i (KnotUnits.seam_subset_cap hz)).trans
      ((congrArg P.point h.symm).trans (P.point_decode (he _)))
  have eo (i : Fin m) : EqOn (D.u i) (R.point ∘ L.oface i) seam := by
    intro z hz
    have h : P.decode (R.point (L.oface i z)) = P.decode (D.u i z) := L.oface_apply i z hz
    have he (w : G) : R.point w ∈ P.body.pts :=
      hP.ge (D.Opts.le ((congrArg Body.pts hR).le (R.mem w))).1
    exact (D.chart_u P hP i (KnotUnits.seam_subset_cap hz)).trans
      ((congrArg P.point h.symm).trans (P.point_decode (he _)))
  have ey (i : Fin m) : EqOn (D.v i) (T.point ∘ L.v i) seam :=
    fun _ hz => (T.point_decode ((congrArg Body.pts hT).ge
      (D.surgery.old.maps i (KnotUnits.seam_subset_handle hz)))).symm
  have hx := Q.formula_iff W H ex p
  have ho := R.formula_iff W H eo p
  have hy := T.formula_iff W H ey p
  have hi := Q.interior_formula_iff W H C ex (p := p)
  rw [hQ] at hx hi
  rw [hR] at ho
  rw [hT] at hy
  exact ⟨fun h => ⟨hx.mp h.exterior,ho.mp h.complement,hy.mp h.surgery,hi.mp h.interior⟩,
    fun h => ⟨hx.mpr h.exterior,ho.mpr h.complement,hy.mpr h.surgery,hi.mpr h.interior⟩⟩

end Brunnian
