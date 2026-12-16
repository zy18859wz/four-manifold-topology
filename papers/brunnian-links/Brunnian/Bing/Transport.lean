module

public import Brunnian.Bing.Readout
public import Brunnian.Satellite.Orientation

/-!
# The product identification with a companion tube

The axis tube is the entire standard solid handle. The other piece has
an explicit inverse chart. Transport through that chart gives the two
rounded components in the chosen companion coordinates. If positive
coordinates are wanted, reversing a normal coordinate if necessary
preserves the companion pointwise and its compact exterior literally.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function KnotUnits NormalChart

variable {M : Four} (K : Tubed M)

def transport := K.tube ∘ Round.ki

theorem transport_chart : EqOn (transport K ∘ Round.k) K.tube cap :=
  fun _ hx => congrArg K.tube (Round.ki_k hx)

theorem transport_diff (std : HandleFacts) :
    IsDiff (transport K) (sphere 4 \ Round.h '' int4 handle) (K.tube '' cap) := by
  obtain ⟨g,hg,_,hr⟩ := (Round.cap_cut std).inverse_exists
  apply K.emb.onto_image.comp
  refine hg.congr ?_
  intro x hx
  have hx' : x ∈ Round.thin := by rw [← Round.k_diff.image,(Round.cap_cut std).image];exact hx
  exact Round.k_emb.inj (Round.ki_maps hx') (hg.maps hx) ((Round.k_ki hx').trans (hr hx).symm)

theorem mirror_belt : EqOn mirror id belt := by
  intro x hx
  funext j
  by_cases e : j = 0
  · subst j
    simp [mirror,hx.2.1]
  simp [mirror,e]

/-- Flip one normal coordinate in the companion tube. -/
def flip (face : bd4 cap = seam) : Tubed M where
  tube := K.tube ∘ mirror
  emb := K.emb.comp mirror_cap.toIsEmb
  ext := K.ext
  extPts := by rw [K.extPts,image_comp,mirror_cap.image_inside]
  compact := K.compact
  boundary := by rw [K.boundary,image_comp,← face,mirror_cap.image_edge]

theorem positive_coordinates (face : bd4 cap = seam) (signs : DiskSigns)
    (hm : M.pts = sphere 4) (std : HandleFacts) :
    ∃ J : Tubed M, J.ext = K.ext ∧ EqOn J.tube K.tube belt ∧ J.tube '' cap = K.tube '' cap ∧
      PositiveGerm (transport J) (sphere 4 \ Round.h '' int4 handle) := by
  have ha := (Round.cap_cut std).toIsEmb.comp small_emb
  obtain ⟨H,e⟩ := signs (Round.k_emb.comp small_emb)
    ((Partner.emb_target K.emb hm.le).comp small_emb)
  rcases e with h|h
  · refine ⟨K,rfl,Set.eqOn_refl _ _,rfl,_,H,ha,fun x hx => ?_⟩
    exact (h hx).trans (transport_chart K (small_emb.maps hx)).symm
  · let J := flip K face
    have he : J.tube '' cap = K.tube '' cap := by
      change (K.tube ∘ mirror) '' cap = _
      rw [image_comp,mirror_cap.image]
    refine ⟨J,rfl,fun _ hx => congrArg K.tube (mirror_belt hx),he,_,H,ha,fun x hx => ?_⟩
    exact (h hx).trans ((congrArg K.tube (equivariant x).symm).trans
      (transport_chart J (small_emb.maps hx)).symm)

namespace Rounding
variable {P : Parameters} {D : Disks} (R : Rounding P D)

/-- The literal satellite diagram of this rounded Bing pattern. The
statement retains the axis tube and product chart, including on the seam. -/
theorem satellite (Q : PatternInputs) (A : RecognitionInputs) (hm : M.pts = sphere 4) :
    ∃ (U L : LinkData (Fin 2)) (S : Satellite K word U L), U.L = R.surface ∧
      L.L = R.double K ∧ S.t = Round.h ∧ S.f = transport K ∧
      EqOn (S.f ∘ Round.k) K.tube cap := by
  obtain ⟨V,b,ev,un,hb,ht,hr⟩ := R.open_pattern Q A
  obtain ⟨U,m,eu,hb',ht',hr'⟩ := V.tighten ⟨A.link,A.std,A.shapes⟩ b hb ht hr
  have un' : Spanned U.L (sphere 4) := by rw [eu];exact un
  obtain ⟨L,S,et,_,ef⟩ := satellite_from A.link A.shapes.capFace hm un' m hb' ht' hr'
    (transport_diff K A.std)
  refine ⟨U,L,S,eu.trans ev,?_,et,ef,by rw [ef];exact transport_chart K⟩
  funext i
  rw [← S.component,ef,eu,ev,transport,image_comp]
  rfl

theorem positive_satellite (Q : PatternInputs) (A : RecognitionInputs) (hm : M.pts = sphere 4)
    (signs : DiskSigns) :
    ∃ (J : Tubed M) (U L : LinkData (Fin 2)) (S : Satellite J word U L),
      J.knot = K.knot ∧ J.ext = K.ext ∧ J.tube '' cap = K.tube '' cap ∧
      U.L = R.surface ∧ L.L = R.double J ∧ S.t = Round.h ∧ S.Positive ∧
      EqOn (S.f ∘ Round.k) J.tube cap := by
  obtain ⟨J,ext,eb,ec,hg⟩ := positive_coordinates K A.shapes.capFace signs hm A.std
  obtain ⟨U,L,S,eu,el,et,ef,eq⟩ := R.satellite J Q A hm
  exact ⟨J,U,L,S,image_congr eb,ext,ec,eu,el,et,by rwa [Satellite.Positive,et,ef],eq⟩

end Rounding
end Brunnian.Bing
