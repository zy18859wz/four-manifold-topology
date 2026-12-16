module

public import Brunnian.Units.Sides

/-!
# Removing the sphere summand

By the disk theorem we can place a parametrized hemisphere on the first
cutting ball, using a reflection of the ambient sphere if needed. Its
opposite hemisphere replaces the punctured sphere, with exactly the same
boundary coordinates. This proves the sphere unit law for the actual
connected-sum diagram. We also arrange compatible orientations when
transporting an inverse candidate to the standard ambient sphere.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function Stereo Partner

/-- The elementary disk model and parametrized homogeneity of disks
on the round sphere. The ambient diffeomorphism can have either sign.
This variant follows from the disk theorem by allowing a reflection. -/
structure SphereDisks : Prop where
  model : ManifoldDim 4 (disk 4)
  matchDisk : ∀ {b c : V → V}, IsEmb b (disk 4) (sphere 4) →
    IsEmb c (disk 4) (sphere 4) →
    ∃ g, IsDiff g (sphere 4) (sphere 4) ∧ EqOn (g ∘ b) c (disk 4)

variable {X Y Z : Four} {b : V → V}

theorem other_ball (r : RoundInputs) (m : SphereDisks) (hb : IsEmb b (disk 4) (sphere 4)) :
    ∃ c, IsDiff c (disk 4) (sphere 4 \ b '' int4 (disk 4)) ∧ EqOn c b (sphere 3) := by
  have h : (1 : ℝ)^2 = 1 := by norm_num
  obtain ⟨g,hg,fit⟩ := m.matchDisk (ball_emb h) hb
  have ha : g '' (ball 1 '' int4 (disk 4)) = b '' int4 (disk 4) := by
    rw [← image_comp,image_congr (fit.mono inside_subset)]
  have gd := hg.sdiff ((image_mono inside_subset).trans (ball_emb h).maps.image_subset) ha
  rw [opposite r h] at gd
  refine ⟨g ∘ ball (-1),gd.comp (ball_diff (by norm_num)),?_⟩
  intro x hx
  rw [comp_apply,ball_eq (-1) 1 hx]
  exact fit (r.ballFace.ge hx).1

theorem right_ambient (r : RoundInputs) (p : RelativePaste) (m : SphereDisks)
    (hx : X.pts = sphere 4) (cy : Y.Closed) (cz : Z.Closed)
    (D : SumDiagram X.pts Y.pts Z.pts) : Diffeomorphic Y.pts Z.pts := by
  have hl := emb_region D.first
  have hr := emb_region D.second
  obtain ⟨c,hc,fit⟩ := other_ball r m
    (show IsEmb D.leftBall (disk 4) (sphere 4) by rw [← hx]; exact hl)
  rw [← hx] at hc
  let f := D.left ∘ c
  have ef : IsEmb f (disk 4) Z.pts := D.inl.comp hc.toIsEmb
  have agree (x) (he : x ∈ bd4 (disk 4)) : D.right (D.rightBall x) = f x := by
    have hs := r.ballFace.le he
    rw [show f x = D.left (c x) from rfl,fit hs]
    exact ((D.overlap _ (Neck.sphere_in_outside r hl hs) _ (Neck.sphere_in_outside r hr hs)).mpr
      ⟨x,hs,rfl,rfl⟩).symm
  have efim : f '' disk 4 = D.left '' (X.pts \ D.leftBall '' int4 (disk 4)) := by
    rw [show f = D.left ∘ c from rfl,image_comp,hc.image]
  have eg : IsDiff D.right (Y.pts \ D.rightBall '' int4 (disk 4))
      (Z.pts \ f '' int4 (disk 4)) := by
    apply D.inr.on_image Subset.rfl
    apply Round.outside_region ef
    · rw [efim,D.cover]
    · rw [efim]
      ext z
      constructor
      · rintro ⟨⟨x,hx',rfl⟩,y,hy,h⟩
        obtain ⟨t,ht,rfl,_⟩ := (D.overlap _ hx' _ hy).mp h.symm
        exact ⟨t,r.ballFace.ge ht,congrArg D.left (fit ht)⟩
      · rintro ⟨x,he,rfl⟩
        have hs := r.ballFace.le he
        exact ⟨⟨c x,hc.maps he.1,rfl⟩, D.rightBall x,Neck.sphere_in_outside r hr hs,agree x he⟩
  obtain ⟨g,hg,_⟩ := p.full cy cz m.model r.ballCompact hr ef eg agree
  exact ⟨g,hg⟩

theorem Tubed.move_to (K : Tubed Y) {g : V → V} (hg : IsDiff g Y.pts X.pts) :
    ∃ L : Tubed X, L.tube = g ∘ K.tube := by
  have h := hg.restrict_image K.exterior_subset
  obtain ⟨E,he⟩ := model_image h
  have d : IsDiff g K.ext.pts E.pts := by rw [he]; exact h
  have e : E.pts = X.pts \ (g ∘ K.tube) '' int4 cap := by
    rw [he,K.extPts]
    exact (hg.sdiff ((image_mono inside_subset).trans K.emb.maps.image_subset)
      (image_comp _ _ _).symm).image
  have c : E.Compact := by
    unfold Body.Compact
    rw [he]
    exact K.compact.image_of_continuousOn h.smooth.continuousOn
  have bd : bd4 E.pts = (g ∘ K.tube) '' seam := by
    rw [image_comp,← K.boundary]
    exact (d.image_edge 4).symm
  exact ⟨⟨g ∘ K.tube,hg.toIsEmb.comp K.emb,E,e,c,bd⟩,rfl⟩

/-- A strictly stronger normalization of the ambient orientation test.
The chosen product coordinates agree pointwise on one common ball. -/
def Aligned (K L : Tubed X) : Prop :=
  ∃ c : V → V, IsEmb c (disk 4) cap ∧ EqOn (K.tube ∘ c) (L.tube ∘ c) (disk 4)

theorem Aligned.sense {K L : Tubed X} (h : Aligned K L) : SameSense K L := by
  obtain ⟨c,e,k⟩ := h
  exact ⟨c,Motion.refl true X.pts ∅,e,k⟩

theorem align_on_ball (r : RoundInputs) (std : HandleFacts) (t : RelativeMotion)
    (m : SphereDisks) (hx : X.pts = sphere 4)
    (K : Tubed X) (L : Tubed Y) (e : Diffeomorphic Y.pts X.pts) :
    ∃ (J : Tubed X) (g : V → V), IsDiff g Y.pts X.pts ∧
      J.tube = g ∘ L.tube ∧ Aligned K J := by
  obtain ⟨_,hc⟩ := Neck.adapted r std t (s := 1) (by norm_num)
  obtain ⟨a,ha,_⟩ := hc.chart.inverse_exists
  let c := a ∘ ball 1
  have ec : IsEmb c (disk 4) cap :=
    ha.toIsEmb.comp (emb_target (ball_diff (by norm_num)).toIsEmb (Neck.hemi_room (by norm_num)))
  obtain ⟨f,hf⟩ := e
  have c₁ := K.emb.comp ec
  have c₂ := hf.toIsEmb.comp (L.emb.comp ec)
  rw [hx] at c₁ c₂
  obtain ⟨d,hd,fit⟩ := m.matchDisk c₂ c₁
  rw [← hx] at hd
  have hg := hd.comp hf
  obtain ⟨J,hJ⟩ := L.move_to hg
  refine ⟨J,d ∘ f,hg,hJ,c,ec,?_⟩
  rw [hJ]
  exact fit.symm

theorem align_orientation (r : RoundInputs) (std : HandleFacts) (t : RelativeMotion)
    (m : SphereDisks) (hx : X.pts = sphere 4)
    (K : Tubed X) (L : Tubed Y) (e : Diffeomorphic Y.pts X.pts) :
    ∃ (J : Tubed X) (g : V → V), IsDiff g Y.pts X.pts ∧
      J.tube = g ∘ L.tube ∧ SameSense K J := by
  obtain ⟨J,g,hg,hj,h⟩ := align_on_ball r std t m hx K L e
  exact ⟨J,g,hg,hj,h.sense⟩

end Brunnian.KnotUnits
