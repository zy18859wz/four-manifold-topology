import EmbeddedSurfaces.Geometry.SeedSmoothLevelCollar

/-! A smooth bicollar of the entire compact regular curve inside the actual
intrinsic seed surface. The transverse coordinate is a fixed monotone radial
compression followed by evaluation of the original scalar function. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Filter Manifold
open scoped Manifold ContDiff
namespace EmbeddedSurfaces.Geometry.Seed.SmoothLevel
private abbrev RI := 𝓘(ℝ,ℝ)
private abbrev RM := RI.prod RI
private abbrev J := Complex.equivRealProdCLM
variable {g : ℕ} (D : Data g)

/-- Inclusion of the joint zero in the intrinsic seed surface. -/
def toSurface (p : D.Curve) : surface g := ⟨p.val,congrArg Prod.fst p.property⟩

/-- A single open smooth bicollar of all components in the intrinsic
surface, with the original function as its signed transverse coordinate. -/
theorem bicollar_within [Nonempty D.Curve] (N : Set (surface g)) (oN : IsOpen N)
    (inN : ∀p, toSurface D p∈N) :
    ∃ (r : ℝ) (A : PartialDiffeomorph RM (𝓡 2) (D.Curve × ℝ) (surface g) ∞),
      0<r ∧ A.source=univ ∧ A.target⊆N ∧ (∀p, A (p,0)=toSurface D p) ∧
      ∀ p t, D.f (A (p,t)).val=OpenPartialHomeomorph.univBall (0:ℝ) r t := by
  obtain ⟨e,core,height⟩ := straightened D
  let into := fun q : D.Curve × ℝ => (q.1,J.symm (0,q.2))
  have ci : Continuous into := continuous_fst.prodMk (J.symm.continuous.comp (continuous_const.prodMk continuous_snd))
  have eq0 (p : D.Curve) : into (p,0)=(p,0) := by change (p,J.symm (0:Plane))=_; rw [map_zero]
  obtain ⟨N',oN',N'eq⟩ := isOpen_induced_iff.mp oN
  let good := e.source ∩ e ⁻¹' N'
  have goodOpen : IsOpen good := e.toOpenPartialHomeomorph.isOpen_inter_preimage oN'
  have all0 : (univ : Set D.Curve) ×ˢ ({0}:Set ℝ) ⊆ into ⁻¹' good := by
    rintro ⟨p,t⟩ ⟨_,ht⟩
    obtain rfl : t=0 := ht
    change into (p,0) ∈ good
    rw [eq0]
    refine ⟨(core p).1,?_⟩
    change e (p,0)∈N'
    rw [(core p).2]
    exact (show toSurface D p∈Subtype.val ⁻¹' N' from N'eq.symm ▸ inN p)
  obtain ⟨U,V,_,hV,hU,h0,sub⟩ := generalized_tube_lemma (isCompact_univ (X:=D.Curve))
    (isCompact_singleton (x:=(0:ℝ))) (goodOpen.preimage ci) all0
  obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp hV 0 (h0 (mem_singleton _))
  let β := OpenPartialHomeomorph.univBall (0:ℝ) r
  have bs : β.source=univ := OpenPartialHomeomorph.univBall_source _ _
  have bt : β.target=Metric.ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
  let enter := fun q : D.Curve × ℝ => (q.1,J.symm (0,β q.2))
  have inside (q : D.Curve × ℝ) : enter q∈good := by
    have z : β q.2∈Metric.ball 0 r := bt ▸ β.map_source (bs ▸ mem_univ q.2)
    exact sub (a:=(q.1,β q.2)) ⟨hU (mem_univ q.1),ball z⟩
  have maps (q : D.Curve × ℝ) : enter q ∈ e.source := (inside q).1
  have law (q : D.Curve × ℝ) : D.pair (e (enter q))=(0,β q.2) :=
    (height _ (maps q)).trans (J.apply_symm_apply _)
  let go := fun q : D.Curve × ℝ => (⟨e (enter q),congrArg Prod.fst (law q)⟩ : surface g)
  have henter : ContMDiff RM (RI.prod 𝓘(ℝ,ℂ)) ∞ enter :=
    contMDiff_fst.prodMk (J.symm.contDiff.contMDiff.comp (contMDiff_const.prodMk_space
      (OpenPartialHomeomorph.contDiff_univBall.contMDiff.comp contMDiff_snd)))
  have gocomp : ContMDiff RM 𝓘(ℝ,Space) ∞ (Subtype.val ∘ go) := by
    exact contMDiffOn_univ.mp (e.contMDiffOn.comp henter.contMDiffOn (fun q _ => maps q))
  have hgo : ContMDiff RM (𝓡 2) ∞ go := (ContMDiff.iff_comp_isImmersion (Seed.affine_embedding g).isImmersion).mpr
    ⟨continuous_induced_rng.mpr gocomp.continuous,gocomp⟩
  let W : Set (surface g) := (Subtype.val ⁻¹' e.target) ∩ ((fun p : surface g => D.f p.val) ⁻¹' β.target)
  have oW : IsOpen W := (e.open_target.preimage continuous_subtype_val).inter (β.open_target.preimage (D.smooth.continuous.comp continuous_subtype_val))
  let leave := fun p : surface g => ((e.symm p.val).1,β.symm (D.f p.val))
  have inv (p : surface g) (hp : p∈W) : enter (leave p)=e.symm p.val := by
    have h := height _ (e.map_target hp.1)
    rw [e.right_inv hp.1] at h
    apply Prod.ext
    · rfl
    · change J.symm (0,β (β.symm (D.f p.val)))=_
      rw [β.right_inv hp.2]
      apply J.injective
      rw [J.apply_symm_apply]
      exact (show (0,D.f p.val)=D.pair p.val from Prod.ext p.property.symm rfl).trans h
  let A : PartialDiffeomorph RM (𝓡 2) (D.Curve × ℝ) (surface g) ∞ := {
    toFun := go
    invFun := leave
    source := univ
    target := W
    map_source' q _ := ⟨e.map_source (maps q),by
      change D.f (e (enter q))∈β.target
      rw [show D.f (e (enter q))=β q.2 from congrArg Prod.snd (law q)]
      exact β.map_source (bs ▸ mem_univ _)⟩
    map_target' := fun _ _ => mem_univ _
    left_inv' q _ := by
      change ((e.symm (e (enter q))).1,β.symm (D.f (e (enter q))))=q
      have eql : e.symm (e (enter q))=enter q := e.left_inv (maps q)
      rw [eql,show D.f (e (enter q))=β q.2 from congrArg Prod.snd (law q),β.left_inv (bs ▸ mem_univ _)]
    right_inv' p hp := Subtype.ext (show e (enter (leave p))=p.val by rw [inv p hp]; exact e.right_inv hp.1)
    open_source := isOpen_univ
    open_target := oW
    contMDiffOn_toFun := hgo.contMDiffOn
    contMDiffOn_invFun := by
      apply ContMDiffOn.prodMk
      · exact contMDiff_fst.comp_contMDiffOn (e.symm.contMDiffOn.comp (Seed.affine_embedding g).contMDiff.contMDiffOn (fun _ h => h.1))
      · apply OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp
          (D.smooth.contMDiff.comp (Seed.affine_embedding g).contMDiff).contMDiffOn
        exact fun _ h => bt ▸ h.2 }
  have small {p : surface g} (hp : p∈A.target) : p∈N := by
    rw [←A.right_inv hp,←N'eq]
    exact (inside (leave p)).2
  refine ⟨r,A,hr,rfl,fun _ hp => small hp,fun p => Subtype.ext ?_,fun p t => congrArg Prod.snd (law (p,t))⟩
  change e (p,J.symm (0,β 0))=p.val
  rw [show β 0=0 from OpenPartialHomeomorph.univBall_apply_zero _ _]
  exact (congrArg e (eq0 p)).trans (core p).2

end EmbeddedSurfaces.Geometry.Seed.SmoothLevel
#print axioms EmbeddedSurfaces.Geometry.Seed.SmoothLevel.bicollar_within
