import EmbeddedSurfaces.Geometry.NormalIsotopy
import EmbeddedSurfaces.Geometry.NormalCollarSection

/-! Shrinking the transported family of normal radii into the original
tube produces a peripheral homotopy for an arbitrary homeomorphism of
pairs. No ambient alignment of tube boundaries is needed. -/
noncomputable section
open Function Set Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.ProductTube
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : S → X}
    (D : ProductTube f) (A : X ≃ₜ X) (b : S ≃ₜ S) (square : ∀ x, A (f x)=f (b x))

private def swapFactors : ((S × Circle) × ℂ) ≃ₜ ((S × ℂ) × Circle) where
  toFun w := ((b w.1.1,w.2),w.1.2)
  invFun w := ((b.symm w.1.1,w.2),w.1.2)
  left_inv w := by simp
  right_inv w := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def stabilized : ProductTube (fun w : S × Circle => (f (b w.1),w.2)) where
  chart := (swapFactors b).toOpenPartialHomeomorph.trans
    (D.chart.prod (Homeomorph.refl Circle).toOpenPartialHomeomorph)
  full := by
    apply eq_univ_iff_forall.mpr
    intro x
    exact ⟨mem_univ _,D.full ▸ mem_univ _,mem_univ _⟩
  zero x := Prod.ext (D.zero (b x.1)) rfl

private def stabilizedMap (f : S → X) (b : S ≃ₜ S) (w : S × Circle) := (f (b w.1),w.2)

private theorem projection_away (x : OpenComplement (stabilizedMap f b)) : x.val.1 ∉ range f := by
  rintro ⟨s,hs⟩
  apply x.property
  refine ⟨(b.symm s,x.val.2),?_⟩
  change (f (b (b.symm s)),x.val.2)=x.val
  rw [b.apply_symm_apply,hs]

private def projection (f : S → X) (b : S ≃ₜ S) : C(OpenComplement (stabilizedMap f b),OpenComplement f) :=
  ⟨fun x => ⟨x.val.1,projection_away b x⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk (projection_away b)⟩

/-- Any homeomorphism of compact framed pairs acts on the boundary in
the complement by a map covering the induced surface homeomorphism,
up to homotopy. This does not require either map to be differentiable. -/
theorem boundary_germ [CompactSpace S] :
    ∃ v : C(S × Circle,Circle), Nonempty
      ((((complementHomeomorph A b square) : C(OpenComplement f,OpenComplement f)).comp D.boundary).Homotopy
        (D.boundary.comp (Boundary.bundleMap b v))) := by
  let radial : C((S × Circle) × unitInterval,X × Circle) :=
    ⟨fun w => (A (D.chart (w.1.1,w.2.val • w.1.2.val)),w.1.2),
      (A.continuous.comp (D.continuous_chart.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_snd).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))).prodMk
        (continuous_snd.comp continuous_fst)⟩
  have zero (w : S × Circle) : radial (w,0)=(f (b w.1),w.2) := by
    refine Prod.ext ?_ rfl
    change A (D.chart (w.1,(0:ℝ) • w.2.val))=_
    rw [zero_smul,D.zero,square]
  have away (w : S × Circle) (t : unitInterval) (ht : 0<t.val) :
      radial (w,t) ∉ range (fun z : S × Circle => (f (b z.1),z.2)) := by
    rintro ⟨z,hz⟩
    have eqn : f (b z.1) = A (D.chart (w.1,t.val • w.2.val)) := congrArg Prod.fst hz
    rw [←square] at eqn
    have src := A.injective eqn
    rw [←D.zero] at src
    have coord := congrArg Prod.snd (D.chart.injOn (D.full ▸ mem_univ _) (D.full ▸ mem_univ _) src)
    exact (smul_ne_zero ht.ne' w.2.coe_ne_zero) coord.symm
  obtain ⟨v,⟨H⟩⟩ := (stabilized D b).section_of_collar radial zero away
  let project := projection f b
  refine ⟨v,⟨{
    toFun := fun w => project (H w)
    continuous_toFun := project.continuous.comp H.continuous
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro w
    rw [H.apply_zero]
    apply Subtype.ext
    change A (D.chart (w.1,(1:ℝ) • w.2.val))=_
    rw [one_smul]; rfl
  · intro w
    rw [H.apply_one]; rfl


open RimIncidence
private theorem exponent_sign {G : Type*} [Group G] (e : Group.Abelianization G ≃* Zc)
    (μ : G) (pos : e (Group.Abelianization.of μ)=.ofAdd 1)
    (Φ : G ≃* G) (n : ℤ) (image : Φ μ=μ^n) : n=1 ∨ n= -1 := by
  let W := e.symm.trans (Φ.abelianizationCongr.trans e)
  have value : W (.ofAdd 1)=.ofAdd n := by
    rw [←pos]
    change e (Φ.abelianizationCongr (e.symm (e (Group.Abelianization.of μ))))=_
    rw [MulEquiv.symm_apply_apply]
    change e (Group.Abelianization.of (Φ μ))=_
    rw [image,map_zpow,map_zpow,pos]; exact congrArg Multiplicative.ofAdd (mul_one n)
  obtain ⟨a,ha⟩ := W.surjective (.ofAdd 1)
  have rel := MonoidHom.apply_mint Zc W.toMonoidHom a
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v:=a.toAdd)
  have eqn : W a = W (.ofAdd 1)^a.toAdd := rel
  rw [value,ha] at eqn
  simpa [mul_comm] using (congrArg Multiplicative.toAdd eqn.symm)

variable {M : ClosedOriented 4} {F : SurfaceIn M} (T : ProductTube F.parametrization)
    (h : positive M × positive F.surface) (hc : h ∈ compatible F)
    (p : F.surface.carrier) (δ : Arrow p (h.2.val p))
local notation "μ" => Boundary.meridian T.boundary p
local notation "ρ" => Boundary.sectionHom T.boundary p
local notation "E" => Loops (OpenComplement F.parametrization) (T.boundary (p,1))

/-- For every compatible pair homeomorphism the actual based action
intertwines the push-off and preserves the unoriented meridian. -/
theorem normalized_germ (e : Group.Abelianization E ≃* Zc)
    (pos : e (Group.Abelianization.of μ)=.ofAdd 1)
    (derived : (ρ).range ≤ commutator _) :
    ∃ a : Arrow (T.boundary (p,1)) (exteriorAction h hc (T.boundary (p,1))),
      let Φ := Based.equivalence (exteriorAction h hc) a
      (Φ μ=μ ∨ Φ μ=μ⁻¹) ∧ Φ.toMonoidHom.comp ρ =
        (ρ).comp (Based.equivalence h.2.val δ).toMonoidHom := by
  obtain ⟨v,⟨H⟩⟩ := T.boundary_germ h.1.val h.2.val hc
  obtain ⟨a,n,hm,hs⟩ := Boundary.normalized_power T.boundary p v h.2.val δ (exteriorAction h hc) H
    (e.toMonoidHom.comp Group.Abelianization.of) pos derived
  refine ⟨a,?_,hs⟩
  rcases exponent_sign e μ pos _ n hm with rfl | rfl
  · exact Or.inl (by simpa only [zpow_one] using hm)
  · exact Or.inr (by simpa only [zpow_neg_one] using hm)

/-- Identity on the exterior abelianization selects the positive sign. -/
theorem normalized_germ_positive (e : Group.Abelianization E ≃* Zc)
    (pos : e (Group.Abelianization.of μ)=.ofAdd 1)
    (derived : (ρ).range ≤ commutator _)
    (action : ∀ a : Arrow (T.boundary (p,1)) (exteriorAction h hc (T.boundary (p,1))),
      (Based.equivalence (exteriorAction h hc) a).abelianizationCongr = MulEquiv.refl _) :
    ∃ a : Arrow (T.boundary (p,1)) (exteriorAction h hc (T.boundary (p,1))),
      let Φ := Based.equivalence (exteriorAction h hc) a
      Φ μ=μ ∧ Φ.toMonoidHom.comp ρ = (ρ).comp (Based.equivalence h.2.val δ).toMonoidHom := by
  obtain ⟨a,hm,hs⟩ := normalized_germ T h hc p δ e pos derived
  refine ⟨a,hm.resolve_right (fun neg => ?_),hs⟩
  have eqn := DFunLike.congr_fun (action a) (Group.Abelianization.of μ)
  change Group.Abelianization.of (Based.equivalence _ a μ) = Group.Abelianization.of μ at eqn
  rw [neg,map_inv] at eqn
  have z := congrArg Multiplicative.toAdd (congrArg e eqn)
  rw [map_inv,pos] at z
  norm_num at z

end EmbeddedSurfaces.Geometry.ProductTube
#print axioms EmbeddedSurfaces.Geometry.ProductTube.boundary_germ
#print axioms EmbeddedSurfaces.Geometry.ProductTube.normalized_germ
#print axioms EmbeddedSurfaces.Geometry.ProductTube.normalized_germ_positive
