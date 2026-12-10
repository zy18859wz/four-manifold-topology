import EmbeddedSurfaces.Geometry.RimArc
import EmbeddedSurfaces.Geometry.RimKnot

/-! An explicit ambient isotopy makes the transverse coordinates of a
height-parametrized knot vanish on both ends. The isotopy is global on the
three-dimensional slice. -/
noncomputable section
open Function Set Topology Manifold ContinuousMap
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Rim

variable (a : ℝ → Slice) (ha : IsSmoothEmbedding 𝓘(ℝ,ℝ) sliceModel ∞ a)

/-- At time τ, shear each complex normal plane by -τ times the transverse
coordinate of the point of the parametrized arc with that parameter. -/
def tailShear (τ : ℝ) : Slice ≃ₘ⟮sliceModel,sliceModel⟯ Slice where
  toFun x := (x.1,x.2 - τ • (a x.1).2)
  invFun x := (x.1,x.2 + τ • (a x.1).2)
  left_inv x := by simp
  right_inv x := by simp
  contMDiff_toFun := by
    have h : ContDiff ℝ ∞ a := ha.contMDiff.contDiff
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (fun x : Slice => (x.1,x.2-τ • (a x.1).2))
    fun_prop
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ a := ha.contMDiff.contDiff
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (fun x : Slice => (x.1,x.2+τ • (a x.1).2))
    fun_prop

/-- The displayed family holds the longitudinal projection fixed, and at
every time is a diffeomorphism of the ambient three-space. -/
def tailShearIsotopy : (ContinuousMap.id Slice).Homotopy (⟨tailShear a ha 1,(tailShear a ha 1).continuous⟩ : C(Slice,Slice)) where
  toFun p := tailShear a ha p.1.val p.2
  continuous_toFun := by
    have h : Continuous a := ha.isEmbedding.continuous
    change Continuous (fun p : unitInterval × Slice => (p.2.1,p.2.2 - p.1.val • (a p.2.1).2))
    fun_prop
  map_zero_left x := by change (x.1,x.2-(0:ℝ) • (a x.1).2) = x; simp
  map_one_left _ := rfl

variable (height : ∀ t, 1 ≤ |t| → (a t).1 = t)

/-- The graph heights on the tails may be arbitrary smooth functions. Only
the longitudinal coordinate is required to agree with the parameter there. -/
def straightenedArc : LongArc :=
  LongArc.ofEmbedding (tailShear a ha 1 ∘ a)
    ⟨ha.isImmersion.comp_diffeomorph _,(tailShear a ha 1).toHomeomorph.isEmbedding.comp ha.isEmbedding⟩
    (by
      intro t ht
      change ((a t).1, (a t).2 - (1:ℝ) • (a (a t).1).2) = (t,0)
      rw [height t ht]
      simp)

/-- Ambient isotopy preserves the entire open complement. -/
def straightenedComplement : OpenComplement (straightenedArc a ha height).arc ≃ₜ OpenComplement a := by
  let e := (tailShear a ha 1).toHomeomorph
  let h := e.image (range a)ᶜ
  have he : e '' (range a)ᶜ = (range (straightenedArc a ha height).arc)ᶜ := by
    rw [e.image_compl,← range_comp]
    rfl
  exact (h.trans (Homeomorph.setCongr he)).symm

/-- A smooth height-parametrized representative of the punctured knot now
gives a straight-ended arc with the original classical knot complement. -/
def classicalComplementOfHeight (K : ClassicalKnot) (p : StandardSphere 1)
    (L : Euclid 1 ≃L[ℝ] ℝ) (J : Euclid 3 ≃L[ℝ] Slice)
    (image_eq : range a = range (puncturedKnot K p L J)) :
    OpenComplement (straightenedArc a ha height).arc ≃ₜ OpenComplement K.val :=
  (straightenedComplement a ha height).trans
    ((Homeomorph.setCongr (congrArg (fun s : Set Slice => sᶜ) image_eq)).trans
      (puncturedComplement K p L J))

end EmbeddedSurfaces.Geometry.Rim
