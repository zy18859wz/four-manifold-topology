import SurfaceConcordance.MoveProduct

/-! Recover the open annulus of the original surface from the actual
overlap in the spatial tubular chart. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}


theorem Patch.Etale.openMap {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Euc n) Y] {p : D → Y}
    (h : Patch.Etale (n:=n) p) : IsOpenMap p := by
  intro U op
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨q,hq,qx,r,_⟩ := h.inverse x
  have hu : U ∈ 𝓝 (q (p x)) := by rw [qx]; exact op.mem_nhds hx
  filter_upwards [hq.continuousAt.preimage_mem_nhds hu,r] with y hy hr using ⟨q y,hy,hr⟩

theorem open_from_cover {D Y Z : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    [TopologicalSpace Z] {π : D → Y} {j : Y → Z}
    (cp : Continuous π) (sp : Function.Surjective π) (op : IsOpenMap (j ∘ π)) : IsOpenMap j := by
  intro U h
  simpa only [image_comp, image_preimage_eq _ sp] using op _ (h.preimage cp)

def wrap (z : FourSpace) : Chart := (z.1,z.2)

theorem wrap_surj : Function.Surjective wrap := by
  rintro ⟨x,s⟩
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨(u,s),rfl⟩

theorem wrap_quotient : IsQuotientMap wrap :=
  ((AddCircle.isLocalHomeomorph_coe (1:ℝ)).isOpenMap.prodMap
    (Homeomorph.refl (ℝ × ℝ × ℝ)).isOpenMap).isQuotientMap (by change Continuous wrap; unfold wrap; fun_prop)
    wrap_surj

def rim (z : Plane) : FourSpace := (z.1,z.2,1,0)
def forget (z : FourSpace) : Plane := (z.1,z.2.1)

theorem rim_smooth : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) ∞ rim :=
  (show ContDiff ℝ ∞ rim by unfold rim; fun_prop).contMDiff

theorem rim_rank (x : Plane) :
    Function.Injective (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) rim x) := by
  have hs := (show ContDiff ℝ ∞ forget by unfold forget; fun_prop).contMDiff
  have d := mfderiv_comp x (hs.mdifferentiable (by simp) (rim x))
    (rim_smooth.mdifferentiable (by simp) x)
  rw [show forget ∘ rim = id from rfl,mfderiv_id] at d
  intro v w h
  have a := congrArg (mfderiv 𝓘(ℝ,FourSpace) 𝓘(ℝ,Plane) forget (rim x)) h
  rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,← d] at a
  exact a

variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] [T2Space S] [T2Space X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]

theorem from_overlap (ef : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (P : Chart → X) (smooth : Patch.Etale (n:=4) (P ∘ wrap))
    (pairs : ∀ y z, P y = P z ↔ z = y ∨ z = deck y)
    (hit : ∀ z, P z ∈ range f ↔ z.2.2.2 = 0 ∧ (z.2.2.1 = -1 ∨ z.2.2.1 = 1)) :
    ∃ B : Patch f, B.Smooth ∧ (B.P : Chart → X) = P := by
  have hp : Continuous P := wrap_quotient.continuous_iff.mpr smooth.smooth.continuous
  have ha (z : Cylinder) : P (Patch.base z) ∈ range f := (hit _).mpr ⟨rfl,Or.inr rfl⟩
  choose j eq using ha
  have inj : Function.Injective j := by
    intro y z e
    have a := (eq y).symm.trans ((congrArg f e).trans (eq z))
    rcases (pairs _ _).mp a with h|h
    · exact (congrArg (fun z : Chart => (z.1,z.2.1)) h).symm
    · have bad : (1:ℝ) = -1 := congrArg (fun z : Chart => z.2.2.1) h
      norm_num at bad
  have ae : (f : S → X) ∘ (j ∘ angular) = (P ∘ wrap) ∘ rim := funext (fun z => eq (angular z))
  have et : Patch.Etale (n:=2) (j ∘ angular) := by
    refine External.immersion_corestriction plane_dim _ ef _ ?_ ?_ <;> rw [ae]
    · exact smooth.smooth.comp rim_smooth
    intro x
    rw [mfderiv_comp x (smooth.smooth.mdifferentiable (by simp) _)
      (rim_smooth.mdifferentiable (by simp) _)]
    exact (smooth.injective _).comp (rim_rank _)
  have cj : Continuous j :=
    (angular_open.isQuotientMap angular_cont angular_surj).continuous_iff.mpr et.smooth.continuous
  have op : IsOpenEmbedding j := .of_continuous_injective_isOpenMap cj inj
    (open_from_cover angular_cont angular_surj et.openMap)
  have clean (z : S) (hz : f z ∈ range P) : z ∈ range j := by
    obtain ⟨⟨x,s,u,v⟩,h⟩ := hz
    have hh : v = 0 ∧ (u = -1 ∨ u = 1) := (hit _).mp ⟨z,h.symm⟩
    obtain ⟨rfl,rfl|rfl⟩ := hh
    · refine ⟨(x+half,-s),ef.isEmbedding.injective ((eq _).trans (Eq.trans ?_ h))⟩
      exact ((pairs _ _).mpr (Or.inr (by simp [Patch.base,deck]))).symm
    exact ⟨(x,s),ef.isEmbedding.injective ((eq _).trans h)⟩
  exact ⟨⟨⟨j,cj⟩,op,⟨P,hp⟩,pairs,eq,clean⟩,⟨et,smooth⟩,rfl⟩

end SurfaceConcordance.Band
