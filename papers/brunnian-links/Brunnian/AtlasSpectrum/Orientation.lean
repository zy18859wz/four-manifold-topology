module

public import Brunnian.AtlasSpectrum.Frames

/-!
# Comparison of orientability

Representatives of a fixed volume form on tangent velocities comprise
a convex set of ambient alternating forms. Local choices from the
atlas thus give a continuous global representative by a partition of
unity. Nonvanishing persists because evaluation on velocities is fixed.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Realization
open Set Function Filter Topology Atlas

variable {E : Type} [TopologicalSpace E] {A : Atlas 4 E} (P : Realization A)

theorem orientable_of_embedded (h : Brunnian.Orientable P.body.pts) : A.Orientable := by
  obtain ⟨ω⟩ := h
  let F (x : E) (γ : Fin 4 → ℝ → E) :=
    ω.volume (P.point x) (fun j => deriv (P.point ∘ γ j) 0)
  have eq (x : E) (γ : Fin 4 → ℝ → E) {v : Fin 4 → V} (hd : Derivatives P.point γ v) :
      F x γ = ω.volume (P.point x) v :=
    congrArg (ω.volume (P.point x)) (funext fun j => (hd j).deriv)
  refine ⟨⟨F,?_,?_⟩⟩
  · intro i
    obtain ⟨L,hL,k⟩ := P.coord_frame i
    refine ⟨fun x => (ω.volume (P.point x)).compLinearMap (L x).toLinearMap,?_,?_⟩
    · intro v
      apply volume_eval (ω := fun x => ω.volume (P.point x)) ?_ (fun j x => L x (v j))
      · exact fun j => (hL.mono inter_subset_right).clm_apply continuousOn_const
      · exact fun u => (ω.continuous u).comp P.embedding.continuous.continuousOn
          (fun x hx => (P.mem_interior x).mpr hx.1)
    · intro x hx γ hγ v hv
      exact eq x γ (k _ hx.2 γ hγ v hv)
  · intro x hx
    obtain ⟨v,hv,nz⟩ := ω.nonzero _ ((P.mem_interior x).mpr hx)
    obtain ⟨γ,hγ,hd⟩ := (P.velocity_iff x v).mp hv
    obtain ⟨_,_,k⟩ := P.frame_coord x
    exact ⟨γ,hγ,⟨_,k _ (A.center x) γ hγ v hd⟩,(eq x γ hd).symm ▸ nz⟩

variable (Ω : A.Orientation)

/-- Values compatible with a given intrinsic field at one point. -/
def volumesAt (x : E) : Set ((Fin 4 → V) → ℝ) :=
  {f | ∃ a : Volume, f = ⇑a ∧
    ∀ γ, Through x γ → ∀ v, Derivatives P.point γ v → f v = Ω.value x γ}

theorem volumesAt_convex (x : E) : Convex ℝ (P.volumesAt Ω x) := by
  rintro _ ⟨a,rfl,ha⟩ _ ⟨b,rfl,hb⟩ u v _ _ huv
  refine ⟨u • a + v • b,rfl,?_⟩
  intro γ hγ w hw
  change u • a w + v • b w = Ω.value x γ
  rw [ha γ hγ w hw,hb γ hγ w hw,← add_smul,huv,one_smul]

theorem volumesAt_local (i : E) :
    ∃ a : E → (Fin 4 → V) → ℝ, ContinuousOn a (A.interior ∩ (A.chart i).source) ∧
      ∀ x ∈ A.interior ∩ (A.chart i).source, a x ∈ P.volumesAt Ω x := by
  obtain ⟨L,hL,k⟩ := P.frame_coord i
  obtain ⟨ω,hω,he⟩ := Ω.chart i
  refine ⟨fun x v => ω x (fun j => L x (v j)),continuousOn_pi.mpr (fun v => ?_),?_⟩
  · exact volume_eval hω (fun j x => L x (v j))
      (fun _ => (hL.mono inter_subset_right).clm_apply continuousOn_const)
  · intro x hx
    exact ⟨(ω x).compLinearMap (L x).toLinearMap,rfl,
      fun γ hγ v hv => (he _ hx γ hγ _ (k _ hx.2 γ hγ v hv)).symm⟩

theorem continuous_volumes :
    ∃ a : E → Volume, (∀ v, ContinuousOn (fun x => a x v) A.interior) ∧
      ∀ x ∈ A.interior, ∀ γ, Through x γ → ∀ v, Derivatives P.point γ v →
        a x v = Ω.value x γ := by
  classical
  let _ := P.embedding.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric E
  let T (x : A.interior) := P.volumesAt Ω x
  have loc (x : A.interior) : ∃ U ∈ 𝓝 x, ∃ g : A.interior → (Fin 4 → V) → ℝ,
      ContinuousOn g U ∧ ∀ y ∈ U, g y ∈ T y := by
    obtain ⟨a,ha,k⟩ := P.volumesAt_local Ω x
    refine ⟨Subtype.val ⁻¹' (A.chart x).source,continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((A.chart x).open_source.mem_nhds (A.center x)),a ∘ Subtype.val,?_,
      fun y hy => k y ⟨y.property,hy⟩⟩
    exact ha.comp continuous_subtype_val.continuousOn (fun y hy => ⟨y.property,hy⟩)
  obtain ⟨g,hg⟩ := exists_continuous_forall_mem_convex_of_local (t := T)
    (fun x => P.volumesAt_convex Ω x) loc
  choose a ha he using hg
  let b (x : E) : Volume := if hx : x ∈ A.interior then a ⟨x,hx⟩ else 0
  have eq (x : A.interior) : b x.val = a x := dite_eq_left x.property
  refine ⟨b,fun v => continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
  · refine ((continuous_apply v).comp g.continuous).congr (fun x => ?_)
    change g x v = b x.val v
    rw [ha,eq]
  · intro x hx γ hγ v hv
    rw [show b x = a ⟨x,hx⟩ from eq ⟨x,hx⟩,← congrFun (ha ⟨x,hx⟩) v]
    exact he _ γ hγ v hv

theorem orientable_iff : A.Orientable ↔ Brunnian.Orientable P.body.pts := by
  refine ⟨?_,P.orientable_of_embedded⟩
  rintro ⟨o⟩
  obtain ⟨a,ha,he⟩ := P.continuous_volumes o
  have hm : MapsTo P.decode (int4 P.body.pts) A.interior := by
    intro y hy
    apply (P.mem_interior _).mp
    rwa [P.point_decode (inside_subset hy)]
  have hc : ContinuousOn P.decode (int4 P.body.pts) :=
    P.embedding.isInducing.continuousOn_iff.mpr
      (continuousOn_id.congr (fun _ hy => P.point_decode (inside_subset hy)))
  refine ⟨⟨a ∘ P.decode,fun v => (ha v).comp hc hm,?_⟩⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := P.interior.ge hy
  obtain ⟨γ,hγ,⟨w,dw⟩,nz⟩ := o.nonzero x hx
  obtain ⟨L,_,k⟩ := P.coord_frame x
  let v := fun j => L x (w j)
  have hd : Derivatives P.point γ v := k x (A.center x) γ hγ w dw
  refine ⟨v,(P.velocity_iff x v).mpr ⟨γ,hγ,hd⟩,?_⟩
  rw [comp_apply,P.decode_point,he x hx γ hγ v hd]
  exact nz

end Brunnian.Classifying.Realization
