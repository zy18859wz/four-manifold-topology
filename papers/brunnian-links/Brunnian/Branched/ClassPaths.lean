module

public import Brunnian.Branched.Transport

/-!
# Path transport and connectedness of the discrete bundle

A path acts on a sheet by applying the class of each initial segment.
Inside a chart the next segment is homotopic to the chosen change of
frame, so this prescription defines a continuous path in the total space.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Neighborhoods
open CategoryTheory Function Set Filter Topology
open FundamentalGroup Path.Homotopic.Quotient

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (N : Neighborhoods X) {x y : X}

/-- On short subpaths the coordinate change is actual path transport. -/
theorem across_path (γ : Path x y) (t : unitInterval) :
    ∀ᶠ s in 𝓝 t, N.across (γ s) (γ t) (γ s) = .mk (γ.subpath s t) := by
  have h : γ ⁻¹' N.patch (γ t) ∈ 𝓝 t :=
    γ.continuous.continuousAt ((N.isOpen _).mem_nhds (N.center _))
  obtain ⟨a,c,ht,hac,hs⟩ := exists_Icc_mem_subset_of_mem_nhds h
  filter_upwards [hac] with s hsc
  rw [across,radial_self,refl_trans]
  refine (N.radial_within (γ t) (hs hsc)).symm.path_class_eq ⟨_,?_,rfl⟩ (N.simple _)
  rw [← range_subset_iff,Path.range_subpath]
  exact image_subset_iff.mpr ((uIcc_subset_Icc hsc ht).trans hs)

variable [LocallyPathConnectedSpace X]
    (b : X) (F : Type) [TopologicalSpace F] [DiscreteTopology F]
    [MulAction (FundamentalGroup X b) F]

def travel (γ : Path x y) (q : F) (t : unitInterval) : (N.core b F).TotalSpace :=
  N.point b F (γ t) (N.word b (.mk (γ.subpath 0 t)) • q)

theorem travel_continuous (γ : Path x y) (q : F) : Continuous (N.travel b F γ q) := by
  refine continuous_iff_continuousAt.mpr (fun t => ?_)
  refine ((N.core b F).localTriv (γ t)).continuousAt_of_comp_left
    γ.continuous.continuousAt (N.center _) ?_
  have hc : Continuous (fun s => (γ s,N.word b (.mk (γ.subpath 0 t)) • q)) :=
    γ.continuous.prodMk continuous_const
  refine hc.continuousAt.congr ?_
  filter_upwards [N.across_path γ t] with s hs
  change (γ s,N.word b (.mk (γ.subpath 0 t)) • q) =
    (γ s,N.word b (N.across (γ s) (γ t) (γ s)) • (N.word b (.mk (γ.subpath 0 s)) • q))
  rw [hs,← mul_smul,← word_trans,Path.Homotopic.mk_subpath_trans_mk_subpath]

def liftPath (γ : Path x y) (q : F) :
    Path (N.point b F x q) (N.point b F y (N.word b (.mk γ) • q)) where
  toFun := N.travel b F γ q
  continuous_toFun := N.travel_continuous b F γ q
  source' := by rw [travel,Path.subpath_self,mk_refl,word_refl,one_smul,γ.source]
  target' := by rw [travel,Path.subpath_zero_one,mk_cast,word_cast,γ.target]

theorem connected (q₀ : F) (h : ∀ q : F, ∃ g : FundamentalGroup X b, g • q₀ = q) :
    PathConnectedSpace (N.core b F).TotalSpace := by
  let u := N.point b F b q₀
  have hu : ∀ v, Joined u v := by
    rintro ⟨x,q⟩
    obtain ⟨g,hg⟩ := h q
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective (g.asHom.trans (N.radial b x))
    have he : N.word b (.mk γ) • q₀ = q := by
      rw [hγ,word_trans,word_radial,word_loop,one_mul,hg]
    change Joined u (N.point b F x q)
    rw [← he]
    exact ⟨N.liftPath b F γ q₀⟩
  exact ⟨⟨u⟩,fun v w => (hu v).symm.trans (hu w)⟩

/-- The subgroup at a point is precisely its stabilizer in the original action. -/
theorem range_iff (q : F) (g : FundamentalGroup X b) :
    g ∈ (FundamentalGroup.map (N.projection b F) (N.point b F b q)).range ↔ g • q = q := by
  let u := N.point b F b q
  have hp : IsCoveringMap (N.projection b F) := N.covers b F
  have he (γ : Path.Homotopic.Quotient b b) :
      hp.monodromy γ ⟨u,rfl⟩ = ⟨N.point b F b (N.word b γ • q),rfl⟩ := by
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    refine (Branched.projected_paths _ hp _ _ _).mpr ⟨.mk (N.liftPath b F p q),?_⟩
    rfl
  refine (Branched.pointed_image _ hp u g).trans ?_
  change hp.monodromy (show Path.Homotopic.Quotient b b from g.asHom) ⟨u,rfl⟩ = ⟨u,rfl⟩ ↔ _
  rw [he,Subtype.ext_iff]
  change N.point b F b (N.word b g.asHom • q) = N.point b F b q ↔ _
  rw [word_loop]
  exact ⟨fun h => congrArg (fun z : (N.core b F).TotalSpace => (show F from z.2)) h,
    congrArg (N.point b F b)⟩

end Brunnian.Classifying.Neighborhoods
