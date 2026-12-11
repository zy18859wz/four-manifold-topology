import SurfaceConcordance.NineIndex
import SurfaceConcordance.EightProposition

/-! Apply the free-factor calculation to the based homomorphisms of
both embeddings produced in Proposition 8.1 in the full compact ambient. -/
noncomputable section
namespace SurfaceConcordance.CompactExample
open Geometric Set Topology Sum Sum.Glue Sum.Glue.Six GraphBuild.Stabilize Band.Family
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z]

theorem index_facts_of_cast (g : C(S,Z)) (v : S) {x : Z} (e : g v = x)
    (inj : Function.Injective (FundamentalGroup.mapOfEq g e))
    (idx : (FundamentalGroup.mapOfEq g e).range.index = 2) :
    Function.Injective (FundamentalGroup.map g v) ∧ (FundamentalGroup.map g v).range.index = 2 := by
  subst x
  have eq : FundamentalGroup.mapOfEq g (rfl : g v = g v) = FundamentalGroup.map g v := by
    ext a
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  exact eq ▸ And.intro inj idx

theorem Images.index_facts {Y : Type} [TopologicalSpace Y] {F G : C(S,Z)} {v : S}
    {π : C(S,Y)} {χ : FundamentalGroup Y (π v) →* Bit}
    (h : Images F G v π χ) (r : Bool) :
    Function.Injective (FundamentalGroup.map (if r then G else F) v) ∧
    (FundamentalGroup.map (if r then G else F) v).range.index = 2 := by
  obtain ⟨e,η,same,inj,inj',_,idx,_,_⟩ := h
  cases r with
  | false => exact ⟨inj,idx⟩
  | true => exact index_facts_of_cast G v e inj' (same ▸ idx)

def IndexConclusions {G : Type} [Group G] (H : Subgroup G) {k : ℕ}
    (P : Fin k → Type) [∀ i,TopologicalSpace (P i)] (p : ∀ i,P i) : Prop :=
  ((∀ i,SimplyConnectedSpace (P i)) → H.index = 2 ∧ H.Normal) ∧
  ((∃ i,Nontrivial (FundamentalGroup (P i) (p i))) → ¬ H.Normal ∧ Infinite (G ⧸ H))

variable [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S]
variable [T2Space Z] [CompactSpace Z] [ConnectedSpace Z] [ChartedSpace (EuclideanHalfSpace 4) Z]
variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
variable {Y : Type} [TopologicalSpace Y] {π : C(S,Y)}
    {F G : C(S,Z)} {v : S} {χ : FundamentalGroup Y (π v) →* Bit}
    {k : ℕ} {P : Fin k → Type} [∀ i,TopologicalSpace (P i)] [∀ i,T2Space (P i)]
    [∀ i,ConnectedSpace (P i)] [∀ i,ChartedSpace (Euc 4) (P i)]
    [∀ i,IsManifold (𝓡 4) ∞ (P i)] [∀ i,SecondCountableTopology (P i)]
    {B : ∀ i,Disks 4 Unit (P i)} {ψ : Fin k → Rim ≃ₜ Rim}

/-- Any actual further sequence retaining the two surface maps. The
initial image identification and genus are conclusions of Proposition 8.1.
The final group and quotient are at the literal image of the marked point. -/
theorem index_after_sums (h : Images F G v π χ) {g : ℕ} (hg : 1 ≤ g) (gen : HasSurfaceGenus v g)
    (p : ∀ i,P i) (smooth : ∀ i,DiskSmooth (𝓡 4) ((B i).e ()))
    (u w : C(S,W))
    (seq : Sequence (S:=fun _ : Bool => S) (fun r => ⇑(if r then G else F))
      k P B ψ W (fun r => ⇑(if r then w else u))) (r : Bool) :
    IndexConclusions (FundamentalGroup.map (if r then w else u) v).range P p := by
  let a := if r then G else F
  let b := if r then w else u
  obtain ⟨inj,idx⟩ := h.index_facts r
  obtain ⟨K,D,pt,ac,bc,keep⟩ := seq.presentation (𝓡∂ 4) (𝓡∂ 4) p smooth r v
  have eq := protected_hom a b v D pt ac bc (keep r)
  simp only [map_at_refl] at eq
  have into := D.fillOld.into_injective D.inj_old
  let Fg := FundamentalGroup.map b v
  change IndexConclusions Fg.range P p
  constructor
  · intro sc
    have triv (i) : Subsingleton (FundamentalGroup (P i) (p i)) := by
      letI := sc i
      infer_instance
    have two : Fg.range.index = 2 := by
      dsimp only [Fg]
      rw [eq,MonoidHom.range_comp,Subgroup.index_map_of_bijective (f:=D.fillOld.into)
        (old_bijective D triv)]
      exact idx
    exact ⟨two,Subgroup.normal_of_index_eq_two two⟩
  · intro nontriv
    haveI := surface_group_infinite v g hg gen
    have ib : Function.Injective Fg := by rw [show Fg = _ from eq]; exact into.comp inj
    letI : Infinite Fg.range := Infinite.of_injective Fg.rangeRestrict
      (fun x y e => ib (congrArg Subtype.val e))
    apply index_after_nontrivial D Fg.range _ nontriv
    rintro y ⟨x,rfl⟩
    apply (D.fillOld.into_range.trans D.marked).le
    exact ⟨_,(DFunLike.congr_fun eq x).symm⟩

end SurfaceConcordance.CompactExample
