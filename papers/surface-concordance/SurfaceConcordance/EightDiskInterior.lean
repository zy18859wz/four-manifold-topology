import SurfaceConcordance.EightDiskReady

/-! The actual open disk bundle retracts to the same zero section. -/
noncomputable section
namespace SurfaceConcordance.DiskBundle.Double
open Band Band.Family Geometric Set Topology Manifold Filter SmoothInterior
open scoped Manifold ContDiff ComplexConjugate
set_option linter.style.haveILetI false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    {π : C(E,B)} (D : Double π)

theorem connected [ConnectedSpace E] : ConnectedSpace D.Total := by
  letI : ConnectedSpace Disk := isConnected_iff_connectedSpace.mp
    ⟨⟨0,Metric.mem_closedBall_self zero_le_one⟩,(convex_closedBall _ _).isPreconnected⟩
  exact D.surj.connectedSpace D.continuous_q

theorem shrink_inside (r : I) (z : Disk) (hz : ‖z.val‖ < 1) : ‖(shrink r z).val‖ < 1 := by
  have b : ‖1 - (r.val : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr r.property.2)]
    exact sub_le_self _ r.property.1
  change ‖(1 - (r.val : ℂ)) * z.val‖ < 1
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) b).trans_lt hz

theorem interior_retraction [T2Space E]
    [ChartedSpace (EuclideanHalfSpace 4) D.Total] [IsManifold (𝓡∂ 4) ∞ D.Total]
    (inter : ∀ a : E × Disk, D.q a ∈ (𝓡∂ 4).interior D.Total ↔ ‖a.2.val‖ < 1) :
    let X := space (𝓡∂ 4) D.Total
    let ρ := D.projection.comp (SmoothInterior.inclusion (𝓡∂ 4) D.Total)
    ∃ σ : C(B,X), Nonempty ((ContinuousMap.id X).Homotopy (σ.comp ρ)) ∧
      ρ.comp σ = ContinuousMap.id B := by
  let X := space (𝓡∂ 4) D.Total
  let ρ := D.projection.comp (SmoothInterior.inclusion (𝓡∂ 4) D.Total)
  have zero (b : B) : D.zeroSection b ∈ X := by
    obtain ⟨x,rfl⟩ := D.onto b
    rw [D.zero_over]
    exact (inter (x,pos 0)).mpr (by simp [pos])
  let σ : C(B,X) := ⟨fun b => ⟨D.zeroSection b,zero b⟩,D.zeroSection.continuous.subtype_mk _⟩
  have stays (r : I) (x : D.Total) (hx : x ∈ X) : D.contract (r,x) ∈ X := by
    obtain ⟨⟨e,z⟩,rfl⟩ := D.surj x
    exact (inter (e,shrink r z)).mpr (shrink_inside r z ((inter (e,z)).mp hx))
  let H : (ContinuousMap.id X).Homotopy (σ.comp ρ) :=
    { toFun := fun p => ⟨D.contract (p.1,p.2.val),stays _ _ p.2.property⟩
      continuous_toFun := (D.contract.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (D.contract.apply_zero x.val)
      map_one_left := fun x => Subtype.ext (D.contract.apply_one x.val) }
  exact ⟨σ,⟨H⟩,ContinuousMap.ext fun b => DFunLike.congr_fun D.section_id b⟩

variable [ChartedSpace (Euc 2) E] [IsManifold (𝓡 2) ∞ E]
    [T2Space E] [SecondCountableTopology E] [CompactSpace E] [PathConnectedSpace E]

def Prepared : Prop :=
  CompactSpace D.Total ∧ ConnectedSpace D.Total ∧ SecondCountableTopology D.Total ∧
  HasContractibleCover D.Total ∧
  ∃ chart : ChartedSpace (EuclideanHalfSpace 4) D.Total, letI := chart
  ∃ man : IsManifold (𝓡∂ 4) ∞ D.Total, letI := man
    Nonempty (InteriorOrientation (𝓡∂ 4) D.Total) ∧
    ((𝓡∂ 4).boundary D.Total).Nonempty ∧
    (∀ a : E × Disk, D.q a ∈ (𝓡∂ 4).interior D.Total ↔ ‖a.2.val‖ < 1) ∧
    letI := euclidean (𝓡∂ 4) D.Total
    D.Ready (SmoothInterior.inclusion (𝓡∂ 4) D.Total)

theorem prepared_of_tube (o : OrientedAtlas 2 E) (rev : D.Reverses o)
    (deck_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ D.deck) (asph : HasContractibleCover B)
    (j : C(Cylinder,E)) (inj : Function.Injective j)
    (equiv : ∀ z,j (twist z) = D.deck (j z))
    (et : Patch.Etale (n:=2) (j ∘ angular)) : D.Prepared := by
  obtain ⟨sc,ch,man,ori,bd,inter,l,lifted,loc⟩ := D.disk_domain o rev deck_smooth
  letI := sc
  letI := ch
  letI := man
  letI := euclidean (𝓡∂ 4) D.Total
  letI := manifold (𝓡∂ 4) D.Total
  obtain ⟨σ,⟨contract⟩,sec⟩ := D.interior_retraction inter
  exact ⟨D.compact,D.connected,sc,D.aspherical asph,ch,man,ori,bd,inter,
    D.ready_of_tube _ (openEmbedding (𝓡∂ 4) D.Total).isEmbedding σ contract sec
      l lifted loc j inj equiv et⟩

end SurfaceConcordance.DiskBundle.Double
