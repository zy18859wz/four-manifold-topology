import SurfaceConcordance.SevenRotateCorrection
import SurfaceConcordance.Aspherical
import SurfaceConcordance.ImageAppend

/-! Use the marked comparison directly in a boundaryless aspherical
ambient. The correcting track may be continuous, as may the competitors
for image concordance in all three ambient spaces. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Separation.Rotate
open Band Band.Family Set Topology Geometric Manifold CircleCount
open scoped Manifold ContDiff symmDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    {f g k : C(S,X)} {v : S} {x : X} {b : Path x (f v)}
    (C : SubgroupCover x (surfaceImage f v b)) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (eg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)

theorem direct_append (A : Track f k) (B : Track k g) (reg : Generic A)
    (ki : Function.Injective k) (sk : ContMDiff (𝓡 2) (𝓡 4) ∞ k)
    (emb : Function.Injective B.map) :
    ((markedValue C ef.isEmbedding.injective eg.isEmbedding.injective ef.contMDiff eg.contMDiff
      (Concat.concat A B)).support.card : ℕ∞) ≤ totalCrossings A := by
  let p := C.projection
  let hp := C.covering
  let F := C.preferred f v b
  let hf := (C.preferred_spec f v b).2.1
  let G := A.terminalLift p hp F hf
  let hg := A.terminalLift_projects p hp F hf
  let L := A.liftFrom p hp F hf
  let hL := A.liftFrom_projects p hp F hf
  let _ := covered_hausdorff hp
  let _ := different_lc A L ef.isEmbedding.injective ki reg
  let _ := SpatialCount.finite_crossed p C.point A.map L hL hp
  let d := SpatialCount.mapLabel p C.point A.map L hL
  have le := card_coordinates_le_total d (genericVector d).support
    (fun _ h => Finsupp.mem_support_iff.mp h)
  have zz := continuousQLift_zero_embedded B p C.point hp G hg ki
    eg.isEmbedding.injective sk eg.contMDiff emb
  unfold markedValue
  rw [SubgroupCover.transport_card,continuousQLift_concat A B p C.point hp F G hf hg
    ef.isEmbedding.injective ki eg.isEmbedding.injective ef.contMDiff sk eg.contMDiff rfl,
    zz,add_zero,continuousQLift_of_generic A p C.point hp F hf ef.isEmbedding.injective ki
      ef.contMDiff sk reg]
  exact le

variable [ConnectedSpace X] (asph : HasContractibleCover X)
    {n : ℕ} (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (pi : Function.Injective (FundamentalGroup.map f v)) (m : EndMark f g v b C)
    (T : Track f g) (mark : m.IsMarked T)
    (D : ℕ+ ↪ Coordinate (surfaceImage f v b)) (L R : Finset ℕ+)
    (value : markedValue C ef.isEmbedding.injective eg.isEmbedding.injective ef.contMDiff
      eg.contMDiff T = ∑ i ∈ L ∆ R, Finsupp.single (D i) 1)

include asph hn genus pi mark value in
theorem coordinates (U : Track f g) (hu : m.IsMarked U) :
    (L ∆ R).map D ⊆ (markedValue C ef.isEmbedding.injective eg.isEmbedding.injective
      ef.contMDiff eg.contMDiff U).support := by
  classical
  let q := markedValue C ef.isEmbedding.injective eg.isEmbedding.injective ef.contMDiff eg.contMDiff
  have mc := marked_indeterminacy C ef.isEmbedding.injective eg.isEmbedding.injective
    ef.contMDiff eg.contMDiff m T mark
  have mem : q U ∈ {w | ∃ B : Track f g, m.IsMarked B ∧ q B = w} := ⟨U,hu,rfl⟩
  have trivial := indeterminacy_eq_bot_of_embedding C asph n hn genus pi ef
  change q U ∈ {w | ∃ B : Track f g, m.IsMarked B ∧
    markedValue C ef.isEmbedding.injective eg.isEmbedding.injective ef.contMDiff eg.contMDiff B = w} at mem
  rw [mc,trivial] at mem
  obtain ⟨r,hr,eq⟩ := mem
  rw [AddSubgroup.mem_bot.mp hr,add_zero,value] at eq
  intro d hd
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hd
  change D i ∈ (q U).support
  rw [Finsupp.mem_support_iff,eq,Finset.sum_apply',Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro j _ ne
    exact Finsupp.single_eq_of_ne (Ne.symm (D.injective.ne ne))

variable (correct : ∀ (φ : S ≃ₜ S) (A : Track f (g.comp (homeoMap φ))),
    ∃ B : Track (g.comp (homeoMap φ)) g, Function.Injective B.map ∧
      m.IsMarked (Concat.concat A B))

include asph hn genus pi mark value correct in
theorem least (reg : Generic T) (count : totalCrossings T = ((L ∆ R).card : ℕ∞)) :
    cW f g = ((L ∆ R).card : ℕ∞) ∧ IsLeast (imageCounts f g) ((L ∆ R).card : ℕ∞) := by
  have best : IsLeast (imageCounts f g) ((L ∆ R).card : ℕ∞) := by
    refine ⟨count ▸ value_mem T reg,?_⟩
    rintro _ ⟨φ,A,ha,rfl⟩
    obtain ⟨B,bi,mb⟩ := correct φ.toHomeomorph A
    have sub := coordinates C ef eg asph hn genus pi m T mark D L R value _ mb
    have bd := Finset.card_le_card sub
    rw [Finset.card_map] at bd
    exact (Nat.cast_le.mpr bd).trans (direct_append C ef eg A B ha
      (eg.isEmbedding.injective.comp φ.injective) (eg.contMDiff.comp φ.contMDiff) bi)
  exact ⟨best.csInf_eq,best⟩

include asph hn genus pi mark value correct in
theorem no_products (diff : L ≠ R) (φ : S ≃ₜ S) :
    (∀ A : Track f (g.comp (homeoMap φ)), ¬ Function.Injective A.map) ∧
    (∀ P : Track (zeroSection (E:=ℝ) f) (zeroSection (E:=ℝ) (g.comp (homeoMap φ))),
      ¬ Function.Injective P.map) ∧
    (∀ P : Track (zeroSection (E:=AddCircle (1:ℝ)) f)
        (zeroSection (E:=AddCircle (1:ℝ)) (g.comp (homeoMap φ))), ¬ Function.Injective P.map) := by
  have bad (A : Track f (g.comp (homeoMap φ))) (u : C(S × I,ℝ))
      (inj : Function.Injective fun z => (A.map z,u z)) : False := by
    obtain ⟨B,emb,hb⟩ := correct φ A
    obtain ⟨r,hr⟩ := append_height A B (eg.isEmbedding.injective.comp φ.injective) emb u inj
    have sub := coordinates C ef eg asph hn genus pi m T mark D L R value _ hb
    have zz : markedValue C ef.isEmbedding.injective eg.isEmbedding.injective ef.contMDiff
        eg.contMDiff (Concat.concat A B) = 0 := by
      unfold markedValue
      rw [continuousQLift_zero_real _ _ _ _ _ _ _ _ _ _ r hr,map_zero]
    obtain ⟨i,hi⟩ := Finset.symmDiff_nonempty.mpr diff
    have mem := sub (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
    simp [zz] at mem
  refine ⟨fun A inj => bad A (.const _ 0) (fun _ _ e => inj (congrArg Prod.fst e)),
    fun P inj => bad (forgetExtra P) (extraHeight P) (forgetExtra_injective P inj),?_⟩
  intro P inj
  obtain ⟨h,proj,_,_⟩ := exists_real_height_rel ((extraHeight P).comp .prodSwap) ∅
    (extraHeight_zero P) (by simp)
  apply bad (forgetExtra P) (h.comp .prodSwap)
  intro a c e
  exact forgetExtra_injective P inj (Prod.ext (congrArg (fun q : (X × I) × ℝ => q.1) e)
    ((proj (a.2,a.1)).symm.trans ((congrArg (fun r : ℝ => (r : AddCircle (1:ℝ)))
      (congrArg Prod.snd e)).trans (proj (c.2,c.1)))))

end SurfaceConcordance.GraphBuild.Separation.Rotate
