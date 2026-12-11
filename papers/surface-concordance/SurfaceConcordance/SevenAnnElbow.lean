import SurfaceConcordance.SevenAnnBend

/-! The embedded elbow block in the original quotient. Its final face
lies on the torus and it is otherwise disjoint from that surface. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem bend_interval (t : I) (w : Width) : bendX t w ∈ Ico (-1/2:ℝ) (-1/2+1) := by
  constructor <;> linarith [w.property.1,bendX_lower t w,bendX_upper t w]

theorem bend_tile_mem (z : Ann × Width) : (ang (bendX z.1.1 z.2),z.1.2) ∈ puncture :=
  .inl ⟨⟨_,by constructor <;>
    linarith [z.2.property.1,bendX_lower z.1.1 z.2,bendX_upper z.1.1 z.2],rfl⟩,mem_univ _⟩

def bendTile : C(Ann × Width,Tile) :=
  ⟨fun z => ⟨_,bend_tile_mem z⟩,
    ((ang.continuous.comp (show Continuous fun z : Ann × Width => bendX z.1.1 z.2 by
      unfold bendX; fun_prop)).prodMk continuous_fst.snd).subtype_mk bend_tile_mem⟩

def bendHeight : C(Ann × Width,I) :=
  ⟨fun z => ⟨_,bendY_range z.1.1 z.2⟩,
    (show Continuous fun z : Ann × Width => bendY z.1.1 z.2 by
      unfold bendY; fun_prop).subtype_mk (fun z => bendY_range z.1.1 z.2)⟩

def elbowBlock : C(Ann × Width,Q) :=
  ⟨fun z => (doubleTile.L (bendTile z),bendHeight z),
    (doubleTile.L.continuous.comp bendTile.continuous).prodMk bendHeight.continuous⟩

theorem bend_tile_eq {a b : Ann × Width} (e : bendTile a = bendTile b) :
    bendX a.1.1 a.2 = bendX b.1.1 b.2 ∧ a.1.2 = b.1.2 := by
  exact ⟨(AddCircle.coe_eq_coe_iff_of_mem_Ico (a:= -1/2) (p:=1)
    (bend_interval a.1.1 a.2) (bend_interval b.1.1 b.2)).mp
      (congrArg (fun x : Tile => x.1.1) e),congrArg (fun x : Tile => x.1.2) e⟩

theorem elbowBlock_emb : IsClosedEmbedding elbowBlock := by
  apply elbowBlock.continuous.isClosedEmbedding
  intro a b e
  obtain ⟨p,q⟩ := Prod.mk.inj e
  obtain ⟨x,u⟩ := bend_tile_eq (doubleTile.inj_left p)
  obtain ⟨t,w⟩ := bend_inj x (congrArg (fun t : I => t.val) q)
  exact Prod.ext (Prod.ext t u) w

theorem elbowBlock_center (z : Ann) : elbowBlock (z,zeroW) = elbow z := by
  refine Prod.ext (congrArg doubleTile.L (Subtype.ext (Prod.ext (congrArg ang ?_) rfl)))
    (Subtype.ext ?_)
  · change bendX z.1 zeroW = offsetToward z.1
    unfold bendX offsetToward
    change (0:ℝ) + (3/16-0) * (2 * max (z.1.val - 1/2) 0) = _
    ring
  · change 1 - min z.1.val (1/2) * (1-2*(0:ℝ)) = 1 - min z.1.val (1/2)
    ring

theorem elbowBlock_start (u : Cycle) (w : Width) :
    elbowBlock ((0,u),w) = topAnn (crossW w,u) := by
  refine Prod.ext (congrArg doubleTile.L (Subtype.ext (Prod.ext ?_ rfl))) (Subtype.ext ?_)
  · change ang (bendX 0 w) = longitude (crossW w)
    rw [longitude_crossW]
    apply congrArg ang
    norm_num [bendX]
  · exact (bend_top 0 w).mpr rfl

theorem bend_tile_last (u : Cycle) (w : Width) :
    bendTile ((1,u),w) = parallelTile (Concat.mid,u) := by
  apply Subtype.ext
  refine Prod.ext (congrArg ang ?_) rfl
  change bendX 1 w = 5/32+(1:ℝ)/2/16
  rw [(bend_end 1 w).mpr rfl]
  norm_num

theorem elbowBlock_meets (a : Ann) (w : Width) :
    includeQ (elbowBlock (a,w)) ∈ range torusMap ↔ a.1 = 1 := by
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨t,ht⟩ := torus_fold z
    have q : elbowBlock (a,w) = (c₀ z.1,t) :=
      attach.inj_left ((congrArg fold e.symm).trans ht)
    have ee : bendTile (a,w) = parallelTile (Concat.mid,z.1) :=
      doubleTile.inj_left (congrArg (fun y : Q => y.1) q)
    have eq := (bend_tile_eq (ee.trans (bend_tile_last z.1 w).symm)).1
    exact (bend_end a.1 w).mp (eq.trans ((bend_end 1 w).mpr rfl))
  · intro e
    let t := bendHeight (a,w)
    refine ⟨(a.2,ang ((t:ℝ)/2)),(torus_left a.2 t).trans ?_⟩
    apply congrArg includeQ
    refine Prod.ext (congrArg doubleTile.L ?_) rfl
    have ae : a = (1,a.2) := Prod.ext e rfl
    exact (bend_tile_last a.2 w).symm.trans
      (congrArg (fun b => bendTile (b,w)) ae.symm)

theorem elbow_wide : WideAnn elbow (range torusMap) := by
  refine ⟨elbowBlock,elbowBlock_emb,elbowBlock_center,elbowBlock_start,?_,elbowBlock_meets⟩
  intro a w
  exact ⟨fun e => (bend_top a.1 w).mp (congrArg (fun t : I => t.val) e),
    fun e => Subtype.ext ((bend_top a.1 w).mpr e)⟩

end SurfaceConcordance.GraphBuild.Cyclic
