import SurfaceConcordance.GraphSixWindow

/-! The actual extending annuli in the first thickening. For the torus
the first half is vertical and the second goes along a parallel in S. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ}

def last (hd : 0 < d) : Fin d := ⟨d-1,by omega⟩
def heightTo (k t : I) : I := unitInterval.symm (t * unitInterval.symm k)

theorem heightTo_val (k t : I) : (heightTo k t:ℝ) = 1 - (t:ℝ)*(1-(k:ℝ)) := rfl

theorem heightTo_inj {k : I} (hk : k < 1) : Function.Injective (heightTo k) := by
  intro a b e
  have ee : (heightTo k a : ℝ) = (heightTo k b : ℝ) := congrArg (fun x : I => (x:ℝ)) e
  rw [heightTo_val,heightTo_val] at ee
  have ne : 1 - (k:ℝ) ≠ 0 := (sub_pos.mpr (show (k:ℝ) < 1 from hk)).ne'
  exact Subtype.ext (mul_right_cancel₀ ne (by linarith))

theorem heightTo_end (k : I) : heightTo k 1 = k := by simp [heightTo]
theorem heightTo_start (k : I) : heightTo k 0 = 1 := by simp [heightTo]

def straight (hd : 0 < d) : C(Ann,Q) :=
  ⟨fun z => (annular (Concat.mid,z.2),heightTo (times d (last hd)) z.1),
    (annular.continuous.comp (continuous_const.prodMk continuous_snd)).prodMk
      (unitInterval.continuous_symm.comp
        (continuous_fst.mul continuous_const))⟩

theorem straight_emb (hd : 0 < d) : IsClosedEmbedding (straight hd) := by
  apply (straight hd).continuous.isClosedEmbedding
  intro z w e
  obtain ⟨h,k⟩ := Prod.mk.inj e
  exact Prod.ext (heightTo_inj (time_interior (last hd)).2 k)
    (Prod.mk.inj (annular_closed.injective h)).2

theorem straight_start (hd : 0 < d) (u : Cycle) :
    straight hd (0,u) = topAnn (Concat.mid,u) := Prod.ext rfl (heightTo_start _)

def sheetCircle (d : ℕ) : C(Cycle,↥(sheets d)) :=
  ⟨fun u => ⟨_,last_annular d (Concat.mid,u)⟩,
    ((horizontal d (d-1)).continuous.comp
      (annular.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩

theorem straight_end (hd : 0 < d) (u : Cycle) :
    includeQ (straight hd (1,u)) = inclusion d (sheetCircle d u) :=
  congrArg includeQ (Prod.ext rfl (heightTo_end (times d (last hd))))

theorem straight_meets (hd : 0 < d) (a : Ann) :
    includeQ (straight hd a) ∈ sheets d ↔ a.1 = 1 := by
  let k := times d (last hd)
  have above : k ≤ heightTo k a.1 := by
    change (k:ℝ) ≤ (heightTo k a.1:ℝ)
    rw [heightTo_val]
    nlinarith [mul_nonneg (sub_nonneg.mpr a.1.property.2) (sub_nonneg.mpr k.property.2)]
  rw [show straight hd a = (annular (Concat.mid,a.2),heightTo k a.1) from rfl,
    upper_extension hd _ _ above]
  change heightTo k a.1 = k ↔ _
  exact ⟨fun e => heightTo_inj (time_interior (last hd)).2 (e.trans (heightTo_end k).symm),
    fun e => e.symm ▸ heightTo_end k⟩

def offsetToward (t : I) : ℝ := (3/8:ℝ) * max ((t:ℝ) - 1/2) 0
theorem offsetToward_bds (t : I) : offsetToward t ∈ Icc (0:ℝ) (3/16) := by
  unfold offsetToward
  rcases le_total ((t:ℝ)-1/2) 0 with h|h
  · rw [max_eq_right h]
    norm_num
  · rw [max_eq_left h]
    constructor <;> linarith [t.property.2]

def toward : C(Ann,Tile) :=
  ⟨fun z => ⟨(ang (offsetToward z.1),z.2),.inl ⟨⟨_,by
    constructor <;> linarith [(offsetToward_bds z.1).1,(offsetToward_bds z.1).2],rfl⟩,mem_univ _⟩⟩,
   ((ang.continuous.comp (by unfold offsetToward; fun_prop)).prodMk continuous_snd).subtype_mk _⟩

theorem toward_eq {a b : Ann} (e : toward a = toward b) :
    offsetToward a.1 = offsetToward b.1 ∧ a.2 = b.2 := by
  have h (t : I) : offsetToward t ∈ Ico (0:ℝ) (0+1) :=
    ⟨(offsetToward_bds t).1,by linarith [(offsetToward_bds t).2]⟩
  exact ⟨(AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=1) (h a.1) (h b.1)).mp
    (congrArg (fun x : Tile => x.1.1) e),congrArg (fun x : Tile => x.1.2) e⟩

theorem toward_start (u : Cycle) : toward (0,u) = annularTile (Concat.mid,u) := by
  apply Subtype.ext
  refine Prod.ext (congrArg ang ?_) rfl
  change (3/8:ℝ) * max ((0:ℝ)-1/2) 0 = ((1:ℝ)/2-1/2)/4
  norm_num

theorem toward_end (u : Cycle) : toward (1,u) = parallelTile (Concat.mid,u) := by
  apply Subtype.ext
  refine Prod.ext (congrArg ang ?_) rfl
  change (3/8:ℝ) * max ((1:ℝ)-1/2) 0 = 5/32+(1:ℝ)/2/16
  norm_num

def elbow : C(Ann,Q) :=
  ⟨fun z => (doubleTile.L (toward z), unitInterval.symm (min z.1 Concat.mid)),
    (doubleTile.L.continuous.comp toward.continuous).prodMk
      (unitInterval.continuous_symm.comp (continuous_fst.min continuous_const))⟩

theorem elbow_emb : IsClosedEmbedding elbow := by
  apply elbow.continuous.isClosedEmbedding
  intro a b e
  obtain ⟨h,k⟩ := Prod.mk.inj e
  obtain ⟨l,r⟩ := toward_eq (doubleTile.inj_left h)
  refine Prod.ext (Subtype.ext ?_) r
  have kk : min (a.1:ℝ) (1/2) = min (b.1:ℝ) (1/2) :=
    congrArg (fun x : I => (x:ℝ)) (unitInterval.symm_inj.mp k)
  unfold offsetToward at l
  rcases le_total (a.1:ℝ) (1/2) with ha|ha <;>
    rcases le_total (b.1:ℝ) (1/2) with hb|hb <;>
    simp only [min_def,max_def] at l kk <;> split_ifs at l kk <;> linarith

theorem elbow_start (u : Cycle) : elbow (0,u) = topAnn (Concat.mid,u) := by
  refine Prod.ext (congrArg doubleTile.L (toward_start u)) ?_
  change unitInterval.symm (min (0:I) Concat.mid) = 1
  rw [min_eq_left unitInterval.nonneg',unitInterval.symm_zero]

def torusCircle : C(Cycle,Tor) :=
  ⟨fun u => (u,ang ((Concat.mid:ℝ)/2)),continuous_id.prodMk continuous_const⟩

theorem elbow_end (u : Cycle) :
    includeQ (elbow (1,u)) = torusMap (torusCircle u) := by
  refine Eq.trans (b:=left (c₀ u) Concat.mid) ?_ (torus_left u Concat.mid).symm
  apply congrArg includeQ
  refine Prod.ext (congrArg doubleTile.L (toward_end u)) (Subtype.ext ?_)
  change (unitInterval.symm (min (1:I) Concat.mid):ℝ) = _
  rw [min_eq_right unitInterval.le_one']
  change (1:ℝ)-1/2 = 1/2
  norm_num

theorem elbow_meets (a : Ann) : includeQ (elbow a) ∈ range torusMap ↔ a.1 = 1 := by
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨t,ht⟩ := torus_fold z
    have q : elbow a = (c₀ z.1,t) := attach.inj_left ((congrArg fold e.symm).trans ht)
    have ee : toward a = parallelTile (Concat.mid,z.1) :=
      doubleTile.inj_left (congrArg (fun y : Q => y.1) q)
    have h := (toward_eq (ee.trans (toward_end z.1).symm)).1
    change offsetToward a.1 = offsetToward 1 at h
    unfold offsetToward at h
    norm_num at h
    apply Subtype.ext
    change (a.1:ℝ) = 1
    simp only [max_def] at h
    split_ifs at h <;> linarith
  · intro h
    exact ⟨torusCircle a.2,(elbow_end a.2).symm.trans
      (congrArg (fun t => includeQ (elbow (t,a.2))) h.symm)⟩

end SurfaceConcordance.GraphBuild.Cyclic

