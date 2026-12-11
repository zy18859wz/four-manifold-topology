import SurfaceConcordance.EightQiaoClamp
import SurfaceConcordance.RelativeClass

/-! A homotopy relative to the two boundary maps can be realized through
tracks, without imposing a properness or collar condition on the input homotopy. -/
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Geometric Filter Topology Set

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {f g : C(S,Y)}
  (F G : Track f g)

theorem relEnds_of_homotopicRel
    (h : ContinuousMap.HomotopicRel F.map G.map (circleEnds S)) : RelEnds F G := by
  let P : Track (f.prodMk f) (g.prodMk g) :=
    { map := ⟨fun z => (((F.map z).1,(G.map z).1),z.2),
        (F.map.continuous.fst.prodMk G.map.continuous.fst).prodMk continuous_snd⟩
      bottom := by
        filter_upwards [F.bottom,G.bottom] with t ha hb z
        simp [ha z,hb z]
      top := by
        filter_upwards [F.top,G.top] with t ha hb z
        simp [ha z,hb z]
      interior := fun _ _ a b => ⟨a,b⟩ }
  obtain ⟨k,_,lo,hi,fix⟩ := clamp_exists P
  obtain ⟨H⟩ := h
  let m (z : I × (S × I)) := ((H (z.1,z.2.1,k z.2.2)).1,Icc.convexComb (F.map z.2).2 (G.map z.2).2 z.1)
  have cm : Continuous m := by
    refine (H.continuous.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk
      (k.continuous.comp continuous_snd.snd)))).fst.prodMk (Continuous.subtype_mk ?_ _)
    change Continuous fun z : I × (S × I) => (1-(z.1 : ℝ))*((F.map z.2).2 : ℝ) + (z.1 : ℝ)*((G.map z.2).2 : ℝ)
    fun_prop
  let T (r : I) : Track f g :=
    { map := ⟨fun z => m (r,z),cm.comp (continuous_const.prodMk continuous_id)⟩
      bottom := by
        filter_upwards [F.bottom,G.bottom,lo] with t ha hb e z
        change ((H (r,z,k t)).1,_) = _
        rw [e,H.eq_fst r (Or.inl rfl : (z,(0:I)) ∈ circleEnds S),F.bottom.self_of_nhds z]
        simp [ha z,hb z]
      top := by
        filter_upwards [F.top,G.top,hi] with t ha hb e z
        change ((H (r,z,k t)).1,_) = _
        rw [e,H.eq_fst r (Or.inr rfl : (z,(1:I)) ∈ circleEnds S),F.top.self_of_nhds z]
        simp [ha z,hb z]
      interior := by
        intro z t l u
        obtain ⟨a,b⟩ := F.interior z t l u
        obtain ⟨c,d⟩ := G.interior z t l u
        change 0 < Icc.convexComb _ _ r ∧ Icc.convexComb _ _ r < 1
        rcases le_total (F.map (z,t)).2 (G.map (z,t)).2 with e|e
        · exact ⟨a.trans_le (Icc.le_convexComb e r),(Icc.convexComb_le e r).trans_lt d⟩
        · rw [← Icc.convexComb_symm (G.map (z,t)).2 (F.map (z,t)).2 r]
          exact ⟨c.trans_le (Icc.le_convexComb e _),(Icc.convexComb_le e _).trans_lt b⟩ }
  have ext {A B : Track f g} (e : ∀ z, A.map z = B.map z) : A = B := by
    cases A; cases B
    rw [Track.mk.injEq]
    exact ContinuousMap.ext e
  refine ⟨T,cm,ext ?_,ext ?_⟩
  · rintro ⟨z,t⟩
    change ((H (0,z,k t)).1,_) = _
    rw [H.apply_zero]
    exact Prod.ext (congrArg (fun p : Y × Y => p.1) (fix z t)) (Icc.convexComb_zero _ _)
  · rintro ⟨z,t⟩
    change ((H (1,z,k t)).1,_) = _
    rw [H.apply_one]
    exact Prod.ext (congrArg (fun p : Y × Y => p.2) (fix z t)) (Icc.convexComb_one _ _)

end SurfaceConcordance.Qiao.Full
