import SurfaceConcordance.Tracks
import Mathlib.Topology.UrysohnsLemma

/-! A continuous homotopy through collared tracks can be normalized
relative to both endpoint tracks. Individual collars need not admit any
common size. We change the spatial input time near the ends and blend
the old target clock (at the unaltered input time) with the input time. -/
noncomputable section
namespace SurfaceConcordance.Track
open Filter Set Topology

private theorem separate {s t : Set I} (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ b : C(I,I), (∀ x ∈ s, b x = 0) ∧ ∀ x ∈ t, b x = 1 := by
  obtain ⟨b,h₀,h₁,h⟩ := exists_continuous_zero_one_of_isClosed hs ht hd
  exact ⟨⟨fun x => ⟨b x,h x⟩,b.continuous.subtype_mk _⟩,
    fun _ e => Subtype.ext (h₀ e),fun _ e => Subtype.ext (h₁ e)⟩

private theorem comb_cont {Z : Type*} [TopologicalSpace Z] {a b m : Z → I}
    (ha : Continuous a) (hb : Continuous b) (hm : Continuous m) :
    Continuous (fun z => Icc.convexComb (a z) (b z) (m z)) := by
  apply Continuous.subtype_mk
  change Continuous (fun z => (1 - (m z : ℝ)) * (a z : ℝ) + (m z : ℝ) * (b z : ℝ))
  exact ((continuous_const.sub (continuous_subtype_val.comp hm)).mul
    (continuous_subtype_val.comp ha)).add
    ((continuous_subtype_val.comp hm).mul (continuous_subtype_val.comp hb))

/-- The time change only moves times within a region on which the
two prescribed endpoint tracks are both already products. -/
private theorem masks {P Q : I → Prop} (h₀ : ∀ᶠ t in 𝓝 (0:I), P t)
    (h₁ : ∀ᶠ t in 𝓝 (1:I), Q t) :
    ∃ ψ m : C(I,I), (∀ᶠ t in 𝓝 (0:I), ψ t = 0 ∧ m t = 0) ∧
      (∀ᶠ t in 𝓝 (1:I), ψ t = 1 ∧ m t = 0) ∧
      ∀ t, (ψ t = t ∧ m t = 1) ∨ (P t ∧ P (ψ t)) ∨ (Q t ∧ Q (ψ t)) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (show (0 : I) < 1 from zero_lt_one)
  obtain ⟨a,ha,ha'⟩ := (nhds_bot_basis_Iic (α := I)).mem_iff.mp
    (inter_mem h₀ (Iio_mem_nhds hb))
  obtain ⟨c,hc,hc'⟩ := (nhds_top_basis_Ici (α := I)).mem_iff.mp
    (inter_mem h₁ (Ioi_mem_nhds hb'))
  have hac : a < c := lt_trans (ha' (show a ∈ Iic a by simp)).2
    (hc' (show c ∈ Ici c by simp)).2
  obtain ⟨d,hd,hd'⟩ := exists_between ha
  obtain ⟨e,he,he'⟩ := exists_between hc
  obtain ⟨b₀,b₀z,b₀o⟩ := separate (s := Iic a) (t := Ici c) isClosed_Iic isClosed_Ici
    (Set.disjoint_left.mpr fun _ l r => (not_le.mpr hac) (le_trans r l))
  obtain ⟨m,mz,mo⟩ := separate (s := Iic d ∪ Ici e) (t := Icc a c)
    (isClosed_Iic.union isClosed_Ici) isClosed_Icc (by
      apply Set.disjoint_left.mpr
      rintro _ (h|h) hu
      · exact (not_le.mpr hd') (le_trans hu.1 h)
      · exact (not_le.mpr he) (le_trans h hu.2))
  let ψ : C(I,I) := ⟨fun t => Icc.convexComb (b₀ t) t (m t),
    comb_cont b₀.continuous continuous_id m.continuous⟩
  refine ⟨ψ,m,?_,?_,?_⟩
  · filter_upwards [Iio_mem_nhds (show (0:I) < d from hd)] with t ht
    change t < d at ht
    have h := mz t (Or.inl ht.le)
    exact ⟨by change Icc.convexComb (b₀ t) t (m t) = 0
              rw [h,Icc.convexComb_zero,b₀z t (ht.le.trans hd'.le)],h⟩
  · filter_upwards [Ioi_mem_nhds (show e < (1:I) from he')] with t ht
    change e < t at ht
    have h := mz t (Or.inr ht.le)
    exact ⟨by change Icc.convexComb (b₀ t) t (m t) = 1
              rw [h,Icc.convexComb_zero,b₀o t (he.le.trans ht.le)],h⟩
  · intro t
    rcases le_total t a with l|l
    · have hψ : ψ t ≤ t := by
        change Icc.convexComb (b₀ t) t (m t) ≤ t
        rw [b₀z t l]
        exact Icc.convexComb_le (bot_le : (0:I) ≤ t) _
      exact Or.inr (Or.inl ⟨(ha' l).1,(ha' (hψ.trans l)).1⟩)
    rcases le_total c t with u|u
    · have hψ : t ≤ ψ t := by
        change t ≤ Icc.convexComb (b₀ t) t (m t)
        rw [b₀o t u,← Icc.convexComb_symm]
        exact Icc.le_convexComb (le_top : t ≤ (1:I)) _
      exact Or.inr (Or.inr ⟨(hc' u).1,(hc' (u.trans hψ)).1⟩)
    have hm := mo t ⟨l,u⟩
    exact Or.inl ⟨by change Icc.convexComb (b₀ t) t (m t) = t
                     rw [hm,Icc.convexComb_one],hm⟩

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f g : C(S,X)}

private theorem same_track {A B : Track f g} (h : ∀ w, A.map w = B.map w) : A = B := by
  cases A; cases B
  rw [Track.mk.injEq]
  exact ContinuousMap.ext h

theorem uniformize (T : I → Track f g)
    (h : Continuous (fun z : I × (S × I) => (T z.1).map z.2)) :
    ∃ U : I → Track f g, Continuous (fun z : I × (S × I) => (U z.1).map z.2) ∧
      U 0 = T 0 ∧ U 1 = T 1 ∧
      (∀ᶠ r in 𝓝 (0:I), U r = T 0) ∧ (∀ᶠ r in 𝓝 (1:I), U r = T 1) ∧
      (∀ᶠ t in 𝓝 (0:I), ∀ r z, (U r).map (z,t) = (f z,t)) ∧
      (∀ᶠ t in 𝓝 (1:I), ∀ r z, (U r).map (z,t) = (g z,t)) := by
  obtain ⟨ψ,m,m₀,m₁,safe⟩ := masks ((T 0).bottom.and (T 1).bottom) ((T 0).top.and (T 1).top)
  let F (y : I × (S × I)) : X × I :=
    (((T y.1).map (y.2.1,ψ y.2.2)).1,Icc.convexComb y.2.2 ((T y.1).map y.2).2 (m y.2.2))
  have c : Continuous F := by
    have c₀ : Continuous (fun y : I × (S × I) => ψ y.2.2) :=
      ψ.continuous.comp (continuous_snd.comp continuous_snd)
    exact (h.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk c₀))).fst.prodMk
      (comb_cont (continuous_snd.comp continuous_snd) h.snd
        (m.continuous.comp (continuous_snd.comp continuous_snd)))
  have btm : ∀ᶠ t in 𝓝 (0:I), ∀ r z, F (r,z,t) = (f z,t) := by
    filter_upwards [m₀] with t ht
    intro r z
    simp only [F,ht.1,ht.2,Icc.convexComb_zero,(T r).bottom.self_of_nhds z]
  have tp : ∀ᶠ t in 𝓝 (1:I), ∀ r z, F (r,z,t) = (g z,t) := by
    filter_upwards [m₁] with t ht
    intro r z
    simp only [F,ht.1,ht.2,Icc.convexComb_zero,(T r).top.self_of_nhds z]
  let V : I → Track f g := fun r => {
    map := ⟨fun w => F (r,w),c.comp (continuous_const.prodMk continuous_id)⟩
    bottom := btm.mono fun _ ht => ht r
    top := tp.mono fun _ ht => ht r
    interior := by
      intro z t ht hu
      have hh := ((T r).deform (unitInterval.symm (m t))).interior z t ht hu
      change 0 < Icc.convexComb ((T r).map (z,t)).2 t (unitInterval.symm (m t)) ∧
        Icc.convexComb ((T r).map (z,t)).2 t (unitInterval.symm (m t)) < 1 at hh
      rw [Icc.convexComb_symm] at hh
      exact hh }
  have hV (r : I) (hr : r = 0 ∨ r = 1) : V r = T r := by
    apply same_track
    rintro ⟨z,t⟩
    change F (r,z,t) = _
    rcases safe t with ⟨hψ,hm⟩ | ⟨⟨u,v⟩,⟨u',v'⟩⟩ | ⟨⟨u,v⟩,⟨u',v'⟩⟩
    · simp only [F,hψ,hm,Icc.convexComb_one]
    · rcases hr with rfl|rfl
      · simp only [F,u z,u' z,Icc.convexComb_eq]
      · simp only [F,v z,v' z,Icc.convexComb_eq]
    · rcases hr with rfl|rfl
      · simp only [F,u z,u' z,Icc.convexComb_eq]
      · simp only [F,v z,v' z,Icc.convexComb_eq]
  have z : ∀ᶠ r in 𝓝 (0:I), V (ψ r) = T 0 :=
    m₀.mono fun _ h => (congrArg V h.1).trans (hV 0 (Or.inl rfl))
  have o : ∀ᶠ r in 𝓝 (1:I), V (ψ r) = T 1 :=
    m₁.mono fun _ h => (congrArg V h.1).trans (hV 1 (Or.inr rfl))
  exact ⟨fun r => V (ψ r),c.comp ((ψ.continuous.comp continuous_fst).prodMk continuous_snd),
    z.self_of_nhds,o.self_of_nhds,z,o,btm.mono fun _ ht r => ht (ψ r),
    tp.mono fun _ ht r => ht (ψ r)⟩

end SurfaceConcordance.Track
