import SurfaceConcordance.GraphSixGaps

/-! All points of the complement can be joined to gaps in the product
annulus. This includes both copies of the twisted bundle and the seams. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann V)
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ}

theorem horizontal_interior (s : Surface) (i : Fin d) :
    attach.L (s,times d i) ∉ edge := by
  rintro (⟨q,h,e⟩|⟨q,h,e⟩|⟨v,_,e⟩)
  · have eq : q.2 = 0 := h.2
    have k : q.2 = times d i := congrArg (fun z : Q => z.2) (attach.inj_left e)
    exact (time_interior i).1.ne (eq.symm.trans k)
  · have eq : q.2 = 1 := h.2
    have k : q.2 = times d i := congrArg (fun z : Q => z.2) (attach.inj_left e)
    exact (time_interior i).2.ne (k.symm.trans eq)
  · obtain ⟨a,h,_⟩ := (attach.cross _ _).mp e.symm
    exact (time_interior i).2.ne (congrArg (fun z : Q => z.2) h.symm)

theorem right_free (hd : 0 < d) {s : Surface} (hs : s ∈ rest) (t : I) :
    right s t ∉ sheets d := by
  intro h
  let x : ↥(sheets d) := ⟨right s t,h⟩
  have eq : folded d x = (s,t) := attach.inj_left (folded_eq d x)
  have e : site d x = s := congrArg (fun q : Q => q.1) eq
  obtain ⟨i,hi⟩ := rest_form hd x (e.symm ▸ hs)
  rw [e] at hi
  obtain ⟨p,hp,_⟩ := (duplicate.cross (attach.L (s,times d i)) (attach.L (s,t))).mp hi.symm
  exact horizontal_interior s i ((show p.val = attach.L (s,times d i) from hp) ▸ p.property)

theorem over_V_free (hd : 0 < d) {z : N} {v : V} (h : fold z = attach.R v) :
    z ∉ sheets d := by
  intro hz
  let x : ↥(sheets d) := ⟨z,hz⟩
  obtain ⟨a,ha,_⟩ := (attach.cross _ v).mp ((folded_eq d x).trans h)
  have e : annular a = site d x := congrArg (fun q : Q => q.1) ha
  obtain ⟨i,hi⟩ := rest_form hd x (e ▸ annular_rest a)
  have eq : folded d x = (site d x,times d i) :=
    attach.inj_left ((folded_eq d x).trans (congrArg fold hi))
  exact (time_interior i).2.ne (congrArg (fun q : Q => q.2) (ha.trans eq).symm)

theorem in_left {s : Surface} (hs : s ∈ rest) (t : I) (hd : 0 < d)
    (h : left s t ∉ sheets d) :
    IsPathConnected ((fun q => left q t) '' rest) ∧
    (fun q => left q t) '' rest ⊆ (sheets d)ᶜ := by
  refine ⟨rest_connected.image (includeQ.continuous.comp (continuous_id.prodMk continuous_const)),?_⟩
  rintro _ ⟨q,hq,rfl⟩ hq'
  exact h ((left_mem hd hs t).mpr ((left_mem hd hq t).mp hq'))

theorem in_right (t : I) (hd : 0 < d) :
    IsPathConnected ((fun q => right q t) '' rest) ∧
    (fun q => right q t) '' rest ⊆ (sheets d)ᶜ := by
  refine ⟨rest_connected.image (duplicate.R.continuous.comp (attach.L.continuous.comp
    (continuous_id.prodMk continuous_const))),?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact right_free hd hq t

def Reaches (d : ℕ) (z : N) : Prop :=
  ∃ (i : Fin d) (w : N), w ∈ gap i ∧ JoinedIn (sheets d)ᶜ z w

theorem Reaches.along {z w : N} (h : Reaches d w)
    (j : JoinedIn (sheets d)ᶜ z w) : Reaches d z := by
  obtain ⟨i,v,hv,k⟩ := h
  exact ⟨i,v,hv,j.trans k⟩

theorem column_reaches (hd : 0 < d) (a : Ann) (u : Cycle) (h : column (a,u) ∉ sheets d) :
    Reaches d (column (a,u)) := by
  obtain ⟨i,hi⟩ := column_in_gap hd a u h
  exact ⟨i,_,hi,JoinedIn.refl h⟩

theorem left_reaches (hd : 0 < d) (s : Surface) (t : I) (h : left s t ∉ sheets d) :
    Reaches d (left s t) := by
  rcases cover_base s with hs|⟨a,rfl⟩
  · obtain ⟨pc,sub⟩ := in_left hs t hd h
    let a : Ann := (0,0)
    have mem : left (B a) t ∈ (fun q => left q t) '' rest := ⟨_,lower_rest 0,rfl⟩
    have k : Reaches d (left (B a) t) := by
      have k := sub mem
      rw [← column_left] at k ⊢
      exact column_reaches hd _ _ k
    exact k.along ((pc.joinedIn _ ⟨_,hs,rfl⟩ _ mem).mono sub)
  · rw [← column_left] at h ⊢
    exact column_reaches hd _ _ h

theorem right_reaches (hd : 0 < d) (s : Surface) (t : I) (h : right s t ∉ sheets d) :
    Reaches d (right s t) := by
  have atB (a : Ann) (k : right (B a) t ∉ sheets d) : Reaches d (right (B a) t) := by
    obtain ⟨u,hu⟩ := column_right a t
    rw [← hu] at k ⊢
    exact column_reaches hd _ _ k
  rcases cover_base s with hs|⟨a,rfl⟩
  · obtain ⟨pc,sub⟩ := in_right t hd
    have mem : right (B (0,0)) t ∈ (fun q => right q t) '' rest := ⟨_,lower_rest 0,rfl⟩
    exact (atB _ (sub mem)).along ((pc.joinedIn _ ⟨_,hs,rfl⟩ _ mem).mono sub)
  · exact atB a h

theorem bundle_reaches (hd : 0 < d) (side : C(M,N))
    (e : ∀ m, fold (side m) = m) (v : V)
    (hit : Reaches d (side (attach.L (topAnn pole)))) : Reaches d (side (attach.R v)) := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0:ℝ) 1).isPathConnected (nonempty_Icc.mpr zero_le_one))
  have pc := isPathConnected_range (side.comp attach.R).continuous
  have sub : range (side.comp attach.R) ⊆ (sheets d)ᶜ := by
    rintro _ ⟨w,rfl⟩
    exact over_V_free hd (e _)
  exact hit.along ((pc.joinedIn _ ⟨v,rfl⟩ _ ⟨sideAnn pole,
    congrArg side (attach.joined pole).symm⟩).mono sub)

theorem reaches_gap (hd : 0 < d) {z : N} (h : z ∉ sheets d) : Reaches d z := by
  have hz : z ∈ range duplicate.L ∪ range duplicate.R := by rw [duplicate.exhaust]; trivial
  rcases hz with ⟨m,rfl⟩|⟨m,rfl⟩
  · have hm : m ∈ range attach.L ∪ range attach.R := by rw [attach.exhaust]; trivial
    rcases hm with ⟨⟨s,t⟩,rfl⟩|⟨v,rfl⟩
    · exact left_reaches hd s t h
    · exact bundle_reaches hd _ fold_first v (left_reaches hd _ _
        (over_V_free hd (attach.joined pole)))
  · have hm : m ∈ range attach.L ∪ range attach.R := by rw [attach.exhaust]; trivial
    rcases hm with ⟨⟨s,t⟩,rfl⟩|⟨v,rfl⟩
    · exact right_reaches hd s t h
    · exact bundle_reaches hd _ fold_second v (right_reaches hd _ _
        (over_V_free hd (attach.joined pole)))

end SurfaceConcordance.GraphBuild.Cyclic
