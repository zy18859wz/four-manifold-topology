import EmbeddedSurfaces.Surface.FillRoundDisk

/-! Density of the one face, and connectedness after deleting any core. -/
noncomputable section
open Set Function Topology ContinuousMap Filter
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
variable {g : ℕ}
private def sheet (g : ℕ) (b : Bool) := if b then upper g else lower g
private theorem sheet_cont (b : Bool) : Continuous (sheet g b) := by
  cases b
  · change Continuous (lower g); unfold lower point profile outer hole; fun_prop
  · change Continuous (upper g); unfold upper point profile outer hole; fun_prop
private theorem sheet_xy (b : Bool) (q : Plane) : xy (sheet g b q)=q := by cases b <;> rfl
private theorem sheet_mem (b : Bool) {q : Plane} (h : q∈domain g) : sheet g b q∈surface g := by
  rw [surface_sheets]
  cases b
  · exact Or.inr ⟨q,h,rfl⟩
  · exact Or.inl ⟨q,h,rfl⟩

private theorem choose_sheet (p : surface g) : ∃ b, sheet g b (xy p.val)=p.val := by
  have h : p.val ∈ upper g '' domain g ∪ lower g '' domain g := (Set.ext_iff.mp (surface_sheets g) p.val).mp p.property
  obtain ⟨q,hq,e⟩|⟨q,hq,e⟩:=h
  · exact ⟨true,by rw [←e]; rfl⟩
  · exact ⟨false,by rw [←e]; rfl⟩

private theorem by_curve (s : Set (surface g)) (p : surface g) (b : Bool) (q : C(ℝ,Plane))
    (start : sheet g b (q 0)=p.val)
    (hits : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ hd : q t∈domain g, (⟨sheet g b (q t),sheet_mem b hd⟩ : surface g)∈s) :
    p∈closure s := by
  apply closure_subtype.mpr
  have ht : Tendsto (fun t => sheet g b (q t)) (𝓝[>] (0:ℝ)) (𝓝 p.val) := by
    rw [←start]; exact ((sheet_cont b).comp q.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  filter_upwards [hits] with t ht
  obtain ⟨hd,h⟩:=ht
  exact ⟨_,h,rfl⟩

private theorem inside (hg : 0<g) (p : surface g) (h : 0<outer g (xy p.val)) : p∈closure (complement g) := by
  let x:=p.val.1
  let y:=p.val.2.1
  let d : ℝ:=if 0≤y then 1 else -1
  let q : C(ℝ,Plane):=⟨fun t => (x,y+d*t),by fun_prop⟩
  have zero : q 0=xy p.val := by simp [q,x,y,xy]
  obtain ⟨b,hb⟩:=choose_sheet p
  apply by_curve _ p b q (zero ▸ hb)
  have e : ∀ᶠ t in 𝓝 (0:ℝ), 0<outer g (q t) :=
    (show Continuous (fun t => outer g (q t)) by unfold outer; fun_prop).continuousAt (Ioi_mem_nhds (show 0<outer g (q 0) from zero ▸ h))
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t outer ht
  change 0<t at ht
  have yb : y^2<(y+d*t)^2 ∧ y+d*t≠0 := by
    unfold d; split_ifs with hy
    · constructor; nlinarith [mul_nonneg hy ht.le,sq_pos_of_pos ht]; linarith
    · constructor; nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy) ht.le,sq_pos_of_pos ht]; linarith
  have holes (i : Fin g) : 0<hole i (q t) := by
    have := (Cycles.surface_domain p).2 i
    change 0≤(x-center i)^2+y^2-1 at this
    change 0<(x-center i)^2+(y+d*t)^2-1
    linarith [yb.1]
  have hd : q t∈domain g := ⟨outer.le,fun i => (holes i).le⟩
  refine ⟨hd,(coordinates hg _).mpr ⟨?_,Or.inr ?_⟩⟩
  · simpa only [sheet_xy] using holes
  · change (xy (sheet g b (q t))).2≠0
    rw [sheet_xy]; exact yb.2

theorem dense (hg : 0<g) : Dense (complement g) := by
  intro p
  have hd:=Cycles.surface_domain p
  rcases eq_or_lt_of_le hd.1 with h | h
  · rw [←closure_closure (s:=complement g)]
    let q : C(ℝ,Plane) := ⟨fun t => ((1-t)*p.val.1,(1-t)*p.val.2.1),by fun_prop⟩
    have zero : q 0=xy p.val := by simp [q,xy]
    obtain ⟨b,hb⟩:=choose_sheet p
    apply by_curve _ p b q (zero ▸ hb)
    have hp (i : Fin g) : 0<hole i (xy p.val) := by
      by_contra! hn; exact (ne_of_gt (hole_inside hn)) h.symm
    have allpos : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i : Fin g, 0<hole i (q t) :=
      Filter.eventually_all.mpr (fun i => (show Continuous (fun t => hole i (q t)) by unfold hole; fun_prop).continuousAt (Ioi_mem_nhds (show 0<hole i (q 0) from zero ▸ hp i)))
    filter_upwards [allpos.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht ht₀ ht₁
    change 0<t at ht₀
    have E : p.val.1^2+p.val.2.1^2=(radius g)^2 := by
      change 0=(radius g)^2-p.val.1^2-p.val.2.1^2 at h; linarith
    have pos : 0<outer g (q t) := by
      change 0<(radius g)^2-((1-t)*p.val.1)^2-((1-t)*p.val.2.1)^2
      rw [show (radius g)^2-((1-t)*p.val.1)^2-((1-t)*p.val.2.1)^2=
        (radius g)^2-(1-t)^2*(p.val.1^2+p.val.2.1^2) by ring,E]
      nlinarith [mul_pos (sq_pos_of_pos (radius_pos g)) (mul_pos ht₀ (show 0<2-t by linarith))]
    refine ⟨⟨pos.le,fun i => (ht i).le⟩,inside hg _ ?_⟩
    simpa only [sheet_xy] using pos
  · exact inside hg p h

theorem nonseparating {g : ℕ} (k : Fin (2*g)) : IsConnected (range (curve k))ᶜ := by
  have hg : 0<g := by have:=k.isLt; omega
  haveI : ConnectedSpace (complement g) := (complementPlane hg).symm.surjective.connectedSpace (complementPlane hg).symm.continuous
  have h := isConnected_iff_connectedSpace.mpr (inferInstance : ConnectedSpace (complement g))
  exact h.subset_closure (fun _ hp hc => hp (mem_iUnion.mpr ⟨k,hc⟩)) (fun p _ => dense hg p)

end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.nonseparating
