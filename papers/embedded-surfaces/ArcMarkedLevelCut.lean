import ArcMarkedProperPath
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! At a transverse hit the signed collar height is strictly monotone
on one interval. A compactness argument then makes its two level hits
the only crossings of the narrow outer band on the entire loop. -/
noncomputable section
open Set Function Topology ContinuousMap Filter
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
variable {S : ClosedOriented 2} (A : Site S) {z : S.carrier} (γ : Path z z) (u : I)

private theorem window {h : ℝ→ℝ} {x v : ℝ} (sm : ContDiffAt ℝ 1 h x) (der : HasDerivAt h v x) (vp : 0<v) :
    ∀ᶠ y in 𝓝 x,ContinuousAt h y ∧ 0<deriv h y := by
  have hc : ContinuousAt (deriv h) x := by
    change ContinuousAt (fun w=>fderiv ℝ h w 1) x
    exact (sm.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  have near:= hc.eventually (lt_mem_nhds (show 0<deriv h x from der.deriv.symm ▸ vp))
  filter_upwards [sm.eventually (by decide),near] with y hy hpos using ⟨hy.continuousAt,hpos⟩

/-- The outer ends occur at the actual height ±2(d+1) in the scaled
coordinates. The whole complementary time interval misses the open
larger band, with no winding or path-group assumption. -/
theorem level_cut_bounded (cap : ℝ) (hcap : 0<cap) (left : 0<(u:ℝ)) (right : (u:ℝ)<1)
    (hit : ∀t,γ t∈range (AnnularCut.core A.cylinder) ↔ t=u)
    {v : ℝ} (sm : ContDiffAt ℝ 1 (A.height γ) (u:ℝ)) (der : HasDerivAt (A.height γ) v (u:ℝ)) (vp : 0<v) :
    ∃ (r : ℝ) (hr : 0<r), r≤cap ∧ ∃ (a b : I) (θ φ : Circle), let B:=A.scale r hr
      let R:=2*(A.cutoff.d+1)
      0<(a:ℝ) ∧ a<u ∧ u<b ∧ (b:ℝ)<1 ∧
      B.cylinder (θ,-R)=γ a ∧ B.cylinder (φ,R)=γ b ∧
      (∀ t∈Icc a b, γ t∈range B.cylinder) ∧
      (∀ t : I, t≤a ∨ b≤t → γ t∉ B.cylinder '' (univ ×ˢ Ioo (-R) R)) := by
  let h:=A.height γ
  obtain ⟨θ₀,hγ⟩:=(hit u).mpr rfl
  have source : γ u∈A.annulus.source := hγ ▸ A.annulus.map_target (A.full ▸ mem_univ (θ₀,(0:ℝ)))
  have hzero : h u=0 := by
    change (A.annulus (γ.extend (u:ℝ))).2=0
    rw [γ.extend_extends',←hγ]
    exact congrArg Prod.snd (A.annulus.right_inv (A.full ▸ mem_univ (θ₀,(0:ℝ))))
  have dom : ∀ᶠ t : ℝ in 𝓝 (u:ℝ), γ.extend t∈A.annulus.source :=
    (A.annulus.open_source.preimage γ.extend.continuous).mem_nhds (by simpa using source)
  obtain ⟨l,k,⟨lu,uk⟩,good⟩:=((window sm der vp).and (dom.and (Ioo_mem_nhds left right))).exists_Ioo_subset
  let lo:=(l+(u:ℝ))/2
  let hi:=((u:ℝ)+k)/2
  have lt₁ : l<lo:=by dsimp [lo];linarith
  have lt₂ : lo<(u:ℝ):=by dsimp [lo];linarith
  have lt₃ : (u:ℝ)<hi:=by dsimp [hi];linarith
  have lt₄ : hi<k:=by dsimp [hi];linarith
  have inside : Icc lo hi⊆Ioo l k:=fun _ ht=>⟨lt₁.trans_le ht.1,lt_of_le_of_lt ht.2 lt₄⟩
  have hlu := left_mem_Icc.mpr (lt₂.trans lt₃).le
  have hhi := right_mem_Icc.mpr (lt₂.trans lt₃).le
  have hu : (u:ℝ)∈Icc lo hi:=⟨lt₂.le,lt₃.le⟩
  have hc : ContinuousOn h (Icc lo hi):=fun _ ht=>(good (inside ht)).1.1.continuousWithinAt
  have mono : StrictMonoOn h (Icc lo hi):=strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    (fun _ ht=>(good (inside (interior_subset ht))).1.2)
  let L : I := ⟨lo,((good (inside hlu)).2.2.1).le,((good (inside hlu)).2.2.2).le⟩
  let H : I := ⟨hi,((good (inside hhi)).2.2.1).le,((good (inside hhi)).2.2.2).le⟩
  let F : Set I := Iic L ∪ Ici H
  let K:=γ '' F
  have dis : Disjoint K (range (AnnularCut.core A.cylinder)) := disjoint_left.mpr (by
    rintro _ ⟨t,ht,rfl⟩ huh
    obtain rfl := (hit t).mp huh
    rcases ht with ht|ht
    · exact lt₂.not_ge ht
    · exact lt₃.not_ge ht)
  obtain ⟨r₀,h₀,off⟩:=A.scale_avoid (((isClosed_Iic.union isClosed_Ici).isCompact).image γ.continuous) dis
  have leftneg : h lo<0:= (mono hlu hu lt₂).trans_eq hzero
  have rightpos : 0<h hi:= hzero ▸ mono hu hhi lt₃
  let R:=2*(A.cutoff.d+1)
  have hR : 0<R:=by dsimp [R];linarith [A.cutoff.hd]
  let z₀:=min (min (r₀*A.cutoff.d) (min (-h lo) (h hi))) (cap*R)
  let ε:=z₀/2
  have ep : 0<ε := half_pos (lt_min (lt_min (mul_pos h₀ A.cutoff.hd) (lt_min (neg_pos.mpr leftneg) rightpos)) (mul_pos hcap hR))
  have ep' := ep
  dsimp only [ε] at ep'
  have old : z₀≤min (r₀*A.cutoff.d) (min (-h lo) (h hi)):=min_le_left ..
  have bounded : z₀≤cap*R:=min_le_right ..
  have e₁ : ε<r₀*A.cutoff.d := by
    dsimp only [ε];linarith [min_le_left (r₀*A.cutoff.d) (min (-h lo) (h hi))]
  have e₂ : ε< -h lo := by
    dsimp only [ε];linarith [(min_le_right (r₀*A.cutoff.d) (min (-h lo) (h hi))).trans (min_le_left ..)]
  have e₃ : ε<h hi := by
    dsimp only [ε];linarith [(min_le_right (r₀*A.cutoff.d) (min (-h lo) (h hi))).trans (min_le_right ..)]
  have rangeH:=intermediate_value_Icc (lt₂.trans lt₃).le hc
  obtain ⟨x,hx,cx⟩:=rangeH (show -ε∈Icc (h lo) (h hi) from ⟨by linarith,by linarith⟩)
  obtain ⟨y,hy,cy⟩:=rangeH (show ε∈Icc (h lo) (h hi) from ⟨by linarith,by linarith⟩)
  have xu : x<(u:ℝ) := (mono.lt_iff_lt hx hu).mp (by linarith)
  have uy : (u:ℝ)<y := (mono.lt_iff_lt hu hy).mp (by linarith)
  let a : I:=⟨x,(good (inside hx)).2.2.1.le,(good (inside hx)).2.2.2.le⟩
  let b : I:=⟨y,(good (inside hy)).2.2.1.le,(good (inside hy)).2.2.2.le⟩
  let r:=ε/R
  have lecap : r≤cap:=(div_le_iff₀ hR).mpr (by dsimp only [ε];linarith)
  have rp : 0<r:=div_pos ep hR
  have prodR : r*R=ε := div_mul_cancel₀ _ hR.ne'
  have src (t:I) (ht : t.val∈Icc lo hi) : γ t∈A.annulus.source := by simpa using (good (inside ht)).2.1
  have val (t:I) : (A.annulus (γ t)).2=h t := by dsimp [h,Site.height];rw [γ.extend_extends']
  have coord (t:I) (ht : t.val∈Icc lo hi) : A.cylinder ((A.annulus (γ t)).1,h t)=γ t := by
    rw [←val]; exact A.annulus.left_inv (src t ht)
  refine ⟨r,rp,lecap,a,b,(A.annulus (γ a)).1,(A.annulus (γ b)).1,(good (inside hx)).2.2.1,xu,uy,(good (inside hy)).2.2.2,?_,?_,?_,?_⟩
  · rw [A.scale_apply,mul_neg,prodR,←cx];exact coord a hx
  · rw [A.scale_apply,prodR,←cy];exact coord b hy
  · intro t ht;rw [A.scale_range]
    exact ⟨_,coord t ⟨hx.1.trans (show x≤(t:ℝ) from ht.1),(show (t:ℝ)≤y from ht.2).trans hy.2⟩⟩
  · intro t ht
    rintro ⟨⟨z,w⟩,hw,maps⟩
    have hw' : -R<w ∧ w<R := hw.2
    have eqn : A.cylinder (z,r*w)=γ t:=maps
    have small : -ε<r*w ∧ r*w<ε := by
      rw [←prodR]; exact ⟨by nlinarith [mul_pos rp (sub_pos.mpr hw'.1)],by nlinarith [mul_pos rp (sub_pos.mpr hw'.2)]⟩
    by_cases within : (t:ℝ)∈Icc lo hi
    · have eq : h t=r*w :=congrArg Prod.snd (A.cylinder_open.injective ((coord t within).trans eqn.symm))
      rcases ht with ht|ht
      · have le:=mono.monotoneOn within hx ht
        linarith
      · have le:=mono.monotoneOn hy within ht
        linarith
    · have outside : t∈F := by
        by_cases low : (t:ℝ)<lo
        · exact Or.inl low.le
        · exact Or.inr (le_of_not_gt (fun high => within ⟨not_lt.mp low,high.le⟩))
      have here : γ t∈K:=⟨t,outside,rfl⟩
      apply disjoint_left.mp off here
      refine ⟨(z,r*w/r₀),⟨mem_univ _,?_,?_⟩,?_⟩
      · exact (le_div_iff₀ h₀).mpr (by nlinarith [small.1])
      · exact (div_le_iff₀ h₀).mpr (by nlinarith [small.2])
      · rw [A.scale_apply,show r₀*(r*w/r₀)=r*w from by field_simp];exact eqn


theorem level_cut (left : 0<(u:ℝ)) (right : (u:ℝ)<1)
    (hit : ∀t,γ t∈range (AnnularCut.core A.cylinder) ↔ t=u)
    {v : ℝ} (sm : ContDiffAt ℝ 1 (A.height γ) (u:ℝ)) (der : HasDerivAt (A.height γ) v (u:ℝ)) (vp : 0<v) :
    ∃ (r : ℝ) (hr : 0<r) (a b : I) (θ φ : Circle), let B:=A.scale r hr
      let R:=2*(A.cutoff.d+1)
      0<(a:ℝ) ∧ a<u ∧ u<b ∧ (b:ℝ)<1 ∧
      B.cylinder (θ,-R)=γ a ∧ B.cylinder (φ,R)=γ b ∧
      (∀ t∈Icc a b, γ t∈range B.cylinder) ∧
      (∀ t : I, t≤a ∨ b≤t → γ t∉ B.cylinder '' (univ ×ˢ Ioo (-R) R)) := by
  obtain ⟨r,hr,_,s⟩:=level_cut_bounded A γ u 1 zero_lt_one left right hit sm der vp
  exact ⟨r,hr,s⟩

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.level_cut

#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.level_cut_bounded
