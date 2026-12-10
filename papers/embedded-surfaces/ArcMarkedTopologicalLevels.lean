import ArcMarkedLevelCut

/-! Last and first contacts with a narrow closed collar of a topologically
embedded circle. Minimality of intersection forces the two signs, without
a differentiable representative or monotonicity at the crossing. -/
noncomputable section
open Set Function Topology ContinuousMap Filter
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
variable {S : ClosedOriented 2} (A : Site S)

private theorem trip {a b j u : I} (ab : a≤j) (jb : j≤b) {f : I→ℝ}
    (hc : ContinuousOn f (Icc a b)) (unique : ∀t∈Icc a b, f t=0 → t=u)
    (left : 0<f a) (middle : f j<0) (right : 0<f b) : False := by
  obtain ⟨s,hs,eqs⟩:=intermediate_value_Icc' ab (hc.mono (Icc_subset_Icc_right jb)) (show 0∈Icc (f j) (f a) from ⟨middle.le,left.le⟩)
  obtain ⟨t,ht,eqt⟩:=intermediate_value_Icc jb (hc.mono (Icc_subset_Icc_left ab)) (show 0∈Icc (f j) (f b) from ⟨middle.le,right.le⟩)
  have eq:= (unique _ ⟨hs.1,hs.2.trans jb⟩ eqs).trans (unique _ ⟨ab.trans ht.1,ht.2⟩ eqt).symm
  have same : s=j := le_antisymm hs.2 (eq ▸ ht.1)
  exact middle.ne (same ▸ eqs)

private theorem earlier {U:Set I} (openU : IsOpen U) {a:I} (lo : 0<a) (inside : a∈U) :
    ∃ t∈U,t<a := by
  obtain ⟨l,la,sub⟩:=exists_Ioc_subset_of_mem_nhds (openU.mem_nhds inside) ⟨0,lo⟩
  obtain ⟨t,lt,ta⟩:=exists_between la
  exact ⟨t,sub ⟨lt,ta.le⟩,ta⟩

/-- For a single interior hit, if the parametrized loop meets every parallel
of the first core, its first and last contacts at sufficiently small width
are on opposite sides. All intermediate times are in the annular chart. -/
theorem topological_levels {x : S.carrier} (γ : Path x x) (u:I) (lu : 0<(u:ℝ)) (ur : (u:ℝ)<1)
    (hit : ∀t,γ t∈range (AnnularCut.core A.cylinder) ↔ t=u)
    (parallels : ∀h:ℝ,∃ t z,γ t=A.cylinder (z,h)) (cap : ℝ) (hp : 0<cap) :
    ∃ (r : ℝ) (hr : 0<r),r≤cap ∧ ∃ (a b : I) (θ φ : Circle),let B:=A.scale r hr
      let R:=2*(A.cutoff.d+1)
      0<a ∧ a<b ∧ b<1 ∧
      (∀ t∈Icc a b, γ t∈range B.cylinder) ∧
      (∀ t : I, t≤a ∨ b≤t → γ t∉ B.cylinder '' (univ ×ˢ Ioo (-R) R)) ∧
      ((B.cylinder (θ,-R)=γ a ∧ B.cylinder (φ,R)=γ b) ∨ (B.cylinder (θ,R)=γ a ∧ B.cylinder (φ,-R)=γ b)) := by
  obtain ⟨z₀,hu⟩:=(hit u).mpr rfl
  have src : γ u∈A.annulus.source :=hu ▸ A.annulus.map_target (A.full ▸ mem_univ (z₀,(0:ℝ)))
  have dom : ∀ᶠ t : ℝ in 𝓝 (u:ℝ), γ.extend t∈A.annulus.source :=
    (A.annulus.open_source.preimage γ.extend.continuous).mem_nhds (by simpa using src)
  obtain ⟨l,k,⟨less,more⟩,good⟩:=(dom.and (Ioo_mem_nhds lu ur)).exists_Ioo_subset
  let lo:=(l+(u:ℝ))/2
  let hi:=((u:ℝ)+k)/2
  have l₁ : l<lo:=by dsimp [lo];linarith
  have l₂ : lo<(u:ℝ):=by dsimp [lo];linarith
  have h₁ : (u:ℝ)<hi:=by dsimp [hi];linarith
  have h₂ : hi<k:=by dsimp [hi];linarith
  have within : Icc lo hi⊆Ioo l k:=Icc_subset_Ioo l₁ h₂
  let L : I:=⟨lo,(good (within (left_mem_Icc.mpr (l₂.trans h₁).le))).2.1.le,(good (within (left_mem_Icc.mpr (l₂.trans h₁).le))).2.2.le⟩
  let H : I:=⟨hi,(good (within (right_mem_Icc.mpr (l₂.trans h₁).le))).2.1.le,(good (within (right_mem_Icc.mpr (l₂.trans h₁).le))).2.2.le⟩
  let F : Set I:= Iic L ∪ Ici H
  have dis : Disjoint (γ '' F) (range (AnnularCut.core A.cylinder)) := disjoint_left.mpr (by
    rintro _ ⟨t,ht,rfl⟩ s;obtain rfl:=(hit t).mp s
    exact ht.elim l₂.not_ge h₁.not_ge)
  obtain ⟨k₀,h₀,off⟩:=A.scale_avoid ((isClosed_Iic.union isClosed_Ici).isCompact.image γ.continuous) dis
  let R:=2*(A.cutoff.d+1)
  have rp : 0<R:=by dsimp [R];linarith [A.cutoff.hd]
  let r:=min cap (k₀*A.cutoff.d/R)
  have hr : 0<r:=lt_min hp (div_pos (mul_pos h₀ A.cutoff.hd) rp)
  have bound : r*R≤k₀*A.cutoff.d:=(le_div_iff₀ rp).mp (min_le_right ..)
  let B:=A.scale r hr
  let band:=AnnularCut.removed B.cylinder R
  let T:=γ ⁻¹' band
  let O:=γ ⁻¹' (B.cylinder '' (univ ×ˢ Ioo (-R) R))
  have openO : IsOpen O := (B.cylinder_open.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).preimage γ.continuous
  have sub : O⊆T :=preimage_mono (image_mono (prod_mono_right (Ioo_subset_Icc_self)))
  have compact : IsCompact T:=(((isCompact_univ.prod isCompact_Icc).image B.cylinder.continuous).isClosed.preimage γ.continuous).isCompact
  have rangeT {t : I} (h:t∈T) : L<t ∧ t<H := by
    by_contra! neg
    have outside : t∈F := by by_cases l':t≤L; exact Or.inl l'; exact Or.inr (neg (lt_of_not_ge l'))
    apply disjoint_left.mp off ⟨t,outside,rfl⟩
    obtain ⟨⟨z,w⟩,hw,he⟩:=h
    refine ⟨(z,r*w/k₀),⟨mem_univ _,?_,?_⟩,?_⟩
    · apply (le_div_iff₀ h₀).mpr
      nlinarith [mul_le_mul_of_nonneg_left hw.2.1 hr.le]
    · apply (div_le_iff₀ h₀).mpr
      nlinarith [mul_le_mul_of_nonneg_left hw.2.2 hr.le]
    · rw [A.scale_apply,show k₀*(r*w/k₀)=r*w from by field_simp]; exact he
  have endtime (sign : ℝ) (sgn : sign∈Icc (-R) R) : ∃t∈T,∃z,B.cylinder (z,sign)=γ t := by
    obtain ⟨t,z,e⟩:=parallels (r*sign)
    exact ⟨t,⟨(z,sign),⟨mem_univ _,sgn⟩,e.symm⟩,z,e.symm⟩
  have nu : -R≤R:=by linarith
  obtain ⟨n,hn,θn,en⟩:=endtime (-R) (left_mem_Icc.mpr nu)
  obtain ⟨p,hp',θp,ep⟩:=endtime R (right_mem_Icc.mpr nu)
  obtain ⟨a,ha⟩:=compact.exists_isLeast ⟨n,hn⟩
  obtain ⟨b,hb⟩:=compact.exists_isGreatest ⟨p,hp'⟩
  have loc {t:I} (ht:t∈Icc a b) : γ t∈A.annulus.source := by
    have int : (t:ℝ)∈Icc lo hi:=⟨(show lo<(a:ℝ) from (rangeT ha.1).1).le.trans ht.1,
      (show (t:ℝ)≤b from ht.2).trans (show (b:ℝ)<hi from (rangeT hb.1).2).le⟩
    simpa using (good (within int)).1
  have ab : a<b := by
    by_contra! ba
    have eq : n=p:=le_antisymm ((hb.2 hn).trans (ba.trans (ha.2 hp'))) ((hb.2 hp').trans (ba.trans (ha.2 hn)))
    have sign :=congrArg Prod.snd (B.cylinder_open.injective (en.trans ((congrArg γ eq).trans ep.symm)))
    change -R=R at sign;linarith
  have a0 : 0<a:=L.property.1.trans_lt (rangeT ha.1).1
  have b1 : b<1:=lt_of_lt_of_le (rangeT hb.1).2 H.property.2
  have outA : a∉O:=fun h=>by obtain ⟨t,ht,small⟩:=earlier openO a0 h;exact small.not_ge (ha.2 (sub ht))
  have outB : b∉O:=by
    intro h
    have op:=openO.preimage unitInterval.continuous_symm
    have less : 0<unitInterval.symm b := by change 0<1-b.val;linarith [show b.val<1 from b1]
    obtain ⟨t,ht,small⟩:=earlier op less (show unitInterval.symm b∈unitInterval.symm ⁻¹' O by simpa using h)
    have bnd:=hb.2 (sub ht)
    change 1-(t:ℝ)≤(b:ℝ) at bnd
    change (t:ℝ)<1-(b:ℝ) at small
    linarith
  have dates (t:I) (inT:t∈T) (out:t∉O) : ∃z,B.cylinder (z,-R)=γ t ∨ B.cylinder (z,R)=γ t := by
    obtain ⟨⟨z,w⟩,hpw,hw⟩:=inT
    refine ⟨z,?_⟩
    have e : w= -R ∨ w=R := by
      by_contra! ne
      exact out ⟨(z,w),⟨mem_univ _,lt_of_le_of_ne hpw.2.1 ne.1.symm,lt_of_le_of_ne hpw.2.2 ne.2⟩,hw⟩
    rcases e with rfl|rfl;exact Or.inl hw;exact Or.inr hw
  obtain ⟨θ,he⟩:=dates a ha.1 outA
  obtain ⟨φ,hf⟩:=dates b hb.1 outB
  let h : I→ℝ:=fun t=>(A.annulus (γ t)).2
  have ch : ContinuousOn h (Icc a b):=continuous_snd.comp_continuousOn
    (A.annulus.contMDiffOn_toFun.continuousOn.comp γ.continuous.continuousOn (fun _ ht=>loc ht))
  have zero : ∀ t∈Icc a b, h t=0 → t=u := by
    intro t ht eqn;apply (hit t).mp
    refine ⟨(A.annulus (γ t)).1,?_⟩
    change A.cylinder (_,0)=γ t
    rw [←eqn];exact A.annulus.left_inv (loc ht)
  have value {z:Circle} {w:ℝ} {t:I} (e : B.cylinder (z,w)=γ t) : h t=r*w := by
    change (A.annulus (γ t)).2=_
    rw [←e]
    have mem : (z,r*w)∈A.annulus.target:=by rw [A.full];exact mem_univ _
    exact congrArg Prod.snd (A.annulus.right_inv mem)
  have signs {z:Circle} {t:I} (e : B.cylinder (z,-R)=γ t) : h t<0:= value e ▸ mul_neg_of_pos_of_neg hr (neg_lt_zero.mpr rp)
  have pl {z:Circle} {t:I} (e : B.cylinder (z,R)=γ t) : 0<h t:=value e ▸ mul_pos hr rp
  refine ⟨r,hr,min_le_left ..,a,b,θ,φ,a0,ab,b1,?_,?_,?_⟩
  · intro t ht;rw [A.scale_range];exact ⟨_,A.annulus.left_inv (loc ht)⟩
  · intro t ht ho
    rcases ht with ht|ht
    · exact outA ((le_antisymm ht (ha.2 (sub ho))) ▸ ho)
    · exact outB ((le_antisymm (hb.2 (sub ho)) ht) ▸ ho)
  · rcases he with neg|pos <;> rcases hf with neg'|pos'
    · exact False.elim (trip (ha.2 hp') (hb.2 hp') (f:=fun t=> -h t) ch.neg (fun t ht e=>zero t ht (neg_eq_zero.mp e))
        (neg_pos.mpr (signs neg)) (neg_lt_zero.mpr (pl ep)) (neg_pos.mpr (signs neg')))
    · exact Or.inl ⟨neg,pos'⟩
    · exact Or.inr ⟨pos,neg'⟩
    · exact False.elim (trip (ha.2 hn) (hb.2 hn) ch zero (pl pos) (signs en) (pl pos'))

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.topological_levels
