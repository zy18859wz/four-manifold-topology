import Batteries.Tactic.OpenPrivate
import VIIIPoleArc
import VIIIParametrizedInput

/-! Transport of parametrized arc germs gives the full signed long presentation.
The ambient change is used on the original parametrization at all points. -/
noncomputable section
open Set Function Topology Manifold Filter ContinuousMap
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace EmbeddedSurfaces.Geometry.KnotChoice.PalaisArc
open KnotClosure Rim RimIncidence OrientedCap FatLong
/-- Ambient transitivity of two parametrized regular smooth arc germs in the connected
three-sphere. Only the endpoint of the ambient isotopy is required. -/
def Germs : Prop := ∀ f g : ℝ→S₃,
  ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ f → Injective f → (∀t,Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) f t)) →
  ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ g → Injective g → (∀t,Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) g t)) →
  ∃ h : S₃ ≃ₘ⟮𝓡 3,𝓡 3⟯ S₃, (ContinuousMap.id S₃).Homotopic (h.toHomeomorph : C(_,_)) ∧
    (h ∘ f) =ᶠ[𝓝 0] g

/-- The ordinary interval disk theorem in the boundaryless three-sphere, for
parametrized embedded intervals that extend smoothly across their endpoints. -/
def Disks : Prop := ∀ f g : ℝ→S₃,
    (∀ k ∈ ({f,g} : Set (ℝ→S₃)), ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ k ∧
      IsEmbedding (fun u : Set.Icc (-1:ℝ) 1=> k u.val) ∧
      ∀ t∈Set.Icc (-1:ℝ) 1,Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) k t)) →
    ∃ h : S₃ ≃ₘ⟮𝓡 3,𝓡 3⟯ S₃, (ContinuousMap.id S₃).Homotopic (h.toHomeomorph : C(_,_)) ∧
      ∀ t∈Set.Icc (-1:ℝ) 1,h (f t)=g t

theorem germs_of_disks (disks : Disks) : Germs := by
  intro f g sf fi fr sg gi gr
  have emb (k : ℝ→S₃) (sk : Continuous k) (ki : Injective k) :
      IsEmbedding (fun u : Set.Icc (-1:ℝ) 1=> k u.val) :=
    ((sk.comp continuous_subtype_val).isClosedEmbedding (ki.comp Subtype.val_injective)).isEmbedding
  obtain ⟨h,hom,onDisk⟩:=disks f g (by
    intro k hk
    rcases (show k=f ∨ k=g by simpa using hk) with rfl|rfl
    · exact ⟨sf,emb _ sf.continuous fi,fun t _=>fr t⟩
    · exact ⟨sg,emb _ sg.continuous gi,fun t _=>gr t⟩)
  exact ⟨h,hom,Filter.mem_of_superset (Icc_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))
    (fun t ht=>onDisk t ht)⟩

open private tangent_ends extension extension_smooth regular from VIIIFrameNormal
private theorem fat_regular {a : ℝ→Slice} (smooth : ContDiff ℝ ∞ a) (inj : Injective a)
    (nz : ∀t,deriv a t≠0) (ends : ∀ t,1≤|t| → a t=straight t) : Nonempty (RelativeGerm a) := by
  obtain ⟨da,hT⟩:=contDiff_infty_iff_deriv.mp smooth
  let cone (p : ℝ×ℝ):=p.2 • deriv a p.1
  have diff : Differentiable ℝ cone := by unfold cone; have dt := hT.differentiable (by simp); fun_prop
  have dim : Module.finrank ℝ (ℝ×ℝ)<Module.finrank ℝ Slice:=by simp [Module.finrank_prod,Complex.finrank_real_complex]
  obtain ⟨v,out⟩:=(diff.dense_compl_range_of_finrank_lt_finrank dim).nonempty
  have away (t r : ℝ) : r • deriv a t≠v:=fun e=>out ⟨(t,r),e⟩
  have endCoord : v.2≠0:=by
    intro zero
    apply away 1 v.1
    rw [tangent_ends da ends 1 (by norm_num)]
    exact Prod.ext (by simp) (by simp [zero])
  apply LongNeighborhood.tubular inj (extension a v) (extension_smooth smooth v) (fun t=>by simp [extension])
    (fun t=>regular smooth v t (nz t) (away t) endCoord)
  intro t ht z
  rw [extension,ends t ht,tangent_ends da ends t ht,LongFrame.normal_end v endCoord]
  exact Prod.ext (add_zero _) (zero_add _)

private theorem knot_regular (W : ClassicalKnot) (p : S₁) (L : Euclid 1≃L[ℝ]ℝ) (J : Euclid 3≃L[ℝ]Slice) :
    ContDiff ℝ ∞ (puncturedKnot W p L J) ∧ Injective (puncturedKnot W p L J) ∧
    ∀t,deriv (puncturedKnot W p L J) t≠0 := by
  let a:=coordinates p L
  let b:=coordinates (W.val p) J
  have src (t : ℝ) : t∈a.target := by change _∈(puncture p L).target; simp
  have tgt (t : ℝ) : W.val (a.symm t)∈b.source := by
    have mem:=a.map_target (src t)
    change _∈(puncture p L).source at mem
    change _∈(puncture (W.val p) J).source
    rw [puncture_source] at mem ⊢
    exact fun eqn=>mem (W.property.isEmbedding.injective eqn)
  have s t:=a.symm.isLocalDiffeomorphAt _ _ _ (src t)
  have d t:=b.isLocalDiffeomorphAt _ _ _ (tgt t)
  have hw:=W.property.contMDiff
  let k:=puncturedKnot W p L J
  have smooth : ContDiff ℝ ∞ k:=by
    apply ContMDiff.contDiff
    intro t
    exact (d t).contMDiffAt.comp t ((hw _).comp t (s t).contMDiffAt)
  refine ⟨smooth,fun _ _ eqn=>a.symm.injOn (src _) (src _) (W.property.isEmbedding.injective
    (b.injOn (tgt _) (tgt _) eqn)),?_⟩
  intro t ht
  have mi : Injective (mfderiv 𝓘(ℝ,ℝ) sliceModel k t):=by
    change Injective (mfderiv _ _ (b ∘ (W.val ∘ a.symm)) t)
    rw [mfderiv_comp t ((d t).mdifferentiableAt (by simp))
      ((hw.mdifferentiable (by simp) _).comp t ((s t).mdifferentiableAt (by simp))),
      mfderiv_comp t (hw.mdifferentiable (by simp) _) ((s t).mdifferentiableAt (by simp))]
    exact ((d t).isInvertible_mfderiv (by simp)).injective.comp
      ((W.property.isImmersion.mfderiv_injective (by simp) _).comp ((s t).isInvertible_mfderiv (by simp)).injective)
  rw [mfderiv_eq_fderiv] at mi
  have ii : Injective (fderiv ℝ k t):=mi
  have eqn : fderiv ℝ k t (1:ℝ)=fderiv ℝ k t 0 := by rw [map_zero]; exact ht
  exact one_ne_zero (ii eqn)

theorem standardized (move : Germs) (K : ClassicalKnot) (p : S₁) (q : S₃)
    (L : Euclid 1≃L[ℝ]ℝ) (J : Euclid 3≃L[ℝ]Slice) :
    ∃ (W : ClassicalKnot) (h : S₃ ≃ₘ⟮𝓡 3,𝓡 3⟯ S₃)
      (L' : Euclid 1≃L[ℝ]ℝ) (J' : Euclid 3≃L[ℝ]Slice),
      (ContinuousMap.id S₃).Homotopic (h.toHomeomorph : C(_,_)) ∧ (∀ x,h (K.val x)=W.val x) ∧
      W.val p=q ∧ ∀t,1≤|t| → puncturedKnot W p L' J' t=straight t := by
  let v : Slice:=(1,0)
  have v0 : v≠0:=by simp [v]
  let a:=arc p L (1:ℝ)
  let b:=arc q J v
  have sa:=arc_smooth p L (1:ℝ)
  have sb:=arc_smooth q J v
  have ra:=arc_regular_at p L one_ne_zero
  have rb:=arc_regular_at q J v0
  have sk:=K.property.contMDiff
  have regularK (t : ℝ) : Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) (K.val ∘ a) t):=by
    rw [mfderiv_comp t (sk.mdifferentiable (by simp) _) (sa.mdifferentiable (by simp) _)]
    exact (K.property.isImmersion.mfderiv_injective (by simp) _).comp (ra t)
  obtain ⟨h,hom,agree⟩:=move (K.val ∘ a) b (sk.comp sa) (K.property.isEmbedding.injective.comp (arc_injective p L one_ne_zero)) regularK sb (arc_injective q J v0) rb
  let W : ClassicalKnot:=⟨h ∘ K.val,⟨K.property.isImmersion.comp_diffeomorph h,
    h.toHomeomorph.isEmbedding.comp K.property.isEmbedding⟩⟩
  have pole : W.val p=q:=by simpa [W,a,b,comp_def] using agree.eq_of_nhds
  obtain ⟨ε,pos,ball⟩:=Metric.mem_nhds_iff.mp agree
  let R:=1+ε⁻¹
  have rp : 0<R:=by dsimp [R]; positivity
  let D:=dilation ℝ R⁻¹ (inv_pos.mpr rp)
  let C:=dilation Slice R⁻¹ (inv_pos.mpr rp)
  refine ⟨W,h,L.trans D,J.trans C,hom,fun _=>rfl,pole,?_⟩
  intro t ht
  have pt : t≠0:=by intro hz; norm_num [hz] at ht
  have ht' : R*t≠0:=mul_ne_zero rp.ne' pt
  have invSize : |(R*t)⁻¹|<ε:=by
    rw [abs_inv,inv_lt_comm₀ (abs_pos.mpr ht') pos,abs_mul,abs_of_pos rp]
    exact lt_of_lt_of_le (by dsimp [R]; linarith : ε⁻¹<R) (le_mul_of_one_le_right rp.le ht)
  have eqn:=ball (show (R*t)⁻¹∈Metric.ball (0:ℝ) ε by simpa [Metric.mem_ball,Real.dist_eq] using invSize)
  change h (K.val (a (R*t)⁻¹))=b (R*t)⁻¹ at eqn
  dsimp only [a,b] at eqn
  rw [arc_reciprocal p L one_ne_zero ht',arc_reciprocal q J v0 ht',smul_eq_mul,mul_one] at eqn
  have coord := congrArg (puncture q J) eqn
  rw [(puncture q J).right_inv (by simp)] at coord
  rw [puncturedKnot,pole]
  change C (puncture q J (W.val ((puncture p L).symm (D.symm t))))=_
  have td : D.symm t=R*t := by change (R⁻¹)⁻¹*t=R*t; rw [inv_inv]
  rw [td,show W.val ((puncture p L).symm (R*t))=h (K.val ((puncture p L).symm (R*t))) from rfl,coord]
  change R⁻¹ • ((R*t) • v)=straight t
  rw [smul_smul,←mul_assoc,inv_mul_cancel₀ rp.ne',one_mul]
  exact Prod.ext (by simp [v,straight]) (by simp [v,straight])

/-- The compactification of each actual knot has exactly the required parametrized,
signed model after applying the positive-normal-turn comparison. -/
theorem parametrized (move : Germs) : Parametrized := by
  intro K
  let p : S₁:=⟨EuclideanSpace.single (0:Fin 2) 1,by simp [EuclideanSpace.single]⟩
  let q : S₃:=⟨EuclideanSpace.single (0:Fin 4) 1,by simp [EuclideanSpace.single]⟩
  let L₀ : Euclid 1≃L[ℝ]ℝ:=ContinuousLinearEquiv.ofFinrankEq (by simp)
  let J₀ : Euclid 3≃L[ℝ]Slice:=ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod,Complex.finrank_real_complex])
  obtain ⟨W,h,L,J,hom,pair,_,ends⟩:=standardized move K p q L₀ J₀
  obtain ⟨sm,inj,nz⟩:=knot_regular W p L J
  obtain ⟨T⟩:=fat_regular sm inj nz ends
  obtain ⟨B,D,A,_,on_axis⟩:=cylinder T
  have agree (t : ℝ) : (axis B).arc t=puncturedKnot W p (L.trans D) (J.trans A) t:=on_axis t
  let P:=presentation B p (L.trans D) (J.trans A) (congrArg range (funext agree))
  exact ⟨W,h,P,hom,pair,agree⟩
theorem parametrized_of_disks (disks : Disks) : Parametrized := parametrized (germs_of_disks disks)

end EmbeddedSurfaces.Geometry.KnotChoice.PalaisArc
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.PalaisArc.standardized

#print axioms EmbeddedSurfaces.Geometry.KnotChoice.PalaisArc.parametrized

#print axioms EmbeddedSurfaces.Geometry.KnotChoice.PalaisArc.parametrized_of_disks
