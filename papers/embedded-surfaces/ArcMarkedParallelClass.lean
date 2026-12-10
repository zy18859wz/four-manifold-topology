import IntrinsicCoreLabels
import EmbeddedSurfaces.Surface.LabelPolygon

/-! Parallel circles in an actual surgery cylinder are ambient-isotopic
through width_pos homeomorphisms of the parameter surface. -/
noncomputable section
open Function Set Topology
open scoped Classical
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open Labels
variable {S : ClosedOriented 2} (A : Site S)
private def width (h : ℝ) := |h|+1
private theorem width_pos (h : ℝ) : 0<width h := by unfold width; positivity
private def tent (R x : ℝ) := max 0 (R-|x|)
private def shift (h : ℝ) (t : unitInterval) (x : ℝ) := x+(t.val*h/width h)*tent (width h) x
private theorem shift_off {h x : ℝ} (t : unitInterval) (hx : width h≤|x|) : shift h t x=x := by
  simp [shift,tent,max_eq_left (sub_nonpos.mpr hx)]
private theorem shift_bij (h : ℝ) (t : unitInterval) : Bijective (shift h t) := by
  have lip (x y : ℝ) : |tent (width h) x-tent (width h) y|≤|x-y| := by
    have v:=abs_max_sub_max_le_max (0:ℝ) (width h-|x|) 0 (width h-|y|)
    simp only [sub_self,abs_zero,max_eq_right (abs_nonneg (_:ℝ))] at v
    rw [show width h-|x|-(width h-|y|)= |y|-|x| by ring] at v
    exact v.trans ((abs_abs_sub_abs_le_abs_sub y x).trans_eq (abs_sub_comm ..))
  have bound : |t.val*h/width h|<1 := by
    rw [abs_div,abs_mul,abs_of_pos (width_pos h),abs_of_nonneg t.property.1,div_lt_one (width_pos h)]
    have v:=mul_le_mul_of_nonneg_right t.property.2 (abs_nonneg h)
    unfold width; linarith
  constructor
  · apply StrictMono.injective
    intro x y hxy
    have δ := (mul_le_mul_of_nonneg_left (lip x y) (abs_nonneg (t.val*h/width h))).trans_lt
      (mul_lt_mul_of_pos_right bound (abs_pos.mpr (sub_ne_zero.mpr hxy.ne)))
    rw [one_mul,abs_of_neg (sub_neg.mpr hxy),←abs_mul] at δ
    have v := (abs_lt.mp δ).2
    unfold shift
    nlinarith only [v]
  · intro x
    let R := width h+|x|
    have hR : width h≤R := le_add_of_nonneg_right (abs_nonneg _)
    have r₀ := (width_pos h).le.trans hR
    have l : shift h t (-R) = -R := shift_off t (by simpa [abs_of_nonneg r₀] using hR)
    have r : shift h t R=R := shift_off t (by simpa [abs_of_nonneg r₀] using hR)
    have range := intermediate_value_Icc (a:= -R) (b:=R) (f:=shift h t) (by linarith)
      (show Continuous (shift h t) by unfold shift tent; fun_prop).continuousOn
    obtain ⟨y,_,hy⟩ := range (show x ∈ Icc (shift h t (-R)) (shift h t R) by
      rw [l,r]; have := le_abs_self x; have := neg_abs_le x
      dsimp [R]; constructor <;> linarith [width_pos h])
    exact ⟨y,hy⟩

private def move (h : ℝ) (t : unitInterval) (x : S.carrier) : S.carrier :=
  if x∈A.annulus.source then A.cylinder ((A.annulus x).1,shift h t (A.annulus x).2) else x

private theorem coords (z : Circle) (x : ℝ) : A.annulus (A.cylinder (z,x))=(z,x) :=
  A.annulus.right_inv (A.full ▸ mem_univ _)
private theorem source (z : Circle) (x : ℝ) : A.cylinder (z,x)∈A.annulus.source :=
  A.annulus.map_target (A.full ▸ mem_univ _)
private theorem on_chart (h : ℝ) (t : unitInterval) (z : Circle) (r : ℝ) :
    move A h t (A.cylinder (z,r))=A.cylinder (z,shift h t r) := by simp [move,source,coords]

private theorem move_bij (h : ℝ) (t : unitInterval) : Bijective (move A h t) := by
  have pre (x) (hx : x∈A.annulus.source) : A.cylinder (A.annulus x)=x := A.annulus.left_inv hx
  constructor
  · intro x y e
    by_cases hx : x∈A.annulus.source <;> by_cases hy : y∈A.annulus.source
    · simp only [move,ite_eq_left hx,ite_eq_left hy] at e
      have eqn := A.cylinder_open.injective e
      have hyx : (A.annulus x).2=(A.annulus y).2 := (shift_bij h t).injective (congrArg Prod.snd eqn)
      have ux := congrArg Prod.fst eqn
      have e₀ : A.annulus x=A.annulus y := Prod.ext ux hyx
      exact (pre x hx).symm.trans ((congrArg A.cylinder e₀).trans (pre y hy))
    · simp only [move,ite_eq_left hx,ite_eq_right hy] at e
      exact (hy (e ▸ source A _ _)).elim
    · simp only [move,ite_eq_right hx,ite_eq_left hy] at e
      exact (hx (e.symm ▸ source A _ _)).elim
    · simpa only [move,ite_eq_right hx,ite_eq_right hy] using e
  · intro x
    by_cases hx : x∈A.annulus.source
    · obtain ⟨r,hr⟩ := (shift_bij h t).surjective (A.annulus x).2
      exact ⟨A.cylinder ((A.annulus x).1,r),by rw [on_chart,hr]; exact pre x hx⟩
    · exact ⟨x,by simp [move,hx]⟩

private theorem shift_cont (h : ℝ) : Continuous (fun p : unitInterval×ℝ => shift h p.1 p.2) := by
  unfold shift tent; fun_prop

private theorem move_cont (h : ℝ) : Continuous (fun p : unitInterval×S.carrier => move A h p.1 p.2) := by
  let K := A.cylinder '' (univ ×ˢ Icc (-(width h)) (width h))
  have kc : IsCompact K := (isCompact_univ.prod isCompact_Icc).image A.cylinder.continuous
  have off (t : unitInterval) (x : S.carrier) (hx : x∉K) : move A h t x=x := by
    by_cases hs : x∈A.annulus.source
    · have out : width h≤|(A.annulus x).2| := by
        by_contra! ht
        exact hx ⟨A.annulus x,⟨mem_univ _,(abs_lt.mp ht).1.le,(abs_lt.mp ht).2.le⟩,A.annulus.left_inv hs⟩
      simp only [move,ite_eq_left hs,shift_off t out]; exact A.annulus.left_inv hs
    · simp [move,hs]
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hs : p.2∈A.annulus.source
  · have co := A.annulus.contMDiffOn_toFun.continuousOn.continuousAt (A.annulus.open_source.mem_nhds hs)
    have co' := co.comp (continuous_snd.continuousAt (x:=p))
    have v := (shift_cont h).continuousAt.comp (continuous_fst.continuousAt.prodMk co'.snd)
    apply (A.cylinder.continuous.continuousAt.comp (co'.fst.prodMk v)).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (A.annulus.open_source.mem_nhds hs)] with x hx
    exact ite_eq_left hx
  · have outside : p.2∉K := by rintro ⟨⟨z,u⟩,_,he⟩; exact hs (he ▸ source A z u)
    apply continuous_snd.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (kc.isClosed.isOpen_compl.mem_nhds outside)] with x hx
    exact off x.1 x.2 hx

def parallelImage (h : ℝ) : CircleImage S :=
  ⟨range (fun z : Circle=>A.cylinder (z,h)),⟨⟨_,A.cylinder.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    A.cylinder_open.isEmbedding.comp (isEmbedding_prodMkLeft h),rfl⟩⟩

/-- The coordinate deformation is a genuine ambient isotopy of the compact
surface, with both directions jointly continuous in time. -/
private theorem family (h : ℝ) : ∃ F : Family (⊤ : Subgroup (S.carrier ≃ₜ S.carrier)),
    (F.atTime 0).val=1 ∧ ∀ t x,(F.atTime t).val x=move A h t x := by
  let f (p : unitInterval×S.carrier) := (p.1,move A h p.1 p.2)
  have bij : Bijective f := by
    constructor
    · rintro ⟨t,x⟩ ⟨s,y⟩ e
      obtain rfl : t=s := congrArg Prod.fst e
      exact Prod.ext rfl ((move_bij A h t).1 (congrArg Prod.snd e))
    · rintro ⟨t,x⟩
      obtain ⟨y,hy⟩ := (move_bij A h t).2 x
      exact ⟨(t,y),Prod.ext rfl hy⟩
  let E := Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f bij) (continuous_fst.prodMk (move_cont A h))
  let slice (t : unitInterval) := Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective (move A h t) (move_bij A h t))
    ((move_cont A h).comp (continuous_const.prodMk continuous_id))
  have inv (t : unitInterval) (x : S.carrier) : (slice t).symm x=(E.symm (t,x)).2 := by
    have e := E.apply_symm_apply (t,x)
    have ht : (E.symm (t,x)).1=t := congrArg Prod.fst e
    have hx : move A h (E.symm (t,x)).1 (E.symm (t,x)).2=x := congrArg Prod.snd e
    rw [ht] at hx
    exact (slice t).symm_apply_eq.mpr hx.symm
  let F : Family (⊤ : Subgroup (S.carrier ≃ₜ S.carrier)) :=
    {atTime := fun t=>⟨slice t,Subgroup.mem_top _⟩
     forward := move_cont A h
     backward := by
       change Continuous (fun p : unitInterval×S.carrier => (slice p.1).symm p.2)
       simp_rw [inv]
       exact continuous_snd.comp E.symm.continuous }
  refine ⟨F,?_,fun _ _=>rfl⟩
  ext x
  change move A h 0 x=x
  unfold move
  split
  · simpa [shift,Site.cylinder] using A.annulus.left_inv (x:=x) (by assumption)
  · rfl

theorem parallel_class (h : ℝ) : curveClass S (parallelImage A h)=A.coreCurve.cls := by
  obtain ⟨F,id₀,action⟩ := family A h
  let Apos : Family (positive S) :=
    { atTime t := ⟨_,Labels.preserves_slice F id₀ t⟩
      forward := F.forward
      backward := F.backward }
  apply Eq.symm
  apply Quotient.sound
  refine ⟨Apos.atTime 1,⟨Apos,Subtype.ext id₀,rfl⟩,?_⟩
  apply Subtype.ext
  change (F.atTime 1).val '' (range (fun z : Circle=>A.cylinder (z,0)))=range (fun z : Circle=>A.cylinder (z,h))
  rw [←range_comp]
  apply congrArg range
  funext z
  change (F.atTime 1).val (A.cylinder (z,0))=A.cylinder (z,h)
  rw [action,on_chart]
  have ex : shift h 1 0=h := by
    simp [shift,tent,max_eq_right (width_pos h).le,(width_pos h).ne']
  rw [ex]
end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.parallel_class
