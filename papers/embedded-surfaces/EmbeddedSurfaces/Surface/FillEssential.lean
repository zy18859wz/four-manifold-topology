import EmbeddedSurfaces.Surface.FillMinimal

/-! An independent phase test detects a doubled axial gap itself. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped BigOperators
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
namespace SeamTest
variable {g : ℕ} (i : Fin g)
def residual (q : Plane) := outer g q* ∏ j ∈ Finset.univ.erase i, hole j q
private theorem factor (q : Plane) : profile g q=hole i q*residual i q := by
  rw [profile,←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; unfold residual; ring
private theorem residual_pos {q : Plane} (h : hole i q=0) : 0<residual i q :=
  mul_pos (hole_inside h.le) (Finset.prod_pos (fun j hj => hole_separation (Finset.ne_of_mem_erase hj).symm h.le))
def raw : C(surface g,ℂ) :=
  ⟨fun p => ⟨hole i (xy p.val)-residual i (xy p.val),p.val.2.2⟩,by
    apply Complex.equivRealProdCLM.symm.continuous.comp (f:=fun p : surface g => (hole i (xy p.val)-residual i (xy p.val),p.val.2.2))
    unfold residual outer hole xy; fun_prop⟩
theorem nz (p : surface g) : raw i p≠0 := by
  intro e
  have a : hole i (xy p.val)-residual i (xy p.val)=0 := congrArg Complex.re e
  have z : p.val.2.2=0 := congrArg Complex.im e
  have b:=sub_eq_zero.mp p.property
  change p.val.2.2^2=profile g (xy p.val) at b
  rw [factor i,z,zero_pow (by decide : 2≠0)] at b
  have zero : hole i (xy p.val)=0 := by nlinarith
  linarith [residual_pos i zero]

private theorem at_lo (p : surface g) (x : p.val.1=(gap i).lo) (y : p.val.2.1=0) : (raw i p).re<0 := by
  have h : hole i (xy p.val)=0 := by unfold hole xy; dsimp; rw [x,gap_lo,y]; ring
  change hole i (xy p.val)-residual i (xy p.val)<0; linarith [residual_pos i h]

private theorem at_hi (p : surface g) (x : p.val.1=(gap i).hi) (y : p.val.2.1=0) (z : p.val.2.2=0) : 0<(raw i p).re := by
  have A : 0<hole i (xy p.val) := by
    change 0<(p.val.1-center i)^2+p.val.2.1^2-1
    rw [x,gap_hi,y]; split_ifs <;> ring_nf <;> norm_num
  have b:=sub_eq_zero.mp p.property
  change p.val.2.2^2=profile g (xy p.val) at b
  rw [factor i,z,zero_pow (by decide : 2≠0)] at b
  have hr:=(mul_eq_zero.mp b.symm).resolve_left A.ne'
  change 0<hole i (xy p.val)-residual i (xy p.val); linarith

private def deform (q : unitInterval × Circle) : ℂ :=
  (1-(q.1.val:ℂ))*raw i ((gap i).seam q.2)+(q.1.val:ℂ)*(q.2:ℂ)
private theorem deform_nz (q : unitInterval × Circle) : deform i q≠0 := by
  let s:=gap i
  let v:=q.2
  let p:=s.seam v
  let u:=q.1.val
  let x:=s.abscissa (v:ℂ).re
  let w:=s.width*Real.sqrt (s.factor x)
  have u0 : 0≤u:=q.1.property.1
  have u1 : u≤1:=q.1.property.2
  have wpos : 0<w := mul_pos s.width_pos (Real.sqrt_pos.mpr (s.positive _ (s.abscissa_mem (Span.re_bound v))))
  have mult : 0<(1-u)*w+u := by
    rcases eq_or_lt_of_le u1 with eq|lt
    · rw [eq]; norm_num
    · linarith [mul_pos (sub_pos.mpr lt) wpos]
  intro e
  have im := congrArg Complex.im e
  change ((1-u)*(w*(v:ℂ).im)+(0-0)*(raw i p).re)+(u*(v:ℂ).im+0*(v:ℂ).re)=0 at im
  have iz : (v:ℂ).im=0 := (mul_eq_zero.mp (show ((1-u)*w+u)*(v:ℂ).im=0 by linarith)).resolve_left mult.ne'
  have sq:=Cycles.vector_sq v
  change (v:ℂ).re^2+(v:ℂ).im^2=1 at sq
  rw [iz] at sq
  have roots : ((v:ℂ).re-1)*((v:ℂ).re+1)=0 := by nlinarith
  have re := congrArg Complex.re e
  change ((1-u)*(raw i p).re-(0-0)*(raw i p).im)+(u*(v:ℂ).re-0*(v:ℂ).im)=0 at re
  rcases mul_eq_zero.mp roots with pos|neg
  · have r : (v:ℂ).re=1 := by linarith
    have tip : p.val.1=s.hi := by change s.abscissa (v:ℂ).re=s.hi; rw [r]; unfold Span.abscissa Span.width; ring
    have z : p.val.2.2=0 := by change w*(v:ℂ).im=0; rw [iz,mul_zero]
    have h:=at_hi i p tip rfl z
    rw [r] at re
    rcases eq_or_lt_of_le u1 with eq|lt
    · rw [eq] at re; norm_num at re
    · linarith [mul_pos (sub_pos.mpr lt) h]
  · have r : (v:ℂ).re= -1 := by linarith
    have tip : p.val.1=s.lo := by change s.abscissa (v:ℂ).re=s.lo; rw [r]; unfold Span.abscissa; ring
    have h:=at_lo i p tip rfl
    rw [r] at re
    rcases eq_or_lt_of_le u1 with eq|lt
    · rw [eq] at re; norm_num at re
    · linarith [mul_neg_of_pos_of_neg (sub_pos.mpr lt) h]

def phase : C(surface g,Circle) := Tube.complexDirection (raw i) (nz i)

def gap_homotopy : ((phase i).comp (gap i).seam).Homotopy (ContinuousMap.id Circle) :=
    { toContinuousMap := Tube.complexDirection ⟨deform i,by unfold deform; fun_prop⟩ (deform_nz i)
      map_zero_left z := by
        apply Subtype.ext
        change ‖deform i (0,z)‖⁻¹ • deform i (0,z)=‖raw i ((gap i).seam z)‖⁻¹ • raw i ((gap i).seam z)
        simp [deform]
      map_one_left z := by
        apply Subtype.ext
        change ‖deform i (1,z)‖⁻¹ • deform i (1,z)=(z:ℂ)
        simp [deform] }
theorem gap_essential : ¬ (gap i).seam.Nullhomotopic := by
  intro hn
  obtain ⟨z,hz⟩:=hn.comp_right (phase i)
  exact Degree.homeo_essential (Homeomorph.refl Circle) ⟨z,Homotopic.trans ⟨(gap_homotopy i).symm⟩ hz⟩

theorem fiber (p : surface g) (h : phase i p= -1) : p∈range (Cycles.holeCycle i) := by
  have e:=congrArg (fun u : Circle => (u:ℂ)) h
  change ‖raw i p‖⁻¹ • raw i p=(-1:ℂ) at e
  have r:=congrArg Complex.re e
  have z:=congrArg Complex.im e
  simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im,neg_zero] at r z
  have h0 : 0<‖raw i p‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (nz i p))
  have iz : p.val.2.2=0 := (mul_eq_zero.mp z).resolve_left h0.ne'
  have prof:=sub_eq_zero.mp p.property
  change p.val.2.2^2=profile g (xy p.val) at prof
  rw [iz,zero_pow (by decide : 2≠0),factor i] at prof
  have hole0 : hole i (xy p.val)=0 := by
    rcases mul_eq_zero.mp prof.symm with H|H; exact H
    change ‖raw i p‖⁻¹*(hole i (xy p.val)-residual i (xy p.val))= -1 at r
    rw [H,sub_zero] at r
    linarith [mul_nonneg h0.le ((Cycles.surface_domain p).2 i)]
  apply (hole_range i p).mpr
  change (p.val.1-center i)^2+p.val.2.1^2-1=0 at hole0
  exact ⟨iz,by linarith⟩

end SeamTest
theorem essential {g : ℕ} (k : Fin (2*g)) : ¬ (curve k).Nullhomotopic := by
  unfold curve; split
  · intro h; exact Detector.essential_a _ (h.comp_right (Detector.phase _))
  · exact SeamTest.gap_essential _

end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.essential
