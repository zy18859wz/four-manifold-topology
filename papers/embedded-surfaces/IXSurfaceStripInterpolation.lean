import IXSurfaceArcReflection
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
namespace EmbeddedSurfaces.Geometry.SurfaceSlit.Reflection

/-- Extend independent decreasing coordinate changes of the two ends of a
rectangle across its width, exchanging its two full longitudinal sides. -/
theorem rectangle (u v : Width≃ₜWidth) (du : StrictAnti u) (dv : StrictAnti v)
    (ul : u lo=hi) (uh : u hi=lo) (vl : v lo=hi) (vh : v hi=lo) :
    ∃ F : I×Width ≃ₜ I×Width,(∀ p,(F p).1=p.1) ∧
      (∀ t,F (t,lo)=(t,hi)) ∧ (∀ t,F (t,hi)=(t,lo)) ∧
      (∀ s,F (0,s)=(0,u s)) ∧ ∀s,F (1,s)=(1,v s) := by
  let a (p : I×Width):=(1-p.1.val)*(u p.2).val+p.1.val*(v p.2).val
  have ca : Continuous a := by unfold a; fun_prop
  have mem (p : I×Width) : a p∈Icc (-1:ℝ) 1 := by
    dsimp only [a]
    have p0:=p.1.property.1
    have p1:=sub_nonneg.mpr p.1.property.2
    constructor
    · nlinarith [mul_nonneg p1 (sub_nonneg.mpr (u p.2).property.1),mul_nonneg p0 (sub_nonneg.mpr (v p.2).property.1)]
    · nlinarith [mul_nonneg p1 (sub_nonneg.mpr (u p.2).property.2),mul_nonneg p0 (sub_nonneg.mpr (v p.2).property.2)]
  let f : C(I×Width,I×Width):=⟨fun p=>(p.1,⟨a p,mem p⟩),continuous_fst.prodMk (ca.subtype_mk _)⟩
  have fa (t : I) (s : Width) : (f (t,s)).2.val=(1-t.val)*(u s).val+t.val*(v s).val:=rfl
  have flipLo (t : I) : (f (t,lo)).2.val=1:=by rw [fa,ul,vl]; change (1-_) * 1 + _*1=1; ring
  have flipHi (t : I) : (f (t,hi)).2.val= -1:=by rw [fa,uh,vh]; change (1-_) * (-1) + _*(-1) = -1; ring
  have dec (t : I) : StrictAnti (fun s : Width => (f (t,s)).2.val) := by
    intro x y xy; change (f (t,y)).2.val < (f (t,x)).2.val; rw [fa,fa]
    have hu : (u y).val < (u x).val:=du xy
    have hv : (v y).val < (v x).val:=dv xy
    rcases eq_or_lt_of_le t.property.1 with h|h
    · rw [←h]; simpa using hu
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le (sub_nonneg.mpr t.property.2))
        (mul_lt_mul_of_pos_left hv h)
  have inj : Injective f := by
    rintro ⟨t,x⟩ ⟨s,y⟩ e
    obtain rfl : t=s:=congrArg Prod.fst e
    exact Prod.ext rfl ((dec t).injective (congrArg (fun p : I×Width=>p.2.val) e))
  have sur : Surjective f := by
    let : PreconnectedSpace Width:=Subtype.preconnectedSpace isPreconnected_Icc
    rintro ⟨t,x⟩
    have c : Continuous (fun s : Width=>(f (t,s)).2.val):=by fun_prop
    have ord:=(isPreconnected_range c).ordConnected
    obtain ⟨s,hs⟩:=ord.out (mem_range_self hi) (mem_range_self lo)
      (show x.val∈Icc (f (t,hi)).2.val (f (t,lo)).2.val by rw [flipLo,flipHi]; exact x.property)
    exact ⟨(t,s),Prod.ext rfl (Subtype.ext hs)⟩
  let F : I×Width ≃ₜI×Width :=
    Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨inj,sur⟩) f.continuous
  refine ⟨F,fun _=>rfl,fun t=>Prod.ext rfl (Subtype.ext (flipLo t)),fun t=>Prod.ext rfl (Subtype.ext (flipHi t)),?_,?_⟩
  · intro s; refine Prod.ext rfl (Subtype.ext ?_); change (f (0,s)).2.val=(u s).val
    simp [fa]
  · intro s; refine Prod.ext rfl (Subtype.ext ?_); change (f (1,s)).2.val=(v s).val
    simp [fa]
end EmbeddedSurfaces.Geometry.SurfaceSlit.Reflection
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Reflection.rectangle
