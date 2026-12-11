import SurfaceConcordance.SevenTubeProfile

/-! Moving loops off the precise support of the replacement. -/
noncomputable section
namespace SurfaceConcordance.External
open Geometric
open scoped Manifold ContDiff

/-- Relative transversality for a path and a single point. Smoothing
is taken after a reparametrization constant on both end collars. -/
axiom path_avoid_point {n : ℕ} (hn : 2 ≤ n) {S : Type*}
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace (Euc n) S] [IsManifold (𝓡 n) ∞ S]
    (x z y : S) (ne : x ≠ y) (ne' : z ≠ y) (p : Path x z) :
    ∃ q : Path x z,p.Homotopic q ∧ ∀ t,q t ≠ y
end SurfaceConcordance.External
end
noncomputable section
namespace SurfaceConcordance.Handle
open Set Topology Manifold Filter Geometric
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Band
def inflate (t : I) (x : V) := (1 + (t:ℝ) * (max (3 / ‖x‖) 1 - 1)) • x

theorem inflate_far (t : I) {x : V} (h : 3 ≤ ‖x‖) : inflate t x = x := by
  have l : 3 / ‖x‖ ≤ 1 := (div_le_one (by linarith : 0 < ‖x‖)).mpr h
  simp [inflate,max_eq_right l]

theorem inflate_end {x : V} (h : x ≠ 0) : 3 ≤ ‖inflate 1 x‖ := by
  have pos := norm_pos_iff.mpr h
  have hn : 0 ≤ max (3/‖x‖) 1 := le_trans zero_le_one (le_max_right _ _)
  simpa [inflate,norm_smul,Real.norm_of_nonneg hn] using
    ((div_le_iff₀ pos).mp (le_max_left (3/‖x‖) 1))

section
variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace V S]
    (j : V → S) (inj : Function.Injective j) (ej : Patch.Etale (n:=2) j)

def radial (t : I) (y : S) := if h : y ∈ range j then j (inflate t h.choose) else y

include inj in
theorem radial_on (t : I) (x : V) : radial j t (j x) = j (inflate t x) := by
  have hx := mem_range_self (f:=j) x
  rw [radial,dite_eq_left hx,inj hx.choose_spec]

theorem radial_zero (y : S) : radial j 0 y = y := by
  by_cases hy : y ∈ range j
  · simp [radial,hy,inflate,hy.choose_spec]
  exact dite_eq_right hy

theorem radial_off (t : I) (y : S) (h : y ∉ j '' Metric.closedBall 0 3) : radial j t y = y := by
  by_cases hy : y ∈ range j
  · have hn : 3 ≤ ‖hy.choose‖ := by
      by_contra! e
      exact h ⟨_,by simpa using e.le,hy.choose_spec⟩
    rw [radial,dite_eq_left hy,inflate_far _ hn,hy.choose_spec]
  exact dite_eq_right hy

include inj ej in
theorem radial_cont {x w : S} (q : Path x w) (miss : ∀ t,q t ≠ j 0) :
    Continuous (fun u : I × I => radial j u.1 (q u.2)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have cq : Continuous (fun u : I × I => q u.2) := q.continuous.comp continuous_snd
  by_cases h : q z.2 ∈ range j
  · obtain ⟨a,ha⟩ := h
    obtain ⟨l,cl,e,back,_⟩ := ej.inverse a
    rw [ha] at cl e back
    have hn : l (q z.2) ≠ 0 := by rw [e]; exact fun h => miss z.2 (ha.symm.trans (congrArg j h))
    have cc : ContinuousAt (fun u : I × I => l (q u.2)) z := cl.continuousAt.comp
      (f:=fun u : I × I => q u.2) cq.continuousAt
    have ci : ContinuousAt (fun u : I × I => inflate u.1 (l (q u.2))) z := by
      have ct : ContinuousAt (fun u : I × I => (u.1:ℝ)) z :=
        (continuous_subtype_val.comp continuous_fst).continuousAt
      exact (continuousAt_const.add (ct.mul (((continuousAt_const.div cc.norm
        (norm_pos_iff.mpr hn).ne').max continuousAt_const).sub continuousAt_const))).smul cc
    apply (ej.smooth.continuous.continuousAt.comp ci).congr
    filter_upwards [(cq.continuousAt (x:=z)).eventually back] with u hu
    exact (radial_on j inj u.1 (l (q u.2))).symm.trans (congrArg (radial j u.1) hu)
  have cl := ((isCompact_closedBall (0:V) 3).image ej.smooth.continuous).isClosed
  have no : q z.2 ∉ j '' Metric.closedBall 0 3 := fun k => h (image_subset_range _ _ k)
  apply (cq.continuousAt (x:=z)).congr
  filter_upwards [(cq.continuousAt (x:=z)).eventually (cl.isOpen_compl.mem_nhds no)] with u hu
  exact (radial_off j u.1 _ hu).symm

include inj ej in
theorem path_outside [SecondCountableTopology S] [IsManifold (𝓡 2) ∞ S]
    (x w : S) (hx : x ∉ range j) (hw : w ∉ range j) (p : Path x w) :
    ∃ r : Path x w,p.Homotopic r ∧ ∀ t,r t ∉ j '' Metric.closedBall 0 2 := by
  obtain ⟨q,hq,miss⟩ := External.path_avoid_point (n:=2) (by decide) x w (j 0)
    (fun e => hx ⟨0,e.symm⟩) (fun e => hw ⟨0,e.symm⟩) p
  have hc := radial_cont j inj ej q miss
  have fix (t) : radial j t x = x := dite_eq_right hx
  have fix' (t) : radial j t w = w := dite_eq_right hw
  let r : Path x w :=
    ⟨⟨fun t => radial j 1 (q t),hc.comp (continuous_const.prodMk continuous_id)⟩,
       by simp [q.source,fix],by simp [q.target,fix']⟩
  refine ⟨r,hq.trans ⟨⟨⟨⟨_,hc⟩,fun t => radial_zero j _,fun t => rfl⟩,?_⟩⟩,?_⟩
  · intro a t ht
    change radial j a (q t) = q t
    rcases ht with h|h
    · rw [show t = 0 from h,q.source,fix]
    rw [show t = 1 from h,q.target,fix']
  · intro t
    change radial j 1 (q t) ∉ _
    by_cases h : q t ∈ range j
    · obtain ⟨a,ha⟩ := h
      have ne : a ≠ 0 := fun h => miss t (ha.symm.trans (congrArg j h))
      rw [← ha,radial_on j inj]
      rintro ⟨y,hy,e⟩
      rw [inj e] at hy
      have h2 : ‖inflate 1 a‖ ≤ 2 := by simpa using hy
      linarith [inflate_end ne]
    rw [radial,dite_eq_right h]
    exact fun e => h (image_subset_range _ _ e)

include inj ej in
theorem disk_pi_one [SecondCountableTopology S] [IsManifold (𝓡 2) ∞ S]
    {W : Type*} [TopologicalSpace W] (F f : C(S,W)) (x : S) (hx : x ∉ range j)
    (same : ∀ y,y ∉ j '' Metric.closedBall 0 2 → F y = f y) (e : F x = f x) :
    FundamentalGroup.mapOfEq F e = FundamentalGroup.map f x := by
  ext a
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  obtain ⟨r,hr,off⟩ := path_outside j inj ej x x hx hx p
  have eq : a = FundamentalGroup.fromPath ⟦r⟧ :=
    CategoryTheory.End.ext (hp.symm.trans (Path.Homotopic.Quotient.eq.mpr hr))
  rw [eq,FundamentalGroup.mapOfEq_apply]
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  exact same _ (off t)
end

end SurfaceConcordance.Handle
