import EmbeddedSurfaces.Geometry.RimBothFactors

/-! A transport on the surface is determined, up to a gauge trivial on
the two banks, by its restriction away from the open surgery band and
one transverse path. The complement of the annulus may be disconnected. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
open RimIncidence
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F)
  {k : LongArc} (s : Cutoff k) {G : Type*} [Group G]
local notation "S" => F.surface.carrier
local notation "A" => c.annulus
local notation "j" => annulusSource c

private def line (a b : ℝ) : Path a b where
  toFun t := (1-t.val)*a+t.val*b
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private theorem source_access (w : Annulus) (hw : s.d ≤ |w.2|) : j w ∈ access c s := by
  intro _
  change s.d ≤ |(A ((c.annulus).symm w)).2|
  exact hw.trans_eq (congrArg (fun b : Annulus => |b.2|) (c.annulus.right_inv (c.annulus_target w))).symm

private theorem bank_surjective (d : ℝ) :
    Surjective (onLoops ((ContinuousMap.id Circle).prodMk (ContinuousMap.const _ d)) 1) := by
  intro x
  let f : C(Circle,Annulus) := (ContinuousMap.id _).prodMk (ContinuousMap.const _ d)
  refine ⟨(product (1:Circle) d x).1,(product (1:Circle) d).injective (Prod.ext ?_ (Subsingleton.elim _ _))⟩
  change onLoops ContinuousMap.fst _ (onLoops f 1 _) = _
  rw [←onLoops_comp]
  apply MulOpposite.unop_injective
  apply CategoryTheory.End.ext
  change (toPathClass ((product (1:Circle) d x).1)).map (ContinuousMap.fst.comp f) = toPathClass ((product (1:Circle) d x).1)
  generalize toPathClass ((product (1:Circle) d x).1) = z
  induction z using Path.Homotopic.Quotient.ind with
  | mk a => rfl

/-- Agreement on paths in both banks and on one actual transverse crossing
gives agreement on all based loops with basepoint in either bank or outside
the chart. No condition on an itinerary or a presentation is used. -/
theorem annular_descent (P Q : Transport S G)
    (outside : ∀ {x y : S} (p : Path x y), (∀ t, p t ∈ access c s) → P.path p = Q.path p)
    (through : P.path (crossing c s 1) = Q.path (crossing c s 1))
    {q : S} (hq : q ∈ access c s) : P.loops q = Q.loops q := by
  classical
  let p := P.pull j
  let v := Q.pull j
  let lower : C(Circle,Annulus) := (ContinuousMap.id _).prodMk (ContinuousMap.const _ (-s.d))
  have localLoops (z : Arrow ((1:Circle),-s.d) ((1:Circle),-s.d)) : p.val z = v.val z := by
    obtain ⟨a,ha⟩ := bank_surjective (-s.d) (toLoop z)
    have hz := congrArg toPathClass ha
    change (toPathClass a).map lower = z at hz
    rw [←hz]
    generalize toPathClass a = w
    induction w using Path.Homotopic.Quotient.ind with
    | mk w =>
      apply outside (((w.map lower.continuous).map (annulusSource c).continuous))
      intro t
      apply source_access
      change s.d ≤ |(-s.d)|
      rw [abs_neg,abs_of_pos s.hd]
  obtain ⟨u,hu,base⟩ := v.exists_gauge p ((1:Circle),-s.d) 1 (fun z => by simpa using localLoops z)
  have carry {x y : Annulus} (a : Path x y) (start : u x=1) (agree : p.path a=v.path a) :
      u y=1 := by
    rw [hu,Transport.gauge_path,start,one_mul] at agree
    exact inv_eq_one.mp (mul_left_cancel (show v.path a * (u y)⁻¹ = v.path a * 1 by simpa using agree))
  let bridge := (Path.refl (1:Circle)).prod (line (-s.d) s.d)
  have top : u ((1:Circle),s.d)=1 := carry bridge base through
  have unit_bank (w : Annulus) (hw : s.d ≤ |w.2|) : u w=1 := by
    have side := le_abs.mp hw
    rcases side with pos | neg
    · let a := (PathConnectedSpace.somePath (1:Circle) w.1).prod (line s.d w.2)
      apply carry a top
      apply outside (a.map (annulusSource c).continuous)
      intro t
      apply source_access
      apply le_trans _ (le_abs_self _)
      change s.d ≤ (1-t.val)*s.d+t.val*w.2
      nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr pos)]
    · let a := (PathConnectedSpace.somePath (1:Circle) w.1).prod (line (-s.d) w.2)
      apply carry a base
      apply outside (a.map (annulusSource c).continuous)
      intro t
      apply source_access
      apply le_trans _ (neg_le_abs _)
      change s.d ≤ -((1-t.val)*(-s.d)+t.val*w.2)
      nlinarith [mul_nonneg t.property.1 (show 0 ≤ -s.d-w.2 by linarith)]
  let g (x : S) := if x ∈ (c.annulus).source then u (A x) else 1
  have good {x : S} (hx : x ∈ access c s) : g x=1 := by
    by_cases h : x ∈ (c.annulus).source
    · simpa [g,h] using unit_bank (A x) (hx h)
    · simp [g,h]
  let U : Bool → Set S := fun b => if b then (c.annulus).source else (band c s)ᶜ
  have cover : TransportCover (fun b => P.pull (into (U b))) := by
    constructor
    · intro b; cases b
      · exact ((isCompact_univ.prod isCompact_Icc).image (annulusSource c).continuous).isClosed.isOpen_compl
      · exact (c.annulus).open_source
    · intro x
      by_cases h : x ∈ band c s
      · obtain ⟨w,_,rfl⟩ := h; exact ⟨true,(c.annulus).map_target (c.annulus_target w)⟩
      · exact ⟨false,h⟩
    · intro i l a b d e t z h
      exact P.path_congr h
  have gl : P=Q.gauge g := (cover.unique_gluing P (fun _ => rfl)).symm.trans
    (cover.unique_gluing _ (by
      intro b
      apply Transport.ext_path
      intro x y a
      cases b with
      | false =>
        have ax (t : unitInterval) : (a t).val ∈ access c s := by
          intro h
          by_contra! small
          apply (a t).property
          exact ⟨A (a t).val,⟨mem_univ _,abs_le.mp small.le⟩,(c.annulus).left_inv h⟩
        have sx : g x.val=1 := good (a.source ▸ ax 0)
        have sy : g y.val=1 := good (a.target ▸ ax 1)
        change g x.val * Q.path _ * (g y.val)⁻¹ = P.path _
        rw [sx,sy,one_mul,inv_one,mul_one]
        exact (outside _ ax).symm
      | true =>
        let f : C(U true,Annulus) := ⟨fun x => A x.val,continuousOn_iff_continuous_domRestrict.mp c.annulus.contMDiffOn_toFun.continuousOn⟩
        have eqp := congrArg (fun t : Transport Annulus G => t.path (a.map f.continuous)) hu
        have vv (t : unitInterval) : j (f (a t)) = (a t).val := (c.annulus).left_inv (a t).property
        have cp := P.path_congr (p:=(a.map f.continuous).map (annulusSource c).continuous) (q:=a.map (into (U true)).continuous) vv
        have cq := Q.path_congr (p:=(a.map f.continuous).map (annulusSource c).continuous) (q:=a.map (into (U true)).continuous) vv
        change P.path _ = u _ * Q.path _ * (u _)⁻¹ at eqp
        rw [cp,cq] at eqp
        change g x.val * Q.path _ * (g y.val)⁻¹ = P.path _
        have gx : g x.val = u (f x) := if_pos x.property
        have gy : g y.val = u (f y) := if_pos y.property
        rw [gx,gy]
        exact eqp.symm))
  ext z
  change P.val (toPathClass z) = Q.val _
  rw [gl,Transport.gauge_val,good hq]; simp

end EmbeddedSurfaces.Geometry.Rim.NormalUpdate
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.annular_descent
