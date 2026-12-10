import EmbeddedSurfaces.Geometry.RimAdaptedCrossing

/-! Choosing an intrinsic surgery width before any ambient replacements.
A positive linear rescaling leaves the entire open annulus and the signed
central parametrization fixed and excludes any compact set off the core. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 650000
namespace EmbeddedSurfaces.Geometry.Rim.History
open RimIncidence
private def dilate (r : ℝ) (hr : 0<r) : Diffeomorph annulusModel annulusModel Annulus Annulus ∞ where
  toFun q := (q.1,r*q.2)
  invFun q := (q.1,q.2/r)
  left_inv q := Prod.ext rfl (by dsimp; field_simp)
  right_inv q := Prod.ext rfl (by dsimp; field_simp)
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_const.mul contMDiff_snd)
  contMDiff_invFun := by
    simp only [div_eq_mul_inv]
    exact contMDiff_fst.prodMk (contMDiff_snd.mul contMDiff_const)

variable {S : ClosedOriented 2} (A : Site S)

/-- Inverse chart height t is sent to r*t in the old cylinder. -/
def Site.scale (r : ℝ) (hr : 0<r) : Site S :=
  { A with annulus := A.annulus.trans (dilate r hr).symm.toPartialDiffeomorph
           full := by change univ ∩ _ ⁻¹' A.annulus.target=univ; simp [A.full] }

theorem Site.scale_apply (r : ℝ) (hr : 0<r) (z : Circle) (t : ℝ) :
    (A.scale r hr).cylinder (z,t)=A.cylinder (z,r*t) := rfl

theorem Site.scale_core (r : ℝ) (hr : 0<r) :
    AnnularCut.core (A.scale r hr).cylinder=AnnularCut.core A.cylinder := by
  ext z; change A.cylinder (z,r*0)=A.cylinder (z,0); rw [mul_zero]

theorem Site.scale_range (r : ℝ) (hr : 0<r) : range (A.scale r hr).cylinder=range A.cylinder := by
  ext x
  constructor
  · rintro ⟨⟨z,t⟩,rfl⟩; exact ⟨(z,r*t),rfl⟩
  · rintro ⟨⟨z,t⟩,rfl⟩; refine ⟨(z,t/r),?_⟩
    rw [A.scale_apply,show r*(t/r)=t by field_simp]

/-- The actual prescribed positive cutoff d fits after a single rescaling,
even for a finite union of nonincident compact arms. -/
theorem Site.scale_avoid {K : Set S.carrier} (compact : IsCompact K)
    (clear : Disjoint K (range (AnnularCut.core A.cylinder))) :
    ∃ (r : ℝ) (hr : 0<r),Disjoint K (AnnularCut.removed (A.scale r hr).cylinder A.cutoff.d) := by
  have zero : (univ : Set Circle) ×ˢ ({0}:Set ℝ) ⊆ A.cylinder ⁻¹' Kᶜ := by
    rintro ⟨z,t⟩ ⟨_,ht⟩
    obtain rfl : t=0 := ht
    exact fun hx => disjoint_left.mp clear hx ⟨z,rfl⟩
  obtain ⟨U,V,_,ov,all,center,sub⟩ := generalized_tube_lemma (isCompact_univ (X:=Circle))
    (isCompact_singleton (x:=(0:ℝ))) (compact.isClosed.isOpen_compl.preimage A.cylinder.continuous) zero
  obtain ⟨e,he,ball⟩:=Metric.isOpen_iff.mp ov 0 (center (mem_singleton _))
  let d:=A.cutoff.d
  have hd : 0<d:=A.cutoff.hd
  let r:=e/(d+1)
  have hr : 0<r:=div_pos he (by positivity)
  have gap : r*d<e := by
    have eqn : r*(d+1)=e := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨r,hr,disjoint_left.mpr ?_⟩
  rintro _ hx ⟨⟨z,t⟩,⟨_,ht⟩,rfl⟩
  apply sub (a:=(z,r*t)) ⟨all (mem_univ _),ball ?_⟩ hx
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hr]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hr.le).trans_lt gap

private theorem bank {j : C(Annulus,S.carrier)} {emb : IsOpenEmbedding j} {d : ℝ} {hd : 0≤d}
    {conn : IsPathConnected (AnnularCut.removed j d)ᶜ} (z : Circle) (t : ℝ) :
    (t< -d → j (z,t)∈(AnnularCut.cover j emb d hd conn).E () false) ∧
    (d<t → j (z,t)∈(AnnularCut.cover j emb d hd conn).E () true) :=
  ⟨fun h => ⟨(z,⟨t,h⟩),rfl⟩,fun h => ⟨(z,⟨t,h⟩),rfl⟩⟩

/-- An outside approach, an inside crossing with opposite endpoint signs,
and an outside return are admissible for one rescaled site. The based
connector from the actual cover center to the original basepoint also lies
wholly outside the closed band. -/
theorem Site.fit_paths (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
    (p : S.carrier) (z w : Circle) (t v : ℝ) (neg : t<0) (pos : 0<v)
    (a : Path p (A.cylinder (z,t))) (m : Path (A.cylinder (z,t)) (A.cylinder (w,v)))
    (b : Path (A.cylinder (w,v)) p)
    (ha : ∀ s,a s∉range (AnnularCut.core A.cylinder)) (hm : ∀ s,m s∈range A.cylinder)
    (hb : ∀ s,b s∉range (AnnularCut.core A.cylinder)) :
    ∃ (r : ℝ) (hr : 0<r),
      let B:=A.scale r hr
      let j:=B.cylinder
      ∃ (emb : IsOpenEmbedding j) (wide : IsPathConnected (AnnularCut.removed j A.cutoff.d)ᶜ),
        let P:=AnnularCut.cover j emb A.cutoff.d A.cutoff.hd.le wide
        A.cylinder (z,t)∈P.E () false ∧ A.cylinder (w,v)∈P.E () true ∧
        (∀ s,a s∈P.U) ∧ (∀ s,m s∈P.V ()) ∧ (∀ s,b s∈P.U) ∧
        ∃ q : Path P.basepoint p,∀ s,q s∈P.U := by
  let K:=range a ∪ range b
  have dis : Disjoint K (range (AnnularCut.core A.cylinder)) := disjoint_left.mpr (by
    rintro _ (⟨s,rfl⟩ | ⟨s,rfl⟩) <;> first | exact ha s | exact hb s)
  obtain ⟨r,hr,off⟩:=A.scale_avoid ((isCompact_range a.continuous).union (isCompact_range b.continuous)) dis
  let B:=A.scale r hr
  let j:=B.cylinder
  let d:=A.cutoff.d
  have emb : IsOpenEmbedding j := B.annulus.symm.toOpenPartialHomeomorph.isOpenEmbedding B.full
  have wide:=AnnularCut.thick_connected j emb d A.cutoff.hd.le (by rw [show j=(A.scale r hr).cylinder from rfl,A.scale_core];exact conn)
  let P:=AnnularCut.cover j emb d A.cutoff.hd.le wide
  have arms (y) (hy : y∈K) : y∈P.U := disjoint_left.mp off hy
  have point (z : Circle) (v : ℝ) : j (z,v/r)=A.cylinder (z,v) := by
    rw [show j=(A.scale r hr).cylinder from rfl,A.scale_apply,show r*(v/r)=v by field_simp]
  have notin (z : Circle) (v : ℝ) (hy : A.cylinder (z,v)∈K) : v/r∉Icc (-d) d := fun hn =>
    arms _ hy ⟨(z,v/r),⟨mem_univ _,hn⟩,point z v⟩
  have h0 : A.cylinder (z,t)∈K := Or.inl ⟨1,a.target⟩
  have h1 : A.cylinder (w,v)∈K := Or.inr ⟨0,b.source⟩
  have hp : p∈P.U := arms _ (Or.inl ⟨0,a.source⟩)
  have q:=wide.joinedIn _ P.center.property p hp
  refine ⟨r,hr,emb,wide,?_,?_,fun s => arms _ (Or.inl ⟨s,rfl⟩),?_,fun s => arms _ (Or.inr ⟨s,rfl⟩),q⟩
  · rw [←point z t]; apply (bank z (t/r)).1
    exact lt_of_not_ge (fun low => notin z t h0 ⟨low,(div_neg_of_neg_of_pos neg hr).le.trans A.cutoff.hd.le⟩)
  · rw [←point w v]; apply (bank w (v/r)).2
    exact lt_of_not_ge (fun hi => notin w v h1 ⟨(neg_nonpos.mpr A.cutoff.hd.le).trans (div_pos pos hr).le,hi⟩)
  · intro s; change m s∈range (A.scale r hr).cylinder; rw [A.scale_range]; exact hm s

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Site.scale_avoid
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Site.fit_paths
