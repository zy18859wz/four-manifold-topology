import ChangeFamilyOrientation
import PositiveChartLocalization

/-! Ordered charts for the actual framed normal disk and the orientation
choice on its surface parameter. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace EmbeddedSurfaces.Geometry.Rim.History.ProductChartTurn
open RimIncidence ChartLocalization
abbrev Plane := Fin 2 → ℝ
abbrev Four := Fin 4 → ℝ

/-- The orientation-reversing transposition of the first two coordinates. -/
def switch (n : ℕ) : (Fin (n+2) → ℝ) ≃ₜ (Fin (n+2) → ℝ) where
  toFun f i := f (Equiv.swap 0 1 i)
  invFun f i := f (Equiv.swap 0 1 i)
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp
  continuous_toFun := continuous_pi (fun _=>continuous_apply _)
  continuous_invFun := continuous_pi (fun _=>continuous_apply _)

def split : Four ≃ₜ Plane × Plane where
  toEquiv := (Fin.appendEquiv 2 2).symm
  continuous_toFun := (continuous_pi (fun _=>continuous_apply _)).prodMk (continuous_pi (fun _=>continuous_apply _))
  continuous_invFun := Fin.continuous_append 2 2

def normal : Plane ≃ₜ ℂ := (Homeomorph.finTwoArrow (X:=ℝ)).trans Complex.equivRealProdCLM.symm.toHomeomorph

@[simp] theorem normal_zero : normal 0=0 := by
  change Complex.equivRealProdCLM.symm (0,0)=0
  exact map_zero Complex.equivRealProdCLM.symm

theorem switch_append (a b : Plane) :
    switch 2 (Fin.append a b) = Fin.append (switch 0 a) b := by
  ext i
  fin_cases i <;> rfl

/-- A Euclidean open chart centered at any given surface point. -/
theorem centered (S : ClosedOriented 2) (p : S.carrier) :
    ∃ u : C(Plane,S.carrier), IsOpenEmbedding u ∧ u 0=p := by
  let c := chartAt (Euclid 2) p
  have hp : c p∈c.target := c.map_source (mem_chart_source _ _)
  obtain ⟨r,hr,within⟩ := Metric.isOpen_iff.mp c.open_target _ hp
  let β := OpenPartialHomeomorph.univBall (c p) r
  let d := β.trans c.symm
  have full : d.source=univ := by
    apply eq_univ_of_forall
    intro z
    have s : z∈β.source := by rw [show β.source=univ from OpenPartialHomeomorph.univBall_source (c p) r]; trivial
    refine ⟨s,within ?_⟩
    change β z∈Metric.ball (c p) r
    simpa only [β,OpenPartialHomeomorph.univBall_target _ hr] using β.map_source s
  let l := (PiLp.homeomorph 2 (fun _ : Fin 2=>ℝ)).symm
  let u : C(Plane,S.carrier) := ⟨fun z=>d (l z),(d.isOpenEmbedding full).continuous.comp l.continuous⟩
  refine ⟨u,(d.isOpenEmbedding full).comp l.isOpenEmbedding,?_⟩
  change c.symm (β 0) = p
  rw [show β 0=c p from OpenPartialHomeomorph.univBall_apply_zero _ _,c.left_inv (mem_chart_source _ _)]

variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X)

def product (u : C(Plane,S.carrier)) : C(Four,X.carrier) :=
  ⟨fun v=>B.tube.chart (u (split v).1,normal (split v).2),(B.tube.chart.isOpenEmbedding B.tube.full).continuous.comp
     ((u.continuous.comp (continuous_fst.comp split.continuous)).prodMk
      (normal.continuous.comp (continuous_snd.comp split.continuous)))⟩

theorem product_embedding (u : C(Plane,S.carrier)) (hu : IsOpenEmbedding u) :
    IsOpenEmbedding (product B u) :=
  (B.tube.chart.isOpenEmbedding B.tube.full).comp ((hu.prodMap normal.isOpenEmbedding).comp split.isOpenEmbedding)

theorem product_append (u : C(Plane,S.carrier)) (a b : Plane) :
    product B u (Fin.append a b) = B.tube.chart (u a,normal b) := by
  change B.tube.chart (u ((Fin.appendEquiv 2 2).symm ((Fin.appendEquiv 2 2) (a,b))).1,
    normal ((Fin.appendEquiv 2 2).symm ((Fin.appendEquiv 2 2) (a,b))).2)=_
  rw [Equiv.symm_apply_apply]

theorem product_switched (u : C(Plane,S.carrier)) :
    product B (u.comp (switch 0 : C(Plane,Plane))) = (product B u).comp (switch 2 : C(Four,Four)) := by
  ext z
  obtain ⟨⟨a,b⟩,rfl⟩ := (Fin.appendEquiv 2 2).surjective z
  change product B _ (Fin.append a b) = product B u (switch 2 (Fin.append a b))
  rw [switch_append,product_append,product_append]
  rfl

theorem positive_turn (q : S.carrier) (u : C(Plane,S.carrier)) (atZero : u 0=q)
    (o : Orientation 2 S.carrier) (oX : Orientation 4 X.carrier)
    (su : PositiveChart o u) (av : PositiveChart oX (product B u)) :
    let f := B.tube.boundary.comp (Boundary.fiber q)
    IsPositiveMeridian B.map o oX (Cutoff.turn.map f.continuous).toContinuousMap := by
  intro f
  refine ⟨u,product B u,su,av,?_,?_,?_⟩
  · intro a
    rw [product_append]
    simpa only [normal_zero] using B.tube.zero (u a)
  · intro a b
    rw [product_append]
    constructor
    · rintro ⟨s,e⟩
      rw [← B.tube.zero s] at e
      have h := congrArg Prod.snd ((B.tube.chart.isOpenEmbedding B.tube.full).injective e)
      apply normal.injective
      rw [normal_zero]; exact h.symm
    · rintro rfl
      exact ⟨u a,by rw [normal_zero,B.tube.zero]⟩
  · intro t
    rw [product_append,atZero]
    change B.tube.chart (q,((Circle.exp _ : Circle):ℂ))=B.tube.chart (q,_)
    congr 2
    rw [Circle.coe_exp]
    apply Complex.ext
    · exact Complex.exp_ofReal_mul_I_re _
    · exact Complex.exp_ofReal_mul_I_im _

/-- The ordered simplex generates local integral homology in each full Euclidean chart. -/
def ChartBasis (k : ℕ) (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ (v : C(Fin (k+1)→ℝ,Y)) (hv : IsOpenEmbedding v),
    Bijective (LinearMap.toSpanSingleton ℤ _ (orderedClass v hv.injective))

/-- Top-degree localization at every point of a closed oriented manifold is
an isomorphism. -/
def GlobalLocal (d : ℕ) (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ p : Y, Bijective ((ChartLocalization.puncture p).singularHomologyπ R d)

def SwitchReverses (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ (v : C(Four,Y)) (hv : IsOpenEmbedding v),
    orderedClass (v.comp (switch 2 : C(Four,Four))) (hv.comp (switch 2).isOpenEmbedding).injective =
      -orderedClass v hv.injective

private def coordinates {k : ℕ} {Y : Type} [TopologicalSpace Y]
    (H : ChartBasis k Y) (G : GlobalLocal (k+1) Y)
    (u : C(Fin (k+1)→ℝ,Y)) (hu : IsOpenEmbedding u) : Orientation (k+1) Y :=
  (LinearEquiv.ofBijective _ (H u hu)).trans
    (LinearEquiv.ofBijective ((ChartLocalization.puncture (u 0)).singularHomologyπ R _).hom (G (u 0))).symm

private theorem coords_positive {k : ℕ} {Y : Type} [TopologicalSpace Y]
    (H : ChartBasis k Y) (G : GlobalLocal (k+1) Y)
    (u : C(Fin (k+1)→ℝ,Y)) (hu : IsOpenEmbedding u) : PositiveChart (coordinates H G u hu) u := by
  apply (positive_iff_local _ _ hu).mpr
  let e := LinearEquiv.ofBijective ((ChartLocalization.puncture (u 0)).singularHomologyπ R _).hom (G (u 0))
  change orderedClass u hu.injective = e (e.symm (LinearMap.toSpanSingleton ℤ _ _ 1))
  rw [e.apply_symm_apply,LinearMap.toSpanSingleton_apply_one]

private theorem sign (e : ℤ ≃ₗ[ℤ] ℤ) : e 1=1 ∨ e 1= -1 := by
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v:=e.symm 1)
  calc
    e 1 * e.symm 1 = e.symm ((e 1) • (1:ℤ)) := by rw [map_smul]; rfl
    _ = 1 := by simp

private theorem select (oX : Orientation 4 X.carrier) (v : C(Four,X.carrier))
    (hv : IsOpenEmbedding v) (H : ChartBasis 3 X.carrier) (G : GlobalLocal 4 X.carrier)
    (reverse : SwitchReverses X.carrier) :
    PositiveChart oX v ∨ PositiveChart oX (v.comp (switch 2 : C(Four,Four))) := by
  let base := coordinates H G v hv
  let e := oX.trans base.symm
  have good := (positive_iff_local base v hv).mp (coords_positive H G v hv)
  rcases sign e with pos|neg
  · left
    apply (positive_iff_local _ _ hv).mpr
    have eqn := congrArg base pos
    change base (base.symm (oX 1)) = base 1 at eqn
    rw [base.apply_symm_apply] at eqn
    rw [eqn]; exact good
  · right
    apply (positive_iff_local oX (v.comp (switch 2 : C(Four,Four))) (hv.comp (switch 2).isOpenEmbedding)).mpr
    have eqn := congrArg base neg
    change base (base.symm (oX 1)) = base (-1) at eqn
    rw [base.apply_symm_apply,map_neg] at eqn
    apply (reverse v hv).trans
    rw [eqn,map_neg,good]; rfl

/-- Choose the orientation of the surface while keeping the prescribed
ambient orientation and keeping the actual tube and positive normal turn. -/
theorem turn (q : S.carrier) (oX : Orientation 4 X.carrier)
    (su : ChartBasis 1 S.carrier) (sl : GlobalLocal 2 S.carrier)
    (xu : ChartBasis 3 X.carrier) (xl : GlobalLocal 4 X.carrier) (reverse : SwitchReverses X.carrier) :
    ∃ o : Orientation 2 S.carrier, ChartTurn (B.reorient o oX) q := by
  obtain ⟨u,hu,uq⟩ := centered S q
  have go (w : C(Plane,S.carrier)) (hw : IsOpenEmbedding w) (wq : w 0=q)
      (pos : PositiveChart oX (product B w)) :
      ∃ o : Orientation 2 S.carrier, ChartTurn (B.reorient o oX) q := by
    let o := coordinates su sl w hw
    let f := B.tube.boundary.comp (Boundary.fiber q)
    let m := Cutoff.turn.map f.continuous
    refine ⟨o,f 1,Path.refl _,m,positive_turn B q w wq o oX (coords_positive su sl w hw) pos,?_⟩
    have eqn : Boundary.meridian B.tube.boundary q = toLoop (.mk m) := by
      unfold Boundary.meridian meridian
      rw [←Cutoff.winding_turn,MulEquiv.symm_apply_apply]
      rfl
    change IsConj (SurfaceGroupCover.rebase (Path.refl (f 1)) (toLoop (.mk m))) (Boundary.meridian B.tube.boundary q)
    rw [eqn]
    suffices hh : SurfaceGroupCover.rebase (Path.refl (f 1)) (toLoop (.mk m)) = toLoop (.mk m) by
      rw [hh]
    apply toPathClass_injective
    simp [SurfaceGroupCover.rebase,DisjointMeridian.atStart]
  rcases select oX (product B u) (product_embedding B u hu) xu xl reverse with p|p
  · exact go u hu uq p
  · rw [← product_switched] at p
    exact go (u.comp (switch 0 : C(Plane,Plane))) (hu.comp (switch 0).isOpenEmbedding) uq p

end EmbeddedSurfaces.Geometry.Rim.History.ProductChartTurn
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ProductChartTurn.positive_turn
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ProductChartTurn.turn
