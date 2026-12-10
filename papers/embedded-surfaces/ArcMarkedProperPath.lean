import ArcMarkedCrossingPath

/-! For an actual embedded circle in radial position, its complementary
subarc is itself an embedded spanning arc in the compact cut. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open RimIncidence Labels
variable {S : ClosedOriented 2} (A : Site S) (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
local notation "P" => A.nativeCover conn
def axis : C(ℝ,S.carrier):=A.cylinder.comp ((ContinuousMap.const ℝ (1:Circle)).prodMk (ContinuousMap.id _))
private def run (v : ℝ) : Path (0:ℝ) v where
  toFun t:=t.val*v
  continuous_toFun:=by fun_prop
  source':=by simp
  target':=by simp

private theorem radial_formula :
    radial A conn=(.mk ((run (-A.cutoff.d-1)).symm.trans (run (A.cutoff.d+1))):Arrow _ _).map (axis A) := by
  rw [Path.Homotopic.Quotient.mk_trans,map_trans,Path.Homotopic.Quotient.mk_symm,map_rev];rfl

/-- Any return entirely on the radial line gives the same relative path
class, regardless of speed or backtracking on that line. -/
theorem radial_return (p : Path (bank A true).val (bank A false).val) (h : ∀t,p t∈range (axis A)) :
    (.mk p : Arrow _ _)=(radial A conn).symm := by
  let E :=A.cylinder_open.isEmbedding.comp (isEmbedding_prodMkRight (1:Circle))
  let e : ℝ ≃ₜ range (axis A):=E.toHomeomorph
  let q:=(restrictPath p (range (axis A)) h).map e.symm.continuous
  have hp : e (A.cutoff.d+1)=⟨(bank A true).val,p.source ▸ h 0⟩:=Subtype.ext rfl
  have hm : e (-A.cutoff.d-1)=⟨(bank A false).val,p.target ▸ h 1⟩:=Subtype.ext rfl
  let a : Path (A.cutoff.d+1) (-A.cutoff.d-1) := q.cast ((e.eq_symm_apply).mpr hp) ((e.eq_symm_apply).mpr hm)
  have got : a.map (axis A).continuous=p := by
    apply Path.ext;funext t
    exact congrArg Subtype.val (e.apply_symm_apply ⟨p t,h t⟩)
  have same : (.mk a : Arrow _ _)=(.mk ((run (-A.cutoff.d-1)).symm.trans (run (A.cutoff.d+1))) : Arrow _ _).symm :=
    Subsingleton.elim .. 
  rw [←got,radial_formula]
  exact congrArg (fun k : Arrow (A.cutoff.d+1) (-A.cutoff.d-1)=>k.map (axis A)) same

private theorem initial_injective {Y : Type} [TopologicalSpace Y] (f : C(Circle,Y)) (hf : Injective f)
    (u : I) (lo : 0<(u:ℝ)) (hi : (u:ℝ)<1) : Injective ((Cutoff.turn.map f.continuous).subpath 0 u) := by
  intro t s e
  let a (k:I):=Set.Icc.convexComb (0:I) u k
  have bound (k:I) : (a k:ℝ)=k.val*u.val := by change (1-k.val)*0+k.val*u.val=_; ring
  have bh (k:I) : 2*Real.pi*(a k:ℝ)∈Ico (0:ℝ) (2*Real.pi) := by
    rw [bound]
    refine ⟨mul_nonneg (by positivity) (mul_nonneg k.property.1 lo.le),?_⟩
    have h':= (mul_le_of_le_one_left lo.le k.property.2).trans_lt hi
    nlinarith [Real.pi_pos,mul_pos Real.pi_pos (sub_pos.mpr h')]
  have he : Circle.exp (2*Real.pi*(a t:ℝ))=Circle.exp (2*Real.pi*(a s:ℝ)):=hf e
  have ht:=Circle.exp_injOn_Ico (show 2*Real.pi-0≤2*Real.pi from by simp) (bh t) (bh s) he
  rw [bound,bound] at ht
  apply Subtype.ext
  exact mul_right_cancel₀ lo.ne' (mul_left_cancel₀ (by positivity : 2*Real.pi≠0) ht)

variable (f : C(Circle,S.carrier)) (embedded : IsEmbedding f) (u : I) (lo : 0<(u:ℝ)) (hi : (u:ℝ)<1)
local notation "γ" => Cutoff.turn.map f.continuous
include embedded lo hi in
/-- The input is the position of one specified embedded representative: its
first interval runs in the compact cut, with interior off the closed band,
and the rest returns along angle one. The output keeps that actual first
interval, gives its embedding and interior placement, and computes the
signed based turn up to its original endpoint identification. -/
theorem proper_spanning
    (neg : (bank A false).val=f 1) (pos : (bank A true).val=(γ) u)
    (outside : ∀ t,((γ).subpath 0 u) t∈compactCut A)
    (strict : ∀ t : I,0<(t:ℝ) → (t:ℝ)<1 → ((γ).subpath 0 u) t∉AnnularCut.removed A.cylinder (A.cutoff.d+1))
    (returning : ∀ t,((γ).subpath u 1) t∈range (axis A)) :
    ∃ s : Path (bank A false) (bank A true),IsEmbedding s ∧
      (∀ t,(s t).val=((γ).subpath 0 u) t) ∧
      (∀ t : I,0<(t:ℝ) → (t:ℝ)<1 → (s t).val∉AnnularCut.removed A.cylinder (A.cutoff.d+1)) ∧
      freeClass (.mk (γ))=freeClass (toPathClass (circuit A conn (openSpan A conn s))⁻¹) := by
  let a:=(γ).subpath 0 u
  let b:=(γ).subpath u 1
  let e₀:=neg.trans (γ).source.symm
  let e₁:=neg.trans (γ).target.symm
  let s : Path (bank A false) (bank A true) := (restrictPath a (compactCut A) outside).cast (Subtype.ext e₀) (Subtype.ext pos)
  let m : Path (bank A true).val (bank A false).val := b.cast pos e₁
  have sm (t:I) : (s t).val = a t:=rfl
  have sinj : Injective s:=fun _ _ e=>initial_injective f embedded.injective u lo hi (congrArg Subtype.val e)
  refine ⟨s,(s.continuous.isClosedEmbedding sinj).isEmbedding,sm,strict,?_⟩
  have mid:=radial_return A conn m returning
  let l : Path (bank A false).val (bank A true).val:=a.cast e₀ pos
  have h : (l.trans m).Homotopic ((γ).cast neg neg) := by
    have d:=(Path.Homotopic.subpath_trans_subpath (γ) 0 u 1).pathCast e₀ e₁
    rw [Path.subpath_zero_one] at d
    exact d
  have castFree {Y : Type} [TopologicalSpace Y] {x y : Y} (p : Path y y) (e : x=y) : freeClass (.mk (p.cast e e))=freeClass (.mk p) := by subst x; rfl
  have old : freeClass (.mk ((γ).cast neg neg))=freeClass (.mk (γ)) :=castFree (γ) neg
  rw [←old,←Path.Homotopic.Quotient.eq.mpr h,Path.Homotopic.Quotient.mk_trans,mid]
  change freeClass (.mk l ▷ (radial A conn).symm)=
    freeClass ((radial A conn ▷ ((.mk (openSpan A conn s) : Arrow _ _).map (into (P).U)).symm).symm)
  rw [rev_trans,rev_rev]
  rfl

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.radial_return
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.proper_spanning
