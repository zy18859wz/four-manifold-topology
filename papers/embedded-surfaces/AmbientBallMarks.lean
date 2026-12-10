import AmbientShellComparison
import EmbeddedSurfaces.Geometry.RimBothFactors

/-! One radial basing simultaneously compares the old section and its
positive normal circle with the compressed section of the inserted surface. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
namespace EmbeddedSurfaces.Geometry.Rim.History.AmbientBallMarks
open AmbientBallInsertion AmbientBallGroup RimIncidence RoofStep DisjointMeridian

private abbrev shrink := OpenPartialHomeomorph.univBall (0:ℂ) 1
private def small : ℝ := (Real.sqrt 2)⁻¹
private theorem small_pos : 0<small := by unfold small; positivity
private theorem compressed (z : Circle) : shrink (z:ℂ) = small • (z:ℂ) := by
  rw [shrink,OpenPartialHomeomorph.univBall,dite_eq_left one_pos]
  change (1:ℝ) • ((Real.sqrt (1+‖(z:ℂ)‖^2))⁻¹ • (z:ℂ)) + 0 = _
  simp [small]; norm_num

private theorem small_lt : small < 1 := by
  have h : 1<Real.sqrt 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
  exact (inv_lt_one₀ (by positivity : 0<Real.sqrt 2)).2 h

variable {S : ClosedOriented 2} {o : Orientation 4 (StandardSphere 4)}
variable (B : Embedded S (Sphere o)) (q : S.carrier) (X : ClosedOriented 4) (x : X.carrier)
local notation "U" => ({B.section q}ᶜ : Set (OpenComplement B.map))
local notation "W" => {w : OpenComplement (insert B q X x).parametrization | w.val∈ball X x}
local notation "C₀" => framed B q X x

private theorem outside (u : S.carrier) (w : ℂ) (hw : w≠0) : B.tube.chart (u,w) ∉ range B.map := by
  rintro ⟨v,h⟩
  rw [←B.tube.zero v] at h
  exact hw (congrArg Prod.snd ((B.tube.chart.isOpenEmbedding B.tube.full).injective h)).symm

private theorem shrink_ne (z : Circle) : shrink (z:ℂ) ≠ 0 := by
  rw [compressed]
  exact smul_ne_zero small_pos.ne' z.coe_ne_zero

/-- The actual smaller copy of the boundary bundle misses the pole, even
over the parameter point q where the original section passed through it. -/
def boundary : C(S.carrier × Circle,U) := by
  let f (a : S.carrier × Circle) : OpenComplement B.map :=
    ⟨B.tube.chart (a.1,shrink (a.2:ℂ)),outside B _ _ (shrink_ne _)⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply B.tube.continuous_chart.comp
    exact continuous_fst.prodMk ((OpenPartialHomeomorph.continuous_univBall (0:ℂ) 1).comp (continuous_subtype_val.comp continuous_snd))
  have miss (a : S.carrier × Circle) : f a ≠ B.section q := by
    intro eqn
    have he := congrArg Subtype.val eqn
    change B.tube.chart (a.1,shrink (a.2:ℂ))=B.tube.chart (q,1) at he
    have he' := congrArg Prod.snd ((B.tube.chart.isOpenEmbedding B.tube.full).injective he)
    change shrink (a.2:ℂ)=1 at he'
    have hn := congrArg norm he'
    rw [compressed,norm_smul,Real.norm_eq_abs,abs_of_pos small_pos] at hn
    simp at hn
    exact small_lt.ne hn
  exact ⟨fun a=>⟨f a,miss a⟩,hf.subtype_mk miss⟩

private def rad (t : unitInterval) : ℝ := small+(1-small)*t.val
private theorem rad_pos (t : unitInterval) : 0<rad t :=
  add_pos_of_pos_of_nonneg small_pos (mul_nonneg (sub_nonneg.mpr small_lt.le) t.property.1)

/-- This homotopy takes place after including the punctured complement in
the full original complement. Its endpoint is allowed to be the deleted pole. -/
def radial : ((into U).comp (boundary B q)).Homotopy B.tube.boundary where
  toFun t := ⟨B.tube.chart (t.2.1,(rad t.1) • (t.2.2:ℂ)),outside B _ _ (smul_ne_zero (rad_pos _).ne' t.2.2.coe_ne_zero)⟩
  continuous_toFun := by apply Continuous.subtype_mk; apply B.tube.continuous_chart.comp; unfold rad; fun_prop
  map_zero_left z := by apply Subtype.ext; change B.tube.chart (_,_) = B.tube.chart (_,shrink (z.2:ℂ)); simp [rad,compressed]
  map_one_left z := by apply Subtype.ext; change B.tube.chart (_,_) = B.tube.chart (_,z.2.val); simp [rad]

private theorem along {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f g : C(Y,Z)}
    (H : f.Homotopy g) (v : Y) (w : Loops Y v) :
    rebase (H.evalAt v) (onLoops g v w)=onLoops f v w := by
  let b : Arrow (f v) (g v) := .mk (H.evalAt v)
  have h : (toPathClass w).map f ▷ b=b ▷ (toPathClass w).map g :=
    (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality (toPathClass w)
  apply toPathClass_injective
  change b ▷ (toPathClass w).map g ▷ b.symm = (toPathClass w).map f
  rw [←Path.Homotopic.Quotient.trans_assoc,←h,Path.Homotopic.Quotient.trans_assoc]
  simp

variable (u : S.carrier)
def ballMark : Exterior B u ≃* Loops W (ballComparison B q X x (boundary B q (u,1))) :=
  (rebase ((radial B q).evalAt (u,1))).trans (ballGroup B q X x (boundary B q (u,1)))

theorem ballMark_on (w : Loops (S.carrier × Circle) (u,1)) :
    ballMark B q X x u (onLoops B.tube.boundary (u,1) w)=
      onLoops ((ballComparison B q X x).toHomotopyEquiv.toFun.comp (boundary B q)) (u,1) w := by
  let z := boundary B q (u,1)
  change ballGroup B q X x z (rebase ((radial B q).evalAt (u,1)) (onLoops B.tube.boundary (u,1) w)) = _
  have ht := along (radial B q) (u,1) w
  have he := congrArg (ballGroup B q X x z) ht
  exact he.trans ((congrArg (ballGroup B q X x z) (onLoops_comp (boundary B q) (into U) (u,1) w)).trans
    ((ballGroup_on B q X x z (onLoops (boundary B q) (u,1) w)).trans (onLoops_comp _ _ _ _).symm))

/-- Composition with the actual ball inclusion. -/
def exteriorMap : Exterior B u →* Exterior C₀ u :=
  (onLoops (into W) _).comp (ballMark B q X x u).toMonoidHom

theorem boundary_word (w : Loops (S.carrier × Circle) (u,1)) :
    exteriorMap B q X x u (onLoops B.tube.boundary (u,1) w)=onLoops (C₀).tube.boundary (u,1) w := by
  change onLoops (into W) _ (ballMark B q X x u _) = _
  rw [ballMark_on]
  let f := (ballComparison B q X x).toHomotopyEquiv.toFun.comp (boundary B q)
  exact (onLoops_comp f (into W) (u,1) w).symm

theorem push (z : Loops S.carrier u) :
    exteriorMap B q X x u (B.push u z) = (C₀).push u z := by
  let s : C(S.carrier,S.carrier × Circle) := (ContinuousMap.id _).prodMk (.const _ 1)
  have h := boundary_word B q X x u (onLoops s u z)
  change exteriorMap B q X x u (onLoops (B.tube.boundary.comp s) u z) =
    onLoops ((C₀).tube.boundary.comp s) u z
  exact (congrArg (exteriorMap B q X x u) (onLoops_comp s B.tube.boundary u z)).trans
    (h.trans (onLoops_comp s (C₀).tube.boundary u z).symm)

theorem meridian : exteriorMap B q X x u (Boundary.meridian B.tube.boundary u) =
    Boundary.meridian (C₀).tube.boundary u := by
  let f := Boundary.fiber u
  let w := (winding (1:Circle)).symm (.ofAdd 1)
  have h := boundary_word B q X x u (onLoops f 1 w)
  change exteriorMap B q X x u (onLoops (B.tube.boundary.comp f) 1 w)=onLoops ((C₀).tube.boundary.comp f) 1 w
  exact (congrArg (exteriorMap B q X x u) (onLoops_comp f B.tube.boundary 1 w)).trans
    (h.trans (onLoops_comp f (C₀).tube.boundary 1 w).symm)

theorem bijective (h : Bijective (onLoops (into W) (ballComparison B q X x (boundary B q (u,1))))) :
    Bijective (exteriorMap B q X x u) := h.comp (ballMark B q X x u).bijective

/-- One isomorphism of the full exterior groups carries the positive
tube meridian and the entire section homomorphism at the chosen basepoint. -/
theorem marked [SimplyConnectedSpace X.carrier] :
    ∃ e : Exterior B u ≃* Exterior (framed B q X x) u,
      e (Boundary.meridian B.tube.boundary u)=Boundary.meridian (framed B q X x).tube.boundary u ∧
      ∀ z, e (B.push u z)=(framed B q X x).push u z := by
  let e := MulEquiv.ofBijective (exteriorMap B q X x u) (bijective B q X x u (AmbientShell.ambient_inclusion B q X x _))
  exact ⟨e,meridian B q X x u,push B q X x u⟩

end EmbeddedSurfaces.Geometry.Rim.History.AmbientBallMarks
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallMarks.radial
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallMarks.ballMark
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallMarks.ballMark_on
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallMarks.boundary_word
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallMarks.push
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallMarks.meridian
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallMarks.bijective
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientBallMarks.marked
