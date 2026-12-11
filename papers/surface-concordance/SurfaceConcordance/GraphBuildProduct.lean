import SurfaceConcordance.GraphBuildCover
import SurfaceConcordance.GraphBuildSeparate
import Mathlib.Tactic.FinCases

/-! The connected double cover, its product with the additional circle,
and the monodromy along the based cores. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def degree_two {X Y : Type*} (p : X → Y) (d : X → X) (onto : Function.Surjective p)
    (free : ∀ x, d x ≠ x) (eq : ∀ x y, p x = p y ↔ y = x ∨ y = d x)
    (y : Y) : ↥(p ⁻¹' {y}) ≃ Fin 2 := by
  classical
  let x := (onto y).choose
  have hx : p x = y := (onto y).choose_spec
  have hd : p (d x) = y := ((eq x _).2 (.inr rfl)).symm.trans hx
  let f : Fin 2 → ↥(p ⁻¹' {y}) := fun i =>
    if i = 0 then ⟨x,hx⟩ else ⟨d x,hd⟩
  have h : f 1 ≠ f 0 := fun e => free x (congrArg Subtype.val e)
  refine (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · intro i j
    fin_cases i <;> fin_cases j
    · exact fun _ => rfl
    · exact fun e => (h e.symm).elim
    · exact fun e => (h e).elim
    · exact fun _ => rfl
  · intro z
    rcases (eq x z.val).mp (hx.trans (Eq.symm z.property)) with e|e
    · exact ⟨0,Subtype.ext e.symm⟩
    · exact ⟨1,Subtype.ext e.symm⟩

def sheets := degree_two projection invol projection_onto invol_free fibers

def originUp : projection ⁻¹' {baseN} :=
  ⟨sectionQ baseQ,basepoint⟩

def unwind : C(Klein.U,Untwisted) :=
  ⟨fun z => ((z.1.1,(z.1.2:Cycle)),((z.2/2:ℝ):Cycle)),by fun_prop⟩

theorem unwind_zero : liftV (unwind Klein.origin) = originUp.1 := by
  change liftV ((0,((0:ℝ):Cycle)),((0/2:ℝ):Cycle)) = sectionQ (topAnn (Concat.mid,0))
  rw [zero_div,AddCircle.coe_zero]
  rw [← annulus_boundary 0]
  change liftV ((0,0),0) = liftV ((0,(((0:ℤ):ℝ)*0:ℝ)),0)
  simp

theorem unwind_step (n : ℤ) :
    liftV (unwind (Klein.step n • Klein.origin)) = invol originUp.1 := by
  apply Subtype.ext
  apply Prod.ext
  · change includeV (Klein.piV (Klein.step n • Klein.origin)) = includeQ baseQ
    rw [Klein.deck_invariant]
    exact basepoint.symm
  · rw [← unwind_zero]
    change unwind (Klein.act (Klein.step n) Klein.origin) = Klein.joint.turn (unwind Klein.origin)
    simp [unwind,Klein.Flip.turn,Klein.joint,Klein.mirror,Klein.reflect,
      Klein.act,Klein.step,Klein.origin,Klein.int_zero,Band.half]

theorem core_swaps (n : ℤ) :
    (cover.monodromy (coreN n).asHom originUp).val = invol originUp.val := by
  let l := (liftV.comp unwind).comp (Klein.coreLift n).toContinuousMap
  let γ := (Klein.projected (g:=Klein.step n) (Klein.coreLift n)).map includeV.continuous
  have start : l 0 = originUp.val := by
    change liftV (unwind (Klein.coreLift n 0)) = _
    rw [(Klein.coreLift n).source,unwind_zero]
  refine (cover.monodromy_eq_apply_one (Γ:=l) (γ:=γ) (e:=originUp) rfl start).trans ?_
  change liftV (unwind (Klein.coreLift n 1)) = _
  rw [(Klein.coreLift n).target,unwind_step]

def productProjection : C(LiftN × Cycle,N × Cycle) :=
  ⟨fun z => (projection z.1,z.2),(projection.continuous.comp continuous_fst).prodMk continuous_snd⟩
def productInvol : C(LiftN × Cycle,LiftN × Cycle) :=
  ⟨fun z => (invol z.1,z.2),(invol.continuous.comp continuous_fst).prodMk continuous_snd⟩

theorem product_onto : Function.Surjective productProjection := by
  rintro ⟨x,u⟩
  obtain ⟨z,rfl⟩ := projection_onto x
  exact ⟨(z,u),rfl⟩

theorem product_free (z) : productInvol z ≠ z :=
  fun e => invol_free _ (congrArg Prod.fst e)

theorem product_fibers (z w) :
    productProjection z = productProjection w ↔ w = z ∨ w = productInvol z := by
  constructor
  · intro h
    have e : z.2 = w.2 := congrArg (fun p : N × Cycle => p.2) h
    rcases (fibers z.1 w.1).mp (congrArg (fun p : N × Cycle => p.1) h) with a|a
    · exact .inl (Prod.ext a e.symm)
    · exact .inr (Prod.ext a e.symm)
  · rintro (rfl|rfl) <;> rfl

theorem product_cover : IsCoveringMap productProjection :=
  Band.covering_of_involution productInvol (fun z => Prod.ext (invol_sq z.1) rfl)
    product_free productInvol.continuous productProjection
    (.of_surjective_continuous product_onto productProjection.continuous) product_fibers

def product_sheets := degree_two productProjection productInvol product_onto product_free product_fibers

theorem product_connected : PathConnectedSpace (LiftN × Cycle) := inferInstance

theorem lift_shift (f : C(N,ℝ)) (s : ℝ) (x : LiftN × Cycle) :
    productProjection (shift (f.comp projection) s x) =
      shift f s (productProjection x) := rfl

def shiftedAnnulus (f : C(N,ℝ)) (n : ℕ) (j : ℤ) : C(Klein.Ann,LiftN × Cycle) :=
  ⟨fun z => shift (f.comp projection) 1 (annulusAbove j z,angle (height n)),
    (shift (f.comp projection) 1).continuous.comp
      ((annulusAbove j).continuous.prodMk continuous_const)⟩

theorem shifted_closed (f : C(N,ℝ)) (n : ℕ) (j : ℤ) :
    IsClosedEmbedding (shiftedAnnulus f n j) :=
  (shiftedAnnulus f n j).continuous.isClosedEmbedding fun _ _ e =>
    (annulus_closed j).injective (congrArg Prod.fst ((shift (f.comp projection) 1).injective e))

theorem shifted_preimage (f : C(N,ℝ)) (n : ℕ) (j : ℤ) :
    productProjection ⁻¹' placed f n (range (includedBand j)) = range (shiftedAnnulus f n j) := by
  ext z
  obtain ⟨⟨x,u⟩,rfl⟩ := (shift (f.comp projection) 1).surjective z
  rw [mem_preimage,lift_shift,placed,← mem_preimage,preimage_image_eq _ (shift f 1).injective]
  change (projection x ∈ range (includedBand j) ∧ u ∈ {angle (height n)}) ↔ _
  constructor
  · rintro ⟨h,hu⟩
    rw [mem_singleton_iff] at hu
    subst u
    have e : x ∈ range (annulusAbove j) := (band_preimage j) ▸
      (show x ∈ projection ⁻¹' range (includedBand j) from h)
    obtain ⟨t,rfl⟩ := e
    exact ⟨t,rfl⟩
  · rintro ⟨t,h⟩
    have e : (annulusAbove j t,angle (height n)) = (x,u) :=
      (shift (f.comp projection) 1).injective h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨⟨Klein.reflect.q t,rfl⟩,rfl⟩
end SurfaceConcordance.GraphBuild

