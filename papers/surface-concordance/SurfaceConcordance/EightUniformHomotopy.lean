import SurfaceConcordance.EightUniformHistory

/-! Relative uniqueness of the collapse. The homotopy fixes every
retained original point at once, including all admissible surfaces. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

section
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    {D : Disks 4 Unit X} {T : Disks 4 Unit Y} {ψ : Rim ≃ₜ Rim}

theorem pinch_homotopy (G : Step W D T ψ) {r s : C(W,X)}
    (hr : Pinches G r) (hs : Pinches G s) :
    ∃ F : r.Homotopy s, ∀ t x,F (t,G.base x) = x.val := by
  obtain ⟨a,u,hu⟩ := hr
  obtain ⟨b,v,hv⟩ := hs
  let d : T.remains × I → Disk := fun z =>
    ⟨AffineMap.lineMap (u z.1).val (v z.1).val z.2.val,
      (convex_closedBall _ _).lineMap_mem (u z.1).property (v z.1).property z.2.property⟩
  have cd : Continuous d := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    fun_prop
  let f : C(D.remains,C(I,X)) := (⟨fun z : D.remains × I => z.1.val, by fun_prop⟩ :
    C(D.remains × I,X)).curry
  let g : C(T.remains,C(I,X)) := ((D.e ()).comp ⟨d,cd⟩).curry
  have seam (i : Unit) (z : Rim) : f (D.face (fun _ => ψ) i z) = g (T.face plain () z) := by
    cases i
    let x := D.face (fun _ => ψ) () z
    let y := T.face plain () z
    have eq : G.base x = G.limb () y := G.meet () z
    have l : x.val = D.e () (u y) := (a x).symm.trans ((congrArg r eq).trans (hu y))
    have k : x.val = D.e () (v y) := (b x).symm.trans ((congrArg s eq).trans (hv y))
    have h := D.inj () (l.symm.trans k)
    apply ContinuousMap.ext
    intro t
    change x.val = D.e () (d (y,t))
    refine l.trans (congrArg (D.e ()) (Subtype.ext ?_))
    change (u y).val = AffineMap.lineMap (u y).val (v y).val t.val
    rw [h,AffineMap.lineMap_same]
    rfl
  obtain ⟨H,left,right⟩ := G.lift f (fun _ => g) seam
  let L := H.uncurry.comp ContinuousMap.prodSwap
  have old (t x) : L (t,G.base x) = x.val := congrArg (fun k : C(I,X) => k t) (left x)
  have limb (t y) : L (t,G.limb () y) = D.e () (d (y,t)) :=
    congrArg (fun k : C(I,X) => k t) (right () y)
  refine ⟨⟨L,?_,?_⟩,old⟩
  · intro w
    rcases G.covers w with ⟨x,rfl⟩ | ⟨⟨⟩,y,rfl⟩
    · exact (old 0 x).trans (a x).symm
    · exact (limb 0 y).trans ((congrArg (D.e ()) (show d (y,0) = u y from
        Subtype.ext (AffineMap.lineMap_apply_zero _ _))).trans (hu y).symm)
  · intro w
    rcases G.covers w with ⟨x,rfl⟩ | ⟨⟨⟩,y,rfl⟩
    · exact (old 1 x).trans (b x).symm
    · exact (limb 1 y).trans ((congrArg (D.e ()) (show d (y,1) = v y from
        Subtype.ext (AffineMap.lineMap_apply_one _ _))).trans (hv y).symm)
end

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (Euc 4) Z]
    {k : ℕ} {P : Fin k → Type} [∀ i,TopologicalSpace (P i)]
    {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim}
    {W : Type} [TopologicalSpace W] [ChartedSpace (Euc 4) W]

def Keeps (H : History Z k P B φ W) (z : Z) (w : W) : Prop := by
  induction H with
  | refl => exact w = z
  | @attach k P tp B φ X Y tx ty cx cy mx hx sc con o prev b pos D disk G j agrees smooth ih =>
    exact ∃ x : D.remains, ih x.val ∧ G.base x = w

theorem keeps_admitted (H : History Z k P B φ W)
    {ι : Type} {S : ι → Type} [∀ i,TopologicalSpace (S i)]
    [∀ i,ChartedSpace (Euc 2) (S i)] [∀ i,IsManifold (𝓡 2) ∞ (S i)]
    {a : ∀ i,S i → Z} {g : ∀ i,S i → W} (ha : H.Admits a g) :
    ∀ i x,H.Keeps (a i x) (g i x) := by
  induction H with
  | refl =>
    change g = a at ha
    subst g
    exact fun _ _ => rfl
  | attach o prev b pos D disk G j agrees smooth ih =>
    obtain ⟨s,es,ad,ds,next⟩ := ha
    intro i x
    obtain ⟨h,e⟩ := next i x
    exact ⟨⟨_,h⟩,ih ad i x,e⟩

theorem retracts_homotopic (H : History Z k P B φ W) {c d : C(W,Z)}
    (hc : H.Retracts c) (hd : H.Retracts d) :
    ∃ F : c.Homotopy d, ∀ t z w,H.Keeps z w → F (t,w) = z := by
  induction H with
  | refl =>
    change c = ContinuousMap.id Z at hc
    change d = ContinuousMap.id Z at hd
    subst c d
    exact ⟨.refl _,fun _ _ _ h => h⟩
  | attach o prev b pos D disk G j agrees smooth ih =>
    obtain ⟨q,r,hq,hr,rfl⟩ := hc
    obtain ⟨p,s,hp,hs,rfl⟩ := hd
    obtain ⟨A,a⟩ := ih hq hp
    obtain ⟨F,f⟩ := pinch_homotopy G hr hs
    refine ⟨A.comp F,?_⟩
    rintro t z w ⟨x,h,e⟩
    change A (t,F (t,w)) = z
    rw [← e,f]
    exact a t z _ h

end SurfaceConcordance.Sum.Glue.Six.History
