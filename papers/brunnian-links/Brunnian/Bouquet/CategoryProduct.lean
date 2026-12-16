module

public import Brunnian.Bouquet.CategorySphere

/-!
# Categorical neighbourhoods on finite bouquets

Contract each coordinate inside its sphere. The marked point remains
fixed throughout, so no new coordinate can become active. The cover
only needs to handle the unique potentially nonconstant coordinate.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Appendix Set Function Topology unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X}
  {n m : ℕ} {ι : Type}

theorem Shrink.coord (h : Shrink x) (f : Y → X) (hf : Continuous f) {A : Set Y}
    (ha : MapsTo f A h.domain) :
    ContinuousOn (fun z : I × Y => h.move (z.1,f z.2)) (Prod.snd ⁻¹' A) :=
  h.continuous.comp' (continuous_fst.prodMk (hf.comp continuous_snd)).continuousOn
    (fun _ hz => ha hz)

theorem Shrink.open_coords [Finite ι] (h : Shrink x) (f : Y → ι → X)
    (hf : ∀ i, Continuous fun y => f y i) : IsOpen {y | ∀ i, f y i ∈ h.domain} := by
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => h.isOpen.preimage (hf i)

theorem Shrink.ne_base (h : Shrink x) {t : I} {y : X} (hy : h.move (t,y) ≠ x) :
    y ≠ x := fun e => hy (e.symm ▸ h.fixed t)

def Shrink.cluster (h : Shrink (pole (n+1))) (m : ℕ) : Shrink (clusterBase n m) where
  domain := {z | ∀ i, z.val i ∈ h.domain}
  isOpen := h.open_coords (fun z : Cluster n m => z.val)
    (fun i => (continuous_apply i).comp continuous_subtype_val)
  base := fun _ => h.base
  move z := ⟨fun i => h.move (z.1,z.2.val i),
    fun i j hi hj => z.2.property i j (h.ne_base hi) (h.ne_base hj)⟩
  continuous := by
    refine IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr ?_
    simp only [Function.comp_def]
    apply continuousOn_pi.mpr
    intro i
    exact h.coord (fun z : Cluster n m => z.val i)
      ((continuous_apply i).comp continuous_subtype_val) (fun _ hz => hz i)
  start z hz := Subtype.ext (funext fun i => h.start _ (hz i))
  finish z hz := Subtype.ext (funext fun i => h.finish _ (hz i))
  fixed t := Subtype.ext (funext fun _ => h.fixed t)

theorem cluster_patches (n m : ℕ) : TwoPatches (clusterBase n m) := by
  obtain ⟨a,b,h⟩ := pole_patches n
  refine ⟨a.cluster m,b.cluster m,fun z => ?_⟩
  by_cases ha : ∀ i, z.val i ∈ a.domain
  · exact Or.inl ha
  obtain ⟨i,hi⟩ := not_forall.mp ha
  have hne : z.val i ≠ pole (n+1) := fun e => hi (e.symm ▸ a.base)
  right
  intro j
  by_cases hj : z.val j = pole (n+1)
  · exact hj.symm ▸ b.base
  have e := z.property i j hne hj
  subst j
  exact (h (z.val i)).resolve_left hi

def Shrink.wedge (a : Shrink x) (b : Shrink (1 : Circle)) (ι : Type) [Finite ι] :
    Shrink (Wedge.base x ι x) where
  domain := {z | z.val.1 ∈ a.domain ∧ ∀ i, z.val.2 i ∈ b.domain}
  isOpen := (a.isOpen.preimage (show Continuous (fun z : Wedge x ι => z.val.1) by fun_prop)).inter
    (b.open_coords (fun z : Wedge x ι => z.val.2) (fun _ => by fun_prop))
  base := ⟨a.base,fun _ => b.base⟩
  move z := ⟨(a.move (z.1,z.2.val.1),fun i => b.move (z.1,z.2.val.2 i)),by
    rcases z.2.property with h|⟨e,i,r⟩
    · exact Or.inl (funext fun j => by simp [h,b.fixed])
    · exact Or.inr ⟨by simp [e,a.fixed],i,fun j hj => by simp [r j hj,b.fixed]⟩⟩
  continuous := by
    refine IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr ?_
    simp only [Function.comp_def]
    apply ContinuousOn.prodMk
    · exact a.coord (fun z : Wedge x ι => z.val.1) (by fun_prop) (fun _ hz => hz.1)
    · apply continuousOn_pi.mpr
      intro i
      exact b.coord (fun z : Wedge x ι => z.val.2 i) (by fun_prop) (fun _ hz => hz.2 i)
  start z hz := Subtype.ext (Prod.ext (a.start _ hz.1) (funext fun i => b.start _ (hz.2 i)))
  finish z hz := Subtype.ext (Prod.ext (a.finish _ hz.1) (funext fun i => b.finish _ (hz.2 i)))
  fixed t := Subtype.ext (Prod.ext (a.fixed t) (funext fun _ => b.fixed t))

theorem TwoPatches.wedge [Finite ι] (h : TwoPatches x) : TwoPatches (Wedge.base x ι x) := by
  obtain ⟨a,b,hab⟩ := h
  obtain ⟨c,d,hcd⟩ := circle_patches
  refine ⟨a.wedge c ι,b.wedge d ι,fun z => ?_⟩
  rcases z.property with e|⟨e,i,r⟩
  · have h : ∀ u : Shrink (1 : Circle), ∀ j, z.val.2 j ∈ u.domain :=
      fun u j => by simpa only [e] using u.base
    exact (hab z.val.1).imp (fun ha => ⟨ha,h c⟩) (fun hb => ⟨hb,h d⟩)
  · have h : ∀ u : Shrink (1 : Circle), z.val.2 i ∈ u.domain → ∀ j, z.val.2 j ∈ u.domain := by
      intro u hi j
      by_cases hj : j = i
      · exact hj.symm ▸ hi
      simpa only [r j hj] using u.base
    exact (hcd (z.val.2 i)).imp (fun hc => ⟨e.symm ▸ a.base,h c hc⟩)
      (fun hd => ⟨e.symm ▸ b.base,h d hd⟩)

end Brunnian.Bouquet
