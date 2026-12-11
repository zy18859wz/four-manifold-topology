import SurfaceConcordance.SevenIndexRetract
import SurfaceConcordance.AsphericalInputs
noncomputable section
namespace SurfaceConcordance.DiskBundle
open Set Topology
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {B U Z : Type} [TopologicalSpace B] [TopologicalSpace U] [TopologicalSpace Z]

abbrev Pull (p : C(U,B)) (q : C(Z,B)) := { x : U × Z // p x.1 = q x.2 }
def forget (p : C(U,B)) (q : C(Z,B)) : C(Pull p q,Z) :=
  ⟨fun x => x.val.2,continuous_snd.comp continuous_subtype_val⟩

theorem pull_cover (p : C(U,B)) (q : C(Z,B)) (hp : IsCoveringMap p) :
    IsCoveringMap (forget p q) := by
  intro z
  let T := p ⁻¹' {q z}
  obtain ⟨d,A,hz,op,_,e,proj⟩ := hp (q z)
  letI : DiscreteTopology T := d
  let V := q ⁻¹' A
  let W := (forget p q) ⁻¹' V
  let left : W → ↥(p ⁻¹' A) := fun x => ⟨x.val.val.1,show p x.val.val.1 ∈ A by
    rw [x.val.property]; exact x.property⟩
  let base : V → A := fun y => ⟨q y.val,y.property⟩
  let inv : ↥V × T → ↥(p ⁻¹' A) := fun t => e.symm (base t.1,t.2)
  have over (t : ↥V × T) : p (inv t).val = q t.1.val := by
    rw [← proj (inv t)]
    simp [inv,base]
  let f : W → ↥V × T := fun x => (⟨x.val.val.2,x.property⟩,(e (left x)).2)
  let g : ↥V × T → W := fun t => ⟨⟨((inv t).val,t.1.val),over t⟩,t.1.property⟩
  have fg (t) : f (g t) = t := by
    refine Prod.ext rfl ?_
    exact congrArg (fun z : ↥A × T => z.2) (e.apply_symm_apply (base t.1,t.2))
  have gf (x : W) : g (f x) = x := by
    have same : (base (f x).1,(f x).2) = e (left x) :=
      Prod.ext (Subtype.ext (x.val.property.symm.trans (proj (left x)).symm)) rfl
    have a : inv (f x) = left x := (congrArg e.symm same).trans (e.symm_apply_apply _)
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val a) rfl))
  have cf : Continuous f := by unfold f left; fun_prop
  have cg : Continuous g := by unfold g inv base; fun_prop
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I:=T)
  exact ⟨d,V,hz,op.preimage q.continuous,(op.preimage q.continuous).preimage (forget p q).continuous,
    ⟨⟨f,g,gf,fg⟩,cf,cg⟩,fun _ => rfl⟩

end SurfaceConcordance.DiskBundle
