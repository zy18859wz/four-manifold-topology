import SurfaceConcordance.OrientedPairing
import SurfaceConcordance.OrientedChange
import SurfaceConcordance.FamilyParityInput
/-! Singular (co)homology in degree one over F₂. Use all singular edges
and all singular triangles. Testing the boundary against every vertex
function is equivalent to the boundary being zero, by the delta functions. -/
noncomputable section
namespace SurfaceConcordance.SingularTwo
open SignLine FamilyParity Set
open scoped Classical
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {B : Type*} [TopologicalSpace B]

abbrev Edge (B : Type*) [TopologicalSpace B] := C(I,B)

def value : (Edge B → ZMod 2) →+ (OneChains B →+ ZMod 2) where
  toFun w := evaluate (fun a => w a.toContinuousMap)
  map_zero' := by
    ext a z
    simp [evaluate]
  map_add' w r := by
    ext a z
    simp [evaluate,mul_add]

theorem value_generator (w : Edge B → ZMod 2) (e : Edge B) :
    value w (generator e) = w e :=
  evaluate_path (fun a => w a.toContinuousMap) (⟨e,rfl,rfl⟩ : Path (e 0) (e 1))

def delta : (B → ZMod 2) →+ (Edge B → ZMod 2) where
  toFun u a := u (a 0) + u (a 1)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp only [Pi.add_apply]; abel

def closed (B : Type*) [TopologicalSpace B] : AddSubgroup (Edge B → ZMod 2) :=
  ⨅ σ : C(Triangle,B), (AddMonoidHom.eval (triangleBoundary σ) |>.comp value).ker

theorem mem_closed (w : Edge B → ZMod 2) :
    w ∈ closed B ↔ ∀ σ : C(Triangle,B), value w (triangleBoundary σ) = 0 := by
  simp only [closed,AddSubgroup.mem_iInf,AddMonoidHom.mem_ker,AddMonoidHom.comp_apply]
  rfl

theorem delta_closed (u : B → ZMod 2) : delta u ∈ closed B := by
  rw [mem_closed]
  intro σ
  rw [triangleBoundary,map_add,map_add,value_generator,value_generator,value_generator]
  let f := σ.comp triangleMap
  change (u (f (0,0)) + u (f (1,0))) + (u (f (1,0)) + u (f (1,1))) +
    (u (f (0,0)) + u (f (1,1))) = 0
  rw [add_assoc (u (f (0,0))),← add_assoc (u (f (1,0))),ZModModule.add_self,
    zero_add,ZModModule.add_self]

def coboundary (B : Type*) [TopologicalSpace B] := delta.codRestrict (closed B) delta_closed
abbrev Cohomology (B : Type*) [TopologicalSpace B] := ↥(closed B) ⧸ (coboundary B).range

def cycles (B : Type*) [TopologicalSpace B] : AddSubgroup (OneChains B) :=
  ⨅ u : B → ZMod 2,(value (delta u)).ker

theorem mem_cycles (c : OneChains B) :
    c ∈ cycles B ↔ ∀ u : B → ZMod 2,value (delta u) c = 0 := by
  simp only [cycles,AddSubgroup.mem_iInf,AddMonoidHom.mem_ker]

def face (σ : C(Triangle,B)) : cycles B :=
  ⟨triangleBoundary σ,(mem_cycles _).mpr fun u => (mem_closed _).mp (delta_closed u) σ⟩

def boundaries (B : Type*) [TopologicalSpace B] :=
  AddSubgroup.closure (range (face (B:=B)))

abbrev Homology (B : Type*) [TopologicalSpace B] := ↥(cycles B) ⧸ boundaries B

def descend (w : closed B) : Homology B →+ ZMod 2 :=
  QuotientAddGroup.lift (boundaries B) ((value w.val).comp (cycles B).subtype) (by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨σ,rfl⟩
    exact (mem_closed _).mp w.property σ)

def pairing (c : Homology B) : Cohomology B →+ ZMod 2 := by
  let f : closed B →+ ZMod 2 :=
    { toFun := fun w => descend w c
      map_zero' := by
        obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries B) c
        change value (0 : Edge B → ZMod 2) x.val = 0
        rw [map_zero]; rfl
      map_add' := by
        intro a b
        obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries B) c
        change value (a.val + b.val) x.val = value a.val x.val + value b.val x.val
        rw [map_add]; rfl }
  refine QuotientAddGroup.lift (coboundary B).range f ?_
  rintro _ ⟨u,rfl⟩
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries B) c
  exact (mem_cycles _).mp x.property u

theorem pairing_mk (c : cycles B) (w : closed B) :
    pairing (QuotientAddGroup.mk c) (QuotientAddGroup.mk w) = value w.val c.val := rfl

end SurfaceConcordance.SingularTwo
