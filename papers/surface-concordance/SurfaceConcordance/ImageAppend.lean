import SurfaceConcordance.DualMinimum

/-! Component and height control for the append operation. The label lemma is
pointwise, with the spatial lift from an arbitrary fixed initial sheet. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology CircleCount Geometric SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Geometric
open Concat SpatialCount
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
  {f g k : C(S,X)} (A : Track f g) (B : Track g k)

theorem append_label [PathConnectedSpace E] (p : C(E,X)) (w : E)
    (hp : IsCoveringMap (p : E → X)) (F : C(S,E)) (hf : (p : E → X) ∘ F = f)
    (z : OrderedDouble A.map) :
    mapLabel p w (concat A B).map ((concat A B).liftFrom p hp F hf)
        ((concat A B).liftFrom_projects p hp F hf) (pairLow A B z) =
      mapLabel p w A.map (A.liftFrom p hp F hf) (A.liftFrom_projects p hp F hf) z := by
  let G := A.terminalLift p hp F hf
  let hg := A.terminalLift_projects p hp F hf
  have L (x : S × I) :
      (concat A B).liftFrom p hp F hf (timeMap low x) = A.liftFrom p hp F hf x := by
    rw [Track.liftFrom_concat p hp hf hg A B rfl,paste_low]
  unfold mapLabel
  change fiberPairLabel p w ((concat A B).liftFrom p hp F hf (timeMap low z.val.1))
    ((concat A B).liftFrom p hp F hf (timeMap low z.val.2)) _ = _
  simp only [L]

theorem append_height (gi : Function.Injective g) (emb : Function.Injective B.map)
    (u : C(S × I,E)) (inj : Function.Injective fun z => (A.map z,u z)) :
    ∃ r : C(S × I,E), Function.Injective fun z => ((concat A B).map z,r z) := by
  let R := u.comp ((ContinuousMap.fst : C(S × I,S)).prodMk (.const _ 1))
  let r := paste u R (fun _ => rfl)
  refine ⟨r,fun a b e => ?_⟩
  by_contra ne
  let z : OrderedDouble (concat A B).map := ⟨(a,b),ne,congrArg Prod.fst e⟩
  obtain ⟨q,hq⟩ := append_surjective A B gi emb z
  have h : r z.val.1 = r z.val.2 := congrArg Prod.snd e
  rw [← hq] at h
  change paste u R _ (timeMap low q.val.1) = paste u R _ (timeMap low q.val.2) at h
  rw [paste_low,paste_low] at h
  exact q.property.1 (inj (Prod.ext q.property.2 h))

def zeroSection [Zero E] (f : C(S,X)) : C(S,X × E) := f.prodMk (.const _ 0)
variable [Zero E] (P : Track (zeroSection (E:=E) f) (zeroSection (E:=E) g))

def forgetExtra : Track f g where
  map := ((ContinuousMap.fst.comp (.fst : C((X × E) × I,X × E))).prodMk .snd).comp P.map
  bottom := P.bottom.mono fun t ht x => by simp [ht x,zeroSection]
  top := P.top.mono fun t ht x => by simp [ht x,zeroSection]
  interior := P.interior

def extraHeight : C(S × I,E) := ContinuousMap.snd.comp (ContinuousMap.fst.comp P.map)

theorem extraHeight_zero (s : S) : extraHeight P (s,0) = 0 :=
  congrArg (fun a : (X × E) × I => a.1.2) (P.bottom.self_of_nhds s)

theorem forgetExtra_injective (inj : Function.Injective P.map) :
    Function.Injective fun z => ((forgetExtra P).map z,extraHeight P z) := by
  intro a b e
  exact inj (congrArg (fun p : (X × I) × E => ((p.1.1,p.2),p.1.2)) e)

end Geometric
end SurfaceConcordance
