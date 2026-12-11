import SurfaceConcordance.RelativeClass
import SurfaceConcordance.MarkedExistence
noncomputable section
namespace SurfaceConcordance.Geometric
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f g k : C(S,X)}
theorem RelEnds.concat {A A' : Track f g} {B B' : Track g k}
    (u : RelEnds A A') (v : RelEnds B B') : RelEnds (Concat.concat A B) (Concat.concat A' B') := by
  obtain ⟨T,hT,rfl,rfl⟩ := u
  obtain ⟨V,hV,rfl,rfl⟩ := v
  let a : C((I × S) × I,X × I) := ⟨fun z => Concat.timeMap Concat.low ((T z.1.1).map (z.1.2,z.2)),
    (Concat.timeMap_cont Concat.low_cont).comp (hT.comp
      ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩
  let b : C((I × S) × I,X × I) := ⟨fun z => Concat.timeMap Concat.high ((V z.1.1).map (z.1.2,z.2)),
    (Concat.timeMap_cont Concat.high_cont).comp (hV.comp
      ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩
  have j (u : I × S) : a (u,1) = b (u,0) := Concat.match_seam (T u.1) (V u.1) u.2
  exact ⟨fun r => Concat.concat (T r) (V r),
    (Concat.paste a b j).continuous.comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)),rfl,rfl⟩
theorem RelEnds.reverse {A B : Track f g} (u : RelEnds A B) : RelEnds A.reversed B.reversed := by
  obtain ⟨T,h,rfl,rfl⟩ := u
  exact ⟨fun r => (T r).reversed,(Track.flipTime X).continuous.comp
    (h.comp (continuous_fst.prodMk ((Track.flipTime S).continuous.comp continuous_snd))),rfl,rfl⟩
theorem RelEnds.terminalLift_eq {A B : Track f g} (u : RelEnds A B) {E : Type*}
    [TopologicalSpace E] (p : C(E,X)) (hp : IsCoveringMap (p : E → X)) (F : C(S,E))
    (hf : (p : E → X) ∘ F = f) : A.terminalLift p hp F hf = B.terminalLift p hp F hf := by
  obtain ⟨T,h,rfl,rfl⟩ := u
  exact Track.terminalLift_family _ hp F hf T h 0 1
end SurfaceConcordance.Geometric
