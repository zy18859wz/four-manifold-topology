import SurfaceConcordance.SevenPatchCore

/-! Preserve a prescribed based core when the access path on the
surface is pushed off a replacement disk relative to its two ends. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric Manifold CategoryTheory
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X M : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [TopologicalSpace M] {f F : C(S,X)} {s : S}

def pointChange {x y : X} (h : y = x) : FundamentalGroup X x →* FundamentalGroup X y :=
  FundamentalGroup.mapOfEq (ContinuousMap.id X) (x:=x) h.symm

theorem pointChange_loops {x y : X} (h : y = x) :
    CarriesLoops id univ (pointChange h) := by
  intro p q _ e
  rw [pointChange,FundamentalGroup.mapOfEq_apply]
  apply End.ext
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  exact e t

theorem basedLoop_homotopy {x y : X} {p q : Path x y} (c : Path y y)
    (h : p.Homotopic q) : basedLoop (p.trans c) p = basedLoop (q.trans c) q := by
  rw [basedLoop_path,basedLoop_path]
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr
    ((h.hcomp (.refl c)).hcomp h.symm₂))

theorem replace_core {e : C(M × ℝ,X)} {b : Cylinder → M} {A : Set X}
    {B : Patch f} {t : FundamentalGroup X (f s)}
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (h : F s = f s) (O : Set S) (hs : s ∉ O) (off : Disjoint (range B.j) O)
    (avoid : ∀ x y : S, x ∉ O → y ∉ O → ∀ p : Path x y, ∃ q : Path x y,
      p.Homotopic q ∧ ∀ r, F (q r) = f (q r))
    (adapt : Adapted B e b A)
    (core : IsCore e b (ContinuousMap.id _) f s (Path.refl _) t) :
    IsCore e b (ContinuousMap.id _) F s (Path.refl _) (pointChange h t) := by
  obtain ⟨z,η,r,c,hr,hc,rfl⟩ := core
  obtain ⟨u,hu,rad⟩ := adapt.radial
  have hz : f z = e (b (0,1),0) := by
    have w := hr 0
    rw [r.source] at w
    simpa using w
  have hj : z ∈ range B.j := B.clean _ ⟨(0,0,1,0),by rw [rad _ _ (by norm_num),hu,hz]⟩
  obtain ⟨q,hq,eq⟩ := avoid s z hs (Set.disjoint_left.mp off hj) η
  have ez : F z = f z := by simpa only [q.target] using eq 1
  let R := r.cast ez rfl
  refine ⟨z,q,R,c,hr,hc,?_⟩
  let a := ((Path.refl (f s)).trans (η.map f.continuous)).trans r
  let k := ((Path.refl (f s)).trans (q.map f.continuous)).trans r
  have hom : a.Homotopic k :=
    ((Path.Homotopic.refl _).hcomp (hq.map f)).hcomp (.refl _)
  change pointChange h (basedLoop (a.trans c) a) = _
  rw [basedLoop_homotopy c hom]
  have l : Across id univ (Path.refl (f s)) (Path.refl (F s)) :=
    fun _ => ⟨mem_univ _,h.symm⟩
  have m : Across id univ (q.map f.continuous) (q.map F.continuous) :=
    fun v => ⟨mem_univ _,(eq v).symm⟩
  have n : Across id univ r R := fun _ => ⟨mem_univ _,rfl⟩
  have o : Across id univ c c := fun _ => ⟨mem_univ _,rfl⟩
  have p := (l.trans m).trans n
  exact (pointChange_loops h).based (p.trans o) p

end SurfaceConcordance.Band.Family
