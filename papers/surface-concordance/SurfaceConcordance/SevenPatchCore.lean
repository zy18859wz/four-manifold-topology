import SurfaceConcordance.SevenPatchLoops
import SurfaceConcordance.SevenPatchFamily

/-! Track the same radial segment and core under a local ambient map.
The reference readout below is just a rearrangement of the transported
two-sheeted chart. It is used to evaluate labels, not as a product
embedding of a neighbourhood. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric Manifold
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X Y W M : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace M]
    {f : C(S,X)} {g : C(S,Y)} {s : S}

abbrev Reference := UnitAddCircle × ℝ × ℝ

def readout (B : Patch g) : C(Reference × ℝ,Y) :=
  ⟨fun z => B.P (z.1.1,z.1.2.1,z.1.2.2,z.2),B.P.continuous.comp (by fun_prop)⟩

def reference (u : Scale) (p : Cylinder) : Reference := (p.1,0,u.back p.2)

theorem adapt_readout [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) Y]
    {B : Patch g} (sm : B.Smooth) (u : Scale) (hu : u 1 = 1) :
    Adapted B (readout B) (reference u) (range B.P) := by
  refine ⟨sm,fun z => mem_range_self z,u,hu,fun x t _ => ?_⟩
  change B.P (x,0,t,0) = B.P (x,0,u.back (u t),0)
  rw [u.inv]

theorem readout_radial {B : Patch f} {e : C(M × ℝ,X)} {b : Cylinder → M}
    {u : Scale} (hu : u 1 = 1)
    (rad : ∀ (x : UnitAddCircle) t, t ∈ Icc (0:ℝ) 1 → B.P (x,0,t,0) = e (b (x,u t),0))
    (x : UnitAddCircle) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    readout B (reference u (x,t),0) = e (b (x,t),0) := by
  obtain ⟨a,ha,eq⟩ := intermediate_value_Icc zero_le_one u.smooth.continuous.continuousOn
    (show t ∈ Icc (u 0) (u 1) by rwa [u.zero,hu])
  rw [← eq]
  change B.P (x,0,u.back (u a),0) = _
  rw [u.inv,rad _ _ ha]

def partialPath (j : X → W) (K : Set X) (cont : ∀ x ∈ K, ContinuousAt j x)
    {x z : X} {y w : W} (p : Path x z) (sub : ∀ r, p r ∈ K)
    (hx : j x = y) (hz : j z = w) : Path y w where
  toFun := j ∘ p
  continuous_toFun := continuous_iff_continuousAt.mpr fun r =>
    (cont _ (sub r)).comp p.continuous.continuousAt
  source' := (congrArg j p.source).trans hx
  target' := (congrArg j p.target).trans hz

variable {j : X → Y} {K : Set X} {B : Patch f} {B' : Patch g}
    {e : C(M × ℝ,X)} {b : Cylinder → M} {O : Set X}
    {t : FundamentalGroup X (f s)}

/-- Relate the actual core loops using any continuous ambient inclusion
on the new side. No control on the partial map away from K is used. -/
theorem CarriesLoops.core_via (i : C(Y,W))
    {φ : FundamentalGroup X (f s) →* FundamentalGroup W (i (g s))}
    (h : CarriesLoops (i ∘ j) K φ)
    (cj : ∀ x ∈ K, ContinuousAt j x)
    (sub : range f ⊆ K) (eq : ∀ z, j (f z) = g z)
    (inside : range B.P ⊆ K) (carry : ∀ z, B'.P z = j (B.P z))
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) Y]
    (smooth : B'.Smooth) (adapt : Adapted B e b O)
    (core : IsCore e b (ContinuousMap.id _) f s (Path.refl _) t) :
    ∃ u : Scale, Adapted B' (readout B') (reference u) (range B'.P) ∧
      IsCore (readout B') (reference u) i g s (Path.refl _) (φ t) := by
  obtain ⟨u,hu,rad⟩ := adapt.radial
  obtain ⟨z,η,r,c,hr,hc,rfl⟩ := core
  let J := i ∘ j
  have cont (x) (hx : x ∈ K) : ContinuousAt J x :=
    i.continuous.continuousAt.comp (cj x hx)
  have central (x : UnitAddCircle) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      e (b (x,v),0) ∈ K ∧
      J (e (b (x,v),0)) = i (readout B' (reference u (x,v),0)) := by
    rw [← readout_radial hu rad x v hv]
    exact ⟨inside (mem_range_self _),congrArg i (carry _).symm⟩
  have base := (central 0 0 (by norm_num)).2
  have rsub (v : I) : r v ∈ K := by
    rw [hr]
    exact (central 0 (1-v.val) ⟨by linarith [v.property.2],by linarith [v.property.1]⟩).1
  have csub (v : I) : c v ∈ K := by
    rw [hc]
    exact (central _ 0 (by norm_num)).1
  let R := partialPath J K cont r rsub (congrArg i (eq z)) base
  let C := partialPath J K cont c csub base base
  refine ⟨u,adapt_readout smooth u hu,z,η,R,C,?_,?_,?_⟩
  · intro v
    change J (r v) = _
    rw [hr]
    exact (central 0 (1-v.val) ⟨by linarith [v.property.2],by linarith [v.property.1]⟩).2
  · intro v
    change J (c v) = _
    rw [hc]
    exact (central _ 0 (by norm_num)).2
  · have a : Across J K (Path.refl (f s)) (Path.refl (i (g s))) :=
      fun _ => ⟨sub (mem_range_self s),congrArg i (eq s)⟩
    have d : Across J K (η.map f.continuous) (η.map (i.comp g).continuous) :=
      fun v => ⟨sub (mem_range_self (η v)),congrArg i (eq _)⟩
    have rA : Across J K r R := fun v => ⟨rsub v,rfl⟩
    have cA : Across J K c C := fun v => ⟨csub v,rfl⟩
    have path := (a.trans d).trans rA
    exact h.based (path.trans cA) path

theorem CarriesLoops.core {φ : FundamentalGroup X (f s) →* FundamentalGroup Y (g s)}
    (h : CarriesLoops j K φ)
    (cj : ∀ x ∈ K, ContinuousAt j x)
    (sub : range f ⊆ K) (eq : ∀ z, j (f z) = g z)
    (inside : range B.P ⊆ K) (carry : ∀ z, B'.P z = j (B.P z))
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) Y]
    (smooth : B'.Smooth) (adapt : Adapted B e b O)
    (core : IsCore e b (ContinuousMap.id _) f s (Path.refl _) t) :
    ∃ u : Scale, Adapted B' (readout B') (reference u) (range B'.P) ∧
      IsCore (readout B') (reference u) (ContinuousMap.id _) g s (Path.refl _) (φ t) :=
  CarriesLoops.core_via (ContinuousMap.id Y) (j:=j) (g:=g) h cj sub eq inside carry smooth adapt core

end SurfaceConcordance.Band.Family
